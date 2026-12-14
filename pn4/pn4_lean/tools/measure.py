"""Measure an entire native Windows process tree with a Windows job object."""
import ctypes
import json
from pathlib import Path
import subprocess
import sys
import time
import uuid

import win32job

def run(report_path, command, limit_mib=None):
    job = win32job.CreateJobObject(None, 'pn4-' + uuid.uuid4().hex)
    info = win32job.QueryInformationJobObject(job, win32job.JobObjectExtendedLimitInformation)
    info['BasicLimitInformation']['LimitFlags'] |= win32job.JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
    if limit_mib is not None:
        if limit_mib <= 0:
            raise ValueError('A memory limit must be positive')
        info['BasicLimitInformation']['LimitFlags'] |= win32job.JOB_OBJECT_LIMIT_JOB_MEMORY
        info['JobMemoryLimit'] = limit_mib*1024*1024
    win32job.SetInformationJobObject(job, win32job.JobObjectExtendedLimitInformation, info)
    log_path = report_path.with_suffix('.log')
    start = time.perf_counter()
    with log_path.open('wb') as log:
        # Suspend the first process until the job is attached. Descendants inherit the job.
        proc = subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT, creationflags=4)
        try:
            win32job.AssignProcessToJobObject(job, int(proc._handle))
            resume = ctypes.WinDLL('ntdll').NtResumeProcess
            resume.argtypes = [ctypes.c_void_p]
            if resume(int(proc._handle)) != 0:
                raise RuntimeError('Could not resume native process')
            result = proc.wait()
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()
    stats = win32job.QueryInformationJobObject(job, win32job.JobObjectExtendedLimitInformation)
    cpu = win32job.QueryInformationJobObject(job, win32job.JobObjectBasicAccountingInformation)
    record = dict(command=command, cwd=str(Path.cwd()), exit_code=result,
                  elapsed_seconds=round(time.perf_counter()-start, 3),
                  peak_job_committed_bytes=stats['PeakJobMemoryUsed'],
                  peak_process_committed_bytes=stats['PeakProcessMemoryUsed'],
                  job_cpu_seconds=round((cpu['TotalUserTime']+cpu['TotalKernelTime'])/10000000,3))
    if limit_mib is not None:
        record['job_limit_mib'] = limit_mib
    report_path.write_text(json.dumps(record, indent=2), encoding='utf-8')
    print(json.dumps(record))
    if result:
        print(log_path.read_text(encoding='utf-8', errors='replace')[-3500:])
    return result

if __name__ == '__main__':
    args=sys.argv[1:]
    cap=None
    if args[:1]==['--limit-mib']:
        cap=int(args[1])
        args=args[2:]
    sys.exit(run(Path(args[0]), args[1:], cap))

