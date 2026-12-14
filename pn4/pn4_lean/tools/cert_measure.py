"""Run Lean on one generated subtree module and retain native Windows kernel-check metrics."""
import argparse
import ctypes
from ctypes import wintypes
from pathlib import Path
import json
import subprocess
import sys
import time


class ProcessMemoryCounters(ctypes.Structure):
    _fields_ = [('cb', wintypes.DWORD), ('PageFaultCount', wintypes.DWORD)] + [
        (name, ctypes.c_size_t) for name in ('PeakWorkingSetSize', 'WorkingSetSize',
          'QuotaPeakPagedPoolUsage', 'QuotaPagedPoolUsage', 'QuotaPeakNonPagedPoolUsage',
          'QuotaNonPagedPoolUsage', 'PagefileUsage','PeakPagefileUsage')]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('lean', type=Path)
    p.add_argument('module', type=Path)
    p.add_argument('report', type=Path)
    args = p.parse_args()
    tick = time.perf_counter()
    proc = subprocess.Popen([str(args.lean),str(args.module)], stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    raw = proc.communicate()[0]
    elapsed = time.perf_counter()-tick
    stats = ProcessMemoryCounters()
    stats.cb = ctypes.sizeof(stats)
    fun = ctypes.windll.psapi.GetProcessMemoryInfo
    if not fun(wintypes.HANDLE(int(proc._handle)),ctypes.byref(stats),stats.cb):
        raise ctypes.WinError()
    result = dict(module=str(args.module), return_code=proc.returncode, elapsed_sec=elapsed,
                  peak_working_set_bytes=stats.PeakWorkingSetSize,output=raw.decode('utf-8'))
    args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=True))
    return proc.returncode


if __name__ == '__main__':
    sys.exit(main())
