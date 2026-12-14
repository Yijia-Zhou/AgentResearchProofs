"""Wait on a live Windows batch runner and recover its exact OS creation/exit times."""
import argparse
import ctypes
from ctypes import wintypes
from datetime import datetime,timezone
import json
from pathlib import Path


def measure(pid):
    win=ctypes.windll.kernel32
    win.OpenProcess.restype=wintypes.HANDLE
    handle=win.OpenProcess(0x100000|0x1000,False,pid)
    if not handle: raise ctypes.WinError()
    try:
        rc=win.WaitForSingleObject(wintypes.HANDLE(handle),wintypes.DWORD(0xffffffff))
        if rc: raise ctypes.WinError()
        times=[wintypes.FILETIME() for _ in range(4)]
        if not win.GetProcessTimes(wintypes.HANDLE(handle),*(ctypes.byref(v) for v in times)):
            raise ctypes.WinError()
        codes=[(f.dwHighDateTime<<32)+f.dwLowDateTime for f in times]
        to_utc=lambda t: datetime.fromtimestamp(t/10**7-11644473600,timezone.utc).isoformat()
        return dict(runner_start_utc=to_utc(codes[0]),runner_end_utc=to_utc(codes[1]),
                    runner_elapsed_seconds=(codes[1]-codes[0])/10**7)
    finally:
        win.CloseHandle(wintypes.HANDLE(handle))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('pid',type=int);p.add_argument('directory',type=Path);p.add_argument('report',type=Path)
    a=p.parse_args();result=measure(a.pid)
    rows=[json.loads(f.read_text(encoding='utf8')) for f in (a.directory/'receipts').glob('DomainBlock*.json')]
    result.update(modules=len(rows),successful=sum(v['return_code']==0 for v in rows),
                  max_worker_peak_working_set_bytes=max(v['peak_working_set_bytes'] for v in rows),
                  summed_worker_elapsed_seconds=sum(v['elapsed_sec'] for v in rows))
    a.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
    print(json.dumps(result))
