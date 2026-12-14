"""Assemble and run the optional finite witness preflight; it supplies no Lean declarations."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
from time import perf_counter
from zipfile import ZipFile
from cert_prooftree import Archive, weight
from cross_log_model import constants, model

def run(archive, work, compiler, cubic=False):
    work.mkdir(parents=True, exist_ok=False)
    review = Archive(archive,64)
    with ZipFile(archive) as z:
        header = z.read('audit.cpp').decode('utf-8').split('struct Proof{')[0]
    (work/'review_kernel.hpp').write_text(header,encoding='utf-8')
    shutil.copyfile(Path(__file__).with_name('strict_preflight.cpp'),work/'strict.cpp')
    (work/'tree.raw').write_bytes(review.raw)
    log2, rows = constants()
    grid = b''.join(struct.pack('<i',model(i,log2,rows) if cubic else weight(i)) for i in range(1,2**18+1))
    buf = struct.pack('<q',238453079)
    for row in review.rows:
        buf += b''.join(struct.pack('<qq',a,b) for a,b in row)
    (work/'tables.bin').write_bytes(buf+grid)
    exe = work/'preflight.exe'
    env = os.environ.copy()
    env['PATH'] = str(compiler.parent) + os.pathsep + env['PATH']
    command = [str(compiler),'-std=c++14','-O3','-ftrapv','strict.cpp','-o',str(exe)]
    subprocess.run(command,cwd=work,env=env,check=True)
    start = perf_counter()
    result = json.loads(subprocess.check_output([str(exe),'tables.bin','tree.raw'],cwd=work,env=env))
    result.update(seconds=round(perf_counter()-start,3),grid_sha256=sha256(grid).hexdigest(),compiler_command=command,
                  weights='cubic' if cubic else 'review',
                  evidence='external arithmetic preflight')
    (work/'result.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
    print(json.dumps(result))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('archive',type=Path)
    p.add_argument('destination',type=Path)
    p.add_argument('--compiler',type=Path,default='[local path]')
    p.add_argument('--cubic',action='store_true')
    a=p.parse_args()
    run(a.archive,a.destination.resolve(),a.compiler.resolve(),a.cubic)
