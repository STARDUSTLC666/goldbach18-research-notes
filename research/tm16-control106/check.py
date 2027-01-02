"""Rebuild the proof certificates and replay the Lean modules in a fresh directory."""
from pathlib import Path
import argparse
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
env = {**os.environ, 'PYTHONDONTWRITEBYTECODE': '1', 'PYTHONUTF8': '1', 'LEAN_NUM_THREADS': '1'}
if os.name != 'nt':
    import resource
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if soft != resource.RLIM_INFINITY and soft < 134217728:
        resource.setrlimit(resource.RLIMIT_STACK, (134217728 if hard == resource.RLIM_INFINITY else min(134217728, hard), hard))

def verify_hashes(folder, manifest):
    entries = (root / manifest).read_text(encoding='utf8').splitlines()
    for line in entries:
        digest, path = line.split('  ',1)
        if hashlib.sha256((folder / path).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Digest mismatch {path}")
    print(f"{len(entries)} hashes verified against {manifest}", flush=True)

def run(work, args):
    print(' '.join(map(str,args)),flush=True)
    subprocess.run(args,cwd=work,env=env,check=True)

def verify(work, data_only):
    work = work.resolve()
    for gen in 'schedule prove fresh colors map sharp peak'.split():
        run(work,[sys.executable,'-B',root/'gen'/(gen+'.py'),work])
    for name in 'Schedule Direction Fresh Colors Map Sharp Peak'.split():
        f=name+'106.lean'
        if (work/f).read_bytes() != (root/'src'/f).read_bytes():
            raise ValueError(f"generated source differs: {f}")
    print('7 generated Lean files identical',flush=True)
    run(work,[sys.executable,'-B',root/'audit.py'])
    if data_only:
        return
    env['LEAN_PATH'] = os.pathsep.join([str(work)]+[str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH','').split(os.pathsep) if p])
    version = subprocess.check_output(['lean','--version'],env=env,cwd=work,text=True).strip()
    print(version,flush=True)
    if '4.36.0' not in version:
        raise RuntimeError('Use Lean 4.36.0 and the matching Mathlib search path')
    for name in (root/'order.txt').read_text().split():
        if not (work/(name+'.lean')).exists():
            shutil.copyfile(root/'src'/(name+'.lean'),work/(name+'.lean'))
        run(work,['lean','-s','131072','-j2',
                  '-DwarningAsError=true','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                  '-o',name+'.olean',name+'.lean'])
        run(work,['leanchecker','--verbose',name])
    print('kernel replay complete')

if __name__=='__main__':
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--data-only',action='store_true',help='check certificates and simulation only')
    args.add_argument('--work',type=Path,help='new directory in which to retain the generated files')
    opts=args.parse_args()
    if (root/'SHA256SUMS').exists():
        verify_hashes(root,'SHA256SUMS')
    if opts.work:
        opts.work.mkdir(parents=True,exist_ok=False)
        verify(opts.work,opts.data_only)
    else:
        with tempfile.TemporaryDirectory(prefix='control106-',dir=root) as tmp:
            verify(Path(tmp),opts.data_only)
