"""Strict fresh build. The only parallel work is across independent modules."""
import os, sys, subprocess
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
from pathlib import Path

def command(*args):
    p=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if p.returncode:
        print(p.stdout,flush=True)
        p.check_returncode()
    return p.stdout
def test(mod):
    log=command('lean','-j1','-DwarningAsError=true','-DautoImplicit=false',
        '-DrelaxedAutoImplicit=false','-o',mod+'.olean',mod+'.lean')
    if any(word in log for word in ['sorryAx','Lean.ofReduceBool']):
        raise RuntimeError(log)
    replay=command('leanchecker','--verbose',mod)
    if replay.strip()!='replaying '+mod:
        raise RuntimeError(replay)
    report='checking '+mod+'\n'+log+replay
    Path(mod+'.replay').write_text(report)
    return report
def run(todo):
    done={}
    jobs={}
    workers=max(1,int(os.environ.get('CHECK_JOBS','1')))
    pending={m:set(x.split()[1] for x in Path(m+'.lean').read_text().splitlines()
         if x.startswith('import ')) & set(todo) for m in todo}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while pending or jobs:
            for m in list(pending):
                if len(jobs)>=workers:break
                if pending[m]<=done.keys():
                    jobs[pool.submit(test,m)]=m
                    del pending[m]
            if not jobs:raise RuntimeError(pending)
            for job in wait(jobs,return_when=FIRST_COMPLETED)[0]:
                done[jobs.pop(job)]=job.result()
    for m in todo:print(done[m],end='')
    print("kernel replay complete")

run(Path(sys.argv[1]).read_text().split())
