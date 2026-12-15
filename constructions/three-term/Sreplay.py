"""Rebuild and check the full three-term proof from the source files.
Optional --numbers repeats both independent finite computations.
Use this in a fresh copy if the saved logs should remain unchanged.
"""
import os,sys,subprocess,time,hashlib,re
from pathlib import Path
ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
sys.stdout.reconfigure(encoding='utf-8')
def run(cmd,log):
    p=subprocess.run(['cmd.exe','/d','/c',*cmd],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8',errors='replace')
    Path(log).write_text(p.stdout,encoding='utf-8')
    if p.returncode:print(p.stdout[-1600:],flush=True);p.check_returncode()
    return p.stdout
def lean():
    files=['SBase','SState','SChart','SNotch','SPotential','SLayer','SMain','SAux','SMerge','SFree','STower']
    files += ['SDigits','SWords','STransfer','SFlat','SGrid','SCert','SSums','SCuts',
              'SCount','SRows','SSlice','SSumRows','SStart','SGrow','SRate','SBlock',
              'SNative','SResult','SShort','SScale','SAbsorb','SFinal']
    if '--clean' in sys.argv:
        import shutil
        from datetime import datetime
        dest=ROOT/('Sclean_'+datetime.now().strftime('%Y%m%d_%H%M%S'))
        dest.mkdir()
        print('Rebuilding in',dest.name,flush=True)
        for f in [x+'.lean' for x in files]+['Dcompile.bat','leancheck.bat']:
            shutil.copyfile(ROOT/f,dest/f)
        os.chdir(dest)
    all=[]
    basic={'propext','Classical.choice','Quot.sound'}
    native='test_true._native.native_decide.ax_1_1'
    for name in files:
        text=Path(name+'.lean').read_text(encoding='utf-8')
        assert not re.search(r'\b(sorry|admit|unsafe|axiom|opaque|extern|implemented_by|run_tac)\b',text)
        assert text.count('native_decide')==int(name=='SNative')
        assert allmodules(text,files[:files.index(name)])
        print(name,hashlib.sha256(text.encode()).hexdigest(),flush=True)
        link=['--load-dynlib='+str(Path.cwd()/'SCert.dll')] if name=='SNative' else []
        cmd=['leancheck.bat','-j2',*link,'-o',name+'.olean',name+'.lean']
        if name=='SCert':cmd=['Dcompile.bat','SCert']
        out=run(cmd,name+'.log')
        assert not re.search(r'error|warning|sorry',out),out
        for f,deps in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",out):
            got=set(q.strip() for q in deps.split(','))
            expected=basic
            if f=='DropThree.Num.test_true':expected={'propext','Quot.sound',native}
            if f in ('DropThree.numerical','DropThree.blocks'):expected=basic|{native}
            if f=='DropThree.progression_free':expected=basic|{'Num.'+native}
            assert got==expected,(name,f,got,expected)
            all.append(f)
        if name=='SFinal':print(out,flush=True)
    os.chdir(ROOT)
    for f in ['all_depths','potential','main_valid','main_score','aux_score','win_good','convex','mixed','notch_gap',
              'grid_transfer','Num.valid','Num.test_true','aux_count','growth','supply',
              'blocks','uniform_bound','progression_free']:
        assert 'DropThree.'+f in all
    print('Lean PASS. Standard axioms plus one specified native computation. Checked',all,flush=True)
def allmodules(txt,sofar):
    return all(q.startswith('Mathlib.') or q in sofar for q in re.findall(r'^import (\S+)',txt,re.M))
def numbers():
    print('checking integers',flush=True)
    digest='551aae88ec1b07dff93c389844e2125082d72832738a16433ecf637404df721f'
    run(['build.bat','Sresidue.cpp'],'Sbuild.log')
    out=run(['Sresidue.exe'],'Sresidue.log')
    vec=Path('Svector.bin').read_bytes()
    assert 'PASSED 538150/960000' in out and hashlib.sha256(vec).hexdigest()==digest
    # An independent exact check of all output comparisons in the binary.
    import struct
    z=[x[0] for x in struct.iter_unpack('<Q',vec)]
    n=240000;L=124801;H=216001;d=L+H+2
    assert len(z)==2*d and min(z)>0
    assert all(960000*z[j+d]>538150*(n if j<L+H else 1 if j==L+H else n*n)*z[j] for j in range(d))
    assert any(1000*z[j+d]<=561*n*z[j] for j in range(L))
    print('C++ vector PASS',digest,flush=True)
    out=run(['python','-I','Sright.py'],'Sright.log')
    assert 'strict 538150 960000' in out and digest in out
    print('Python PASS',digest,flush=True)
if __name__=='__main__':
    assert __debug__
    start=time.monotonic()
    if '--numbers-only' not in sys.argv:lean()
    if set(sys.argv)&{'--numbers','--numbers-only'}:numbers()
    print('PASS',round(time.monotonic()-start,3),'seconds')

