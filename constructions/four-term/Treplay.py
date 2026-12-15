"""Rebuild and check the full four-term proof from the source files.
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
    files=['TBase','TState','TChart','TNotch','TPotential','TWindow','TWinScore','TLayer','TMain','TAux','TMerge','TFree','TTower']
    files += ['TDigits','TWords','TTransfer','TFlat','TGrid','TCert','TSums','TCuts',
              'TCount','TRounding','TRows','TSlice','TSumRows','TStart','TGrow','TRate','TBlock',
              'TNative','TResult','TShort','TScale','TAbsorb','TFinal']
    if '--clean' in sys.argv:
        import shutil
        from datetime import datetime
        dest=ROOT/('Tclean_'+datetime.now().strftime('%Y%m%d_%H%M%S'))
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
        assert text.count('native_decide')==int(name=='TNative')
        assert allmodules(text,files[:files.index(name)])
        print(name,hashlib.sha256(text.encode()).hexdigest(),flush=True)
        link=['--load-dynlib='+str(Path.cwd()/'TCert.dll')] if name=='TNative' else []
        cmd=['leancheck.bat','-j2',*link,'-o',name+'.olean',name+'.lean']
        if name=='TCert':cmd=['Dcompile.bat','TCert']
        out=run(cmd,name+'.log')
        assert not re.search(r'error|warning|sorry',out),out
        for f,deps in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",out):
            got=set(q.strip() for q in deps.split(','))
            expected=basic
            if f=='DropFour.Num.test_true':expected={'propext','Quot.sound',native}
            if f in ('DropFour.numerical','DropFour.blocks'):expected=basic|{native}
            if f=='DropFour.progression_free':expected=basic|{'Num.'+native}
            assert got==expected,(name,f,got,expected)
            all.append(f)
        if name=='TFinal':print(out,flush=True)
    os.chdir(ROOT)
    for f in ['all_depths','potential','main_valid','main_score','aux_score','win_good','convex','mixed','notch_gap',
              'two_windows','ws_score','main_match','free_match','grid_transfer','Num.valid','Num.test_true','aux_count','growth','supply',
              'blocks','uniform_bound','progression_free']:
        assert 'DropFour.'+f in all
    print('Lean PASS. Standard axioms plus one specified native computation. Checked',all,flush=True)
def allmodules(txt,sofar):
    return all(q.startswith('Mathlib.') or q in sofar for q in re.findall(r'^import (\S+)',txt,re.M))
def numbers():
    print('checking integers for both window lengths',flush=True)
    digest='2553750b50f4239382ec05730aa1eab969dc3a870eef05d54ffbf2ade2e61ce3'
    a=run(['python','-I','Tright.py','240000','26','544700','960000'],'Tright.log')
    b=run(['python','-I','Tseven.py'],'Tseven.log')
    assert 'strict 544700 960000' in a and 'PASS 544700/960000' in b
    assert digest in a and digest in b
    x=re.findall(r'min slack (\d+)',a)
    y=re.findall(r'slack (\d+)',b)
    assert x==y and len(x)==4 and min(map(int,x))>0
    print('matched all slacks and SHA-256 of trial and scaled image',x,digest,flush=True)
if __name__=='__main__':
    assert __debug__
    start=time.monotonic()
    if '--numbers-only' not in sys.argv:lean()
    if set(sys.argv)&{'--numbers','--numbers-only'}:numbers()
    print('PASS',round(time.monotonic()-start,3),'seconds')
