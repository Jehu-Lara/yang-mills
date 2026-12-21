"""Rebuild the local algebraic checks with Python 3, NumPy and Lean 4.27.0."""
from pathlib import Path
import os,sys,shutil,subprocess,re,tempfile
here = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Remove -O")
lean = Path(sys.argv[1] if len(sys.argv)>1 else shutil.which('lean') or 'lean').resolve()
if not lean.is_file(): raise SystemExit("Pass the path to lean 4.27.0")
env = os.environ.copy()
for k in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','PYTHONOPTIMIZE'):
    env.pop(k,None)
env.update(PYTHONIOENCODING='utf-8',PYTHONDONTWRITEBYTECODE='1',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
def run(command,wd):
    p=subprocess.run(command,env=env,cwd=wd,capture_output=True,encoding='utf8',timeout=600)
    if p.returncode: raise RuntimeError(p.stdout+p.stderr)
    return p.stdout+p.stderr
if '4.27.0' not in run([lean,'--version'],here): raise SystemExit('Use Lean 4.27.0')
with tempfile.TemporaryDirectory() as tmp:
    wd=Path(tmp)
    env['LEAN_PATH']=str(wd)
    for source,namespace,count in [('Transport.lean','D21',9),('Triangle.lean','Triangle',4)]:
        src=here/'D21'/source
        if re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|native_decide|extern)\b',src.read_text('utf8')):
            raise ValueError('unexpected source construct')
        shutil.copyfile(src,wd/src.name)
        log=run([lean,'-DwarningAsError=true','-o',src.stem+'.olean',src.name],wd)
        if re.search('sorryAx|warning:|error:',log): raise RuntimeError(log)
        records=re.findall(rf"'{namespace}\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
        if len(records)!=count or {name for name,_ in records}!=set(re.findall(r"^theorem (\w+)",src.read_text('utf8'),re.M)): raise RuntimeError(log)
        for _,deps in records:
            if deps and not set(deps.split(', '))<={'propext','Classical.choice','Quot.sound'}: raise RuntimeError(log)
        print(log,flush=True)
    del env['LEAN_PATH']
    tasks='contraejemplo_anillos control_A21 control_B21 control_curl control_paredes control_t00 controles ensayo_bloques ensayo_diagonal ensayo_discos probar_V probar_Z prueba_solapamiento pruebas_R pruebas_termicas verificar_fronteras verificar_influencia verificar_toros'.split()
    builds='comprobar_lean verificar_V verificar_Z verificar_A21 verificar_B21'.split()
    for tier, jobs in [('history',tasks+builds),('C21',['one_link','check']),('D21',['boundary'])]:
        for file in (here/tier).glob('*.lean'):shutil.copyfile(file,wd/file.name)
        for name in jobs:
            f=name+'.py'
            shutil.copyfile(here/tier/f,wd/f)
            result=run([sys.executable,'-B',f]+([lean] if name in builds+['check'] else []),wd)
            print(tier,name,'OK',flush=True)
            if tier=='D21':print(result)
print('All local checks passed.')
