"""Compila el certificado y su enunciado en un directorio nuevo y registra las dependencias."""
from pathlib import Path
import os,sys,subprocess,shutil,hashlib,re,tempfile
base=Path(__file__).resolve().parent
exe=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else base/'lean'
if not exe.exists():
    exe=shutil.which('lean')
assert exe
env=os.environ.copy()
for k in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT'):
    env.pop(k,None)
with tempfile.TemporaryDirectory(dir=base) as folder:
    wd=Path(folder)
    env['LEAN_PATH']=str(wd)
    def run(*args):
        p=subprocess.run([exe,*args],cwd=wd,env=env,capture_output=True,encoding='utf-8')
        out=p.stdout+p.stderr
        print(out.strip())
        if p.returncode or re.search(r'warning:|error:|sorryAx',out):
            raise SystemExit(1)
        return out
    ver=run('--version')
    if '4.27.0' not in ver:
        raise SystemExit('Se requiere Lean 4.27.0')
    for name in ('Colectiva',):
        file=name+'.lean'
        source=(base/file).read_bytes()
        print(file,hashlib.sha256(source).hexdigest())
        if re.search(rb'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b',source):
            raise SystemExit('Revisar el texto fuente')
        (wd/file).write_bytes(source)
        out=run('-DwarningAsError=true','-o',name+'.olean',file)
        for ds in re.findall(r'depends on axioms: \[([^\]]*)\]',out):
            if not set(ds.split(', '))<={'propext','Quot.sound','Classical.choice'}:
                raise SystemExit('Dependencia adicional')
    if not all("'"+n+"' depends on axioms:" in out for n in tuple('Colectiva.'+x for x in 'cuadrado suficiente optimo dual exterior desplaza preserva cauchy plano superficie'.split()) + tuple('Holonomia.'+x for x in 'cruz cordal tangente centro poincare neutro radial'.split())):
        raise SystemExit('Falta el resultado de la verificación')
    print('Compilación limpia de Colectiva y dependencias comprobadas.')
