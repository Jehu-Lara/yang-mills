"""Y22: copias alteradas que deben fallar.
Toma pruebas de Caja/Par/Criterio, cambia una pieza del ENUNCIADO y deja la prueba igual. Escribe un solo archivo
Alteradas.lean con las copias; Lean debe marcar error dentro de cada una, y ninguno en las copias sin cambio (control).
Que una copia falle dice que la prueba usa esa pieza; no dice que el enunciado alterado sea falso. Los que ademas
son falsos se refutan en Controles.lean.
Uso: python alteradas.py generar CARPETA_Y22 [2] | python alteradas.py revisar SALIDA_DE_LEAN [2]
Con 2 se usa el segundo juego: la cota lineal (Gauss, Lista, Lineal, Cadena, Impar, Cierre).
"""
import re, sys, json, os
A = os.path.dirname(os.path.abspath(__file__))
RED = "variable {R : Ret d} {β r l : ℝ} {φ : R.C SU2 → ℝ} {n : ℕ}"
PAR = "variable {R' : Ret d} {β r l : ℝ}"
CAD = "variable {G P V : Type} [GC G] [GC P] [Fintype V] [DecidableEq V] {κ : P → (V → G) → P → ℝ} (h : Ari κ) (v : V)\ninclude h"
# id, archivo, teorema, contexto, cambios [(viejo, nuevo)], que se altera
C = [
 # controles: una copia SIN cambio de cada teorema que luego se altera
 ("ok01", "Caja", "tres", "", [], "control sin cambio"),
 ("ok02", "Caja", "dirichlet", RED, [], "control sin cambio"),
 ("ok03", "Caja", "s_q1", "", [], "control sin cambio"),
 ("ok04", "Caja", "no_hueco", RED, [], "control sin cambio"),
 ("ok05", "Par", "zeta_pd", "", [], "control sin cambio"),
 ("ok06", "Par", "posi", CAD, [], "control sin cambio"),
 ("ok07", "Par", "lazo_grande", PAR, [], "control sin cambio"),
 ("ok08", "Par", "no_hueco_lazo", PAR, [], "control sin cambio"),
 ("ok09", "Par", "cota_par", "", [], "control sin cambio"),
 ("ok10", "Criterio", "criterio_par", "", [], "control sin cambio"),
 ("m01", "Caja", "tres", "", [("1/2 - dd (a * b)", "1 - dd (a * b)")], "tres lazos: 1/2 -> 1"),
 ("m02", "Caja", "dirichlet", RED, [("2 * (1 - r) * J", "3 * (1 - r) * J")], "Dirichlet: 2 -> 3"),
 ("m03", "Caja", "s_q1", "", [("= - sU g", "= sU g")], "el centro ya no cambia el signo"),
 ("m04", "Caja", "no_hueco", RED, [("≤ 6 * n ^ 2 * eps d β", "≤ 3 * n ^ 2 * eps d β")], "cota general: 6 -> 3"),
 ("m05", "Caja", "no_hueco", RED, [("(1 - n ^ 4 * eps d β)", "(1 - n ^ 2 * eps d β)")], "cota general: n^4 -> n^2"),
 ("m06", "Par", "zeta_pd", "", [("sU (u * t⁻¹) ^ 2 - 1/4", "sU (u * t⁻¹) ^ 2 - 1/3")], "tipo positivo: 1/4 -> 1/3"),
 ("m07", "Par", "posi", CAD, [("(m + m + 1) (p, 1) (p, u) * F u)) := by", "(m + m + 2) (p, 1) (p, u) * F u)) := by")], "cadena de longitud impar"),
 ("m08", "Par", "lazo_grande", PAR, [("    1/4 ≤ I", "    1/3 ≤ I")], "lazo: 1/4 -> 1/3"),
 ("m09", "Par", "no_hueco_lazo", PAR, [("1 - r ≤ 4 * (n:ℝ) ^ 2", "1 - r ≤ 3 * (n:ℝ) ^ 2")], "lado par: 4 -> 3"),
 ("m10", "Par", "no_hueco_lazo", PAR, [("1 - r ≤ 4 * (n:ℝ) ^ 2", "1 - r ≤ 4 * (n:ℝ)")], "lado par: n^2 -> n"),
 ("m11", "Par", "no_hueco_lazo", PAR, [("1/4 ≤ I (fun x => sU (P R x i v n) ^ 2 * φ x ^ 2)", "0 ≤ I (fun x => sU (P R x i v n) ^ 2 * φ x ^ 2)")], "sin la cota inferior del lazo"),
 ("m12", "Par", "cota_par", "", [("(25 + 24 *", "(25 + 12 *")], "lado par: 24 -> 12 en el logaritmo"),
 ("m13", "Par", "cota_par", "", [("+ 3)) / β := by", "+ 3)) / β ^ 2 := by")], "lado par: 1/β -> 1/β^2"),
 ("m14", "Criterio", "criterio_par", "", [("(1 - e) / 2^(j+1) ≤ 4", "(1 - e) / 2^j ≤ 4")], "criterio: tiempo 2^(j+1) -> 2^j"),
]
UNO = "variable {β : ℝ} (hb : 0 < β) (x y : ℝ)\ninclude hb"
XGC = "variable {X : Type} [GC X]"
HAT = "variable {G P V : Type} [GC G] [GC P] [Fintype V] [DecidableEq V]"
C2 = [
 ("ok11", "Gauss", "k11", UNO, [], "control sin cambio"),
 ("ok12", "Lista", "LL_cota", XGC, [], "control sin cambio"),
 ("ok13", "Lista", "una_linea", XGC, [], "control sin cambio"),
 ("ok14", "Lineal", "linea_J", RED, [], "control sin cambio"),
 ("ok15", "Lineal", "no_hueco_lineal", RED, [], "control sin cambio"),
 ("ok16", "Lineal", "de_pot", RED, [], "control sin cambio"),
 ("ok17", "Cadena", "posi_impar", HAT, [], "control sin cambio"),
 ("ok18", "Impar", "lazo_impar", PAR, [], "control sin cambio"),
 ("ok19", "Impar", "lineal_impar", PAR, [], "control sin cambio"),
 ("ok20", "Cierre", "criterio_lineal", "", [], "control sin cambio"),
 ("ok21", "Cierre", "lado_lineal", "", [], "control sin cambio"),
 ("m15", "Gauss", "k11", UNO, [("(x * y + 1/β) *", "(x * y + 1/(2*β)) *")], "ruido: 1/β -> 1/(2β)"),
 ("m16", "Lista", "LL_cota", XGC, [("z.1)| ≤ Cn β l.length := by", "z.1)| ≤ Cn β l.length / 2 := by")], "cota de P: 1/4 -> 1/8"),
 ("m17", "Lista", "una_linea", XGC, [("      ≤ Cn β l.length * I", "      ≤ Cn β l.length / 2 * I")], "nucleo: P -> P/2"),
 ("m18", "Lista", "una_linea", XGC, [("Continuous F → 0 ≤ I", "Continuous F → -1 ≤ I")], "los demas enlaces sin tipo positivo"),
 ("m19", "Lineal", "linea_J", RED, [("≤ Cn β n * l", "≤ Cn β (n-1) * l")], "energia: n -> n-1 enlaces"),
 ("m20", "Lineal", "no_hueco_lineal", RED, [("1 - r ≤ (1/2) * ((1 + 4/β) ^ n - 1) := by", "1 - r ≤ (1/4) * ((1 + 4/β) ^ n - 1) := by")], "cota: 1/2 -> 1/4"),
 ("m21", "Lineal", "no_hueco_lineal", RED, [("(tam : 1/4 ≤", "(tam : 0 ≤")], "sin la cota inferior del lazo"),
 ("m22", "Lineal", "no_hueco_lineal", RED, [("1 - r ≤ (1/2) * ((1 + 4/β) ^ n - 1) := by", "1 - r ≤ (1/2) * ((1 + 3/β) ^ n - 1) := by")], "cota: 4/β -> 3/β"),
 ("m23", "Lineal", "de_pot", RED, [("1 - r ≤ 4 * n / β := by", "1 - r ≤ 2 * n / β := by")], "forma lineal: 4 -> 2"),
 ("m24", "Cadena", "posi_impar", HAT, [("(g : Gr (hat κ))", "(g : True)")], "nucleo sin tipo positivo, largo impar"),
 ("m25", "Impar", "lazo_impar", PAR, [("    1/4 ≤ I", "    1/3 ≤ I")], "lazo impar: 1/4 -> 1/3"),
 ("m26", "Impar", "lineal_impar", PAR, [("(1/2) * ((1 + 4/β) ^ (m+m+1) - 1)", "(1/2) * ((1 + 4/β) ^ (m+m) - 1)")], "lado impar: exponente n -> n-1"),
 ("m27", "Cierre", "criterio_lineal", "", [("≤ 4 * m / β := by", "≤ 3 * m / β := by")], "criterio: 4 -> 3"),
 ("m28", "Cierre", "criterio_lineal", "", [("(1 - e) / 2^(j+1) ≤ 4", "(1 - e) / 2^j ≤ 4")], "criterio: tiempo 2^(j+1) -> 2^j"),
 ("m29", "Cierre", "lado_lineal", "", [("* β / 4 ≤ n := by", "* β / 3 ≤ n := by")], "lado minimo: 1/4 -> 1/3"),
]
S2 = sys.argv[-1] == "2"; suf = "2" if S2 else ""; CC = C2 if S2 else C
def bloque(t, nom):
    m = re.search(r"^theorem " + re.escape(nom) + r"(?![\w'])", t, re.M); i = m.start()
    f = re.search(r"\n(?=(/--|theorem |end |section |noncomputable |structure |omit |set_option |#print|/-!|instance|def |variable))", t[i:])
    return t[i:i + f.start()]
if sys.argv[1] == "generar":
    D = sys.argv[2]; out = ["import Y22.Cierre" if S2 else "import Y22.Criterio", "open MeasureTheory Function Ym" if S2 else "open Function Ym", "namespace Y22", "namespace Alt", "variable {d : ℕ}", "set_option maxHeartbeats 1000000"]; ind = []
    for id_, arch, nom, ctx, cam, que in CC:
        b = bloque(open(f"{D}/{arch}.lean", encoding="utf8").read(), nom)
        for v, w in cam:
            assert b.count(v) >= 1, (id_, v); b = b.replace(v, w, 1)
        ini = sum(x.count("\n") + 1 for x in out) + 1
        out += [f"/- {id_}: {que} -/", f"section {id_}", ctx, b.replace(f"theorem {nom}", f"theorem {id_}_{nom}", 1), f"end {id_}"]
        ind.append((id_, nom, que, ini, sum(x.count("\n") + 1 for x in out)))
    out += ["end Alt", "end Y22", "#eval \"FIN_Y22\""]
    open(f"{D}/Alteradas{suf}.lean", "w", encoding="utf8", newline="\n").write("\n".join(out) + "\n")
    json.dump(ind, open(f"{A}/alteradas_indice{suf}.json", "w", encoding="utf8"), ensure_ascii=False, indent=0)
    print(len(ind), "copias")
else:
    ind = json.load(open(f"{A}/alteradas_indice{suf}.json", encoding="utf8")); s = open(sys.argv[2], encoding="utf8").read()
    if "FIN_Y22" not in s: sys.exit("la salida no llega al final: Lean no ha terminado; no se revisa nada")
    err = [int(m.group(1) or m.group(2)) for m in re.finditer(r"^(?:.*?\.lean:(\d+):\d+: error|(\d+):\d+ error)", s, re.M)]
    mal = 0; fuera = [e for e in err if not any(a <= e <= b for *_, a, b in ind)]
    for id_, nom, que, a, b in ind:
        k = sum(a <= e <= b for e in err); ok = (k == 0) == id_.startswith("ok"); mal += not ok
        print(f"{id_}  {nom:15s} {que:45s} errores={k}  {'como se esperaba' if ok else 'NO ESPERADO'}")
    print("errores fuera de las copias:", len(fuera), "| no esperados:", mal)
