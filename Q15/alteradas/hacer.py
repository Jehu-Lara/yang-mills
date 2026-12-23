"""Q15 · Copias alteradas. Uso: python hacer.py CARPETA_Q15 escribe Alteradas.lean e indice.json;
python hacer.py --leer salida_lean.txt cuenta los errores por copia. Las copias ok* no cambian nada y deben pasar; las m* cambian
un ingrediente y deben fallar. Que falle dice que la demostracion usa ese ingrediente, no que el enunciado alterado sea falso."""
import re, sys, json, os
AQUI = os.path.dirname(os.path.abspath(__file__))
F = dict(nucleo='Prefijos', quince_da_brecha='Senal', sin_constante_de_escala='Barrera', brecha_da_quince='Barrera', iterada='Reparada',
         una_escala='Reparada', quince_es_grosor='Umbral', quince_es_brecha='Umbral', K_exacta='Exacta', una_escala_exacta='Exacta',
         dicotomia='Exacta', media_contra_varianza='Fluctuacion', media_contra_varianza_exacta='Fluctuacion',
         varianza_da_quince='Fluctuacion')
# (teorema, que cambia, [(antes, despues, cuantas veces)])
M = [('nucleo', 'conclusion: exponente q -> q-1', [('exp (q * j * log 2) := by\n  have hC', 'exp ((q - 1) * j * log 2) := by\n  have hC', 1)]),
     ('nucleo', 'resto: 1 -> j', [('l (j + m) ≤ 1)', 'l (j + m) ≤ (j:ℝ))', 1)]),
     ('quince_da_brecha', '(14): q -> q-1', [('Catorce q ν', 'Catorce (q - 1) ν', 1)]),
     ('sin_constante_de_escala', '(14): q -> q-1', [('Catorce q ν₀', 'Catorce (q - 1) ν₀', 1)]),
     ('sin_constante_de_escala', 'el limite puede tener brecha hasta 1', [('∀ M, 0 < M → ν₀', '∀ M, 1 < M → ν₀', 1)]),
     ('brecha_da_quince', 'q >= a -> q >= a-1', [('(hq : a ≤ q)', '(hq : a - 1 ≤ q)', 1)]),
     ('brecha_da_quince', 'borde M -> M-1', [('(hM : ν (Iio M) = 0)', '(hM : ν (Iio (M - 1)) = 0)', 1)]),
     ('iterada', 'exponente 2^i -> 2^(i+1)', [('(K * y t₀) ^ (2 ^ i) := by', '(K * y t₀) ^ (2 ^ (i + 1)) := by', 1)]),
     ('una_escala', 'K y < 1 -> K y <= 1', [('(peq : K * (Q ν t₀ / Q₀ t₀) < 1)', '(peq : K * (Q ν t₀ / Q₀ t₀) ≤ 1)', 1)]),
     ('una_escala', 'cuadrado -> primera potencia', [('K * (Q ν t / Q₀ t) ^ 2)', 'K * (Q ν t / Q₀ t) ^ 1)', 1)]),
     ('una_escala', 'cota del borde por 2', [('(K * (Q ν t₀ / Q₀ t₀))) / t₀', '(K * (Q ν t₀ / Q₀ t₀))) / (t₀ / 2)', 2), ('log (1 / z) / t₀', 'log (1 / z) / (t₀ / 2)', 1)]),
     ('quince_es_grosor', 'borde M >= 0 -> M > 0', [('∃ M : ℝ, 0 ≤ M ∧', '∃ M : ℝ, 0 < M ∧', 1)]),
     ('quince_es_brecha', '(14): q -> q-1', [('Catorce q ν ∧', 'Catorce (q - 1) ν ∧', 1)]),
     ('quince_es_brecha', 'umbral con c >= 0', [('∃ c : ℝ, 0 < c ∧', '∃ c : ℝ, 0 ≤ c ∧', 1)]),
     ('K_exacta', 'exponente p -> p-1', [('≤ t ^ p * (exp (M * t) * Q ν t) := by', '≤ t ^ (p - 1) * (exp (M * t) * Q ν t) := by', 1)]),
     ('una_escala_exacta', 'borde M > 0 -> M >= 0', [('      0 < M ∧ ∃ B', '      0 ≤ M ∧ ∃ B', 1)]),
     ('dicotomia', 'la senal, 1/K -> 2/K', [('Q₀ t / K ≤ Q ν t)', '2 * Q₀ t / K ≤ Q ν t)', 1), ('Q₀ t / K ≤ Q ν t\n', '2 * Q₀ t / K ≤ Q ν t\n', 1)]),
     ('media_contra_varianza', 'fluctuacion t^2 Var -> t Var', [('t ^ 2 * varianza ν t ≤ p)', 't * varianza ν t ≤ p)', 1)]),
     ('media_contra_varianza', 'media - p/t0 -> media - p/(2 t0)', [('p / t₀)) = 0', 'p / (2 * t₀))) = 0', 1), (':= media ν t₀ - p / t₀', ':= media ν t₀ - p / (2 * t₀)', 1)]),
     ('varianza_da_quince', '(15): q -> q-1', [(': Quince q (coste', ': Quince (q - 1) (coste', 1)]),
     ('varianza_da_quince', 'constante: log(1+T/S) -> log(T/S)', [('(q * log (1 + T / S)) := by', '(q * log (T / S)) := by', 1)]),
     ('media_contra_varianza_exacta', 'media > p -> media >= p', [('∧ p < t₀ * media ν t₀)', '∧ p ≤ t₀ * media ν t₀)', 1)])]
def cuerpo(src, n):
    t = open(f'{src}/{F[n]}.lean', encoding='utf8').read(); i = t.index(f'theorem {n} ')
    j = re.compile(r'\n(?=/--|/-!|theorem |end Q15|noncomputable|def )').search(t, i).start(); return t[i:j].strip()+'\n'
if sys.argv[1] == '--leer':
    ix = json.load(open(AQUI+'/indice.json', encoding='utf8')); er = [int(x) for x in re.findall(r'Alteradas\.lean:(\d+):\d+: error', open(sys.argv[2], encoding='utf8').read())]
    mal = 0; dentro = 0
    for k, n, q, a, b in ix:
        e = sum(a <= x <= b for x in er); dentro += e; bien = (e == 0) == k.startswith('ok'); mal += not bien
        print(f'{k:5s} {n:29s} {q:40s} errores={e}  {"como se esperaba" if bien else "NO ESPERADO"}')
    print('errores fuera de las copias:', len(er)-dentro, '| no esperados:', mal); sys.exit(mal or len(er) != dentro)
o = ['import Q15.Exacta', 'import Q15.Fluctuacion', 'namespace Q15', 'namespace Alt', 'open Real Filter Topology MeasureTheory Set ProbabilityTheory', 'variable {ν : Measure ℝ}']; ix = []
def pon(k, n, q, c):
    if F[n] == 'Prefijos': c = c.replace('∑ j ∈ Icc', '∑ j ∈ Finset.Icc').replace('j ∈ Icc', 'j ∈ Finset.Icc').replace('sum_le_sum', 'Finset.sum_le_sum').replace('← mul_sum', '← Finset.mul_sum').replace('sum_sub_distrib', 'Finset.sum_sub_distrib')
    a = len('\n'.join(o).split('\n'))+1; o.append(f'/- {k}: {q} -/\n'+c.replace(f'theorem {n} ', f'theorem {k}_{n} ', 1)); ix.append((k, n, q, a, len('\n'.join(o).split('\n'))))
for i, n in enumerate(F): pon(f'ok{i+1}', n, 'control sin cambio', cuerpo(sys.argv[1], n))
for i, (n, q, cs) in enumerate(M):
    c = cuerpo(sys.argv[1], n)
    for a, b, v in cs: assert c.count(a) == v, (n, q, a, c.count(a)); c = c.replace(a, b)
    pon(f'm{i+1}', n, q, c)
o += ['end Alt', 'end Q15', '']
open(AQUI+'/Alteradas.lean', 'w', encoding='utf8', newline='\n').write('\n'.join(o)); json.dump(ix, open(AQUI+'/indice.json', 'w', encoding='utf8', newline='\n'), ensure_ascii=False, indent=0)
print(len(F), 'controles y', len(M), 'copias alteradas')
