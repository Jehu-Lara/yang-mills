# Una semilla de brecha en red 4D para SU(2), 0 < β ≤ 0.64

**Qué es.** Un teorema en red, a acoplamiento fijo y fuerte. **No dice nada del continuo ni del problema de Clay, y no prueba la desigualdad (15).** Demostración escrita por una IA, con cuentas de intervalos en computadora. Sin revisión humana.

**Qué es ajeno y qué es de aquí.** El criterio de un solo tamaño es ajeno: OpenAI (24 de septiembre de 2026, cadenas de espín), Grover (arXiv 2611.07400, dimensión mayor), Rémondière (Zenodo 24150806, SU(2) en 4D), Ospina/Claude (rStation, papers/4) y Sussman–Alpöge (versión por direcciones en 3D). La idea de promediar torsiones para quitar láminas de flujo y luego certificar un tamaño pequeño viene de Francescato (Hexagon 2612.00919, 3D). El uso de torsiones viene de 't Hooft y de Tomboulis–Yaffe. George (Zenodo 23227070), Lu, Sessford y el grupo de Bhattacharjee tienen también versiones de ese criterio. **El rango tampoco es récord.** Rajabu anuncia brecha en 4D para β ≤ 0.711 (22 de noviembre de 2026, [Zenodo 24436616](https://zenodo.org/records/24436616)) y β ≤ 0.81379 (20 de diciembre, [25434121](https://zenodo.org/records/25434121)), en el estado de volumen infinito con bordes libres y con una cota de 2·10⁻⁶. Dice que no cubre bordes periódicos. Ahí anunció β ≤ 0.45 y después, el 21 de diciembre ([25503120](https://zenodo.org/records/25503120)), β ≤ 0.8123 en cajas periódicas de lados pares ≥ 1012. En esas cajas nuestro alcance en β quedó superado. Lo de aquí es el caso periódico, con todos los sectores de flujo, hasta 0.64 y con cota 0.12. Rémondière evalúa el criterio en 4D solo para β ≤ 0.005. Que yo no lo encuentre no prueba que sea nuevo.

**Lo más parecido con mayor alcance es otra propiedad.** Rémondière anuncia la ley de área en 4D, y atribuye a Borgs y Seiler (1983) el rango β < 12/17 ≈ 0.706; el suyo llega a β ≤ 0.81348 ([Zenodo 23877371](https://doi.org/10.5281/zenodo.23877371)). Leí la ficha del segundo y no el original del primero. La ley de área habla de lazos de Wilson, o sea del confinamiento. No vi que ninguno de los dos deduzca de ella la brecha de toda la matriz de transferencia, que es lo que se prueba aquí.

> **Hasta β = 0.20 ya no hace falta este documento:** hay otra prueba, más corta y demostrada entera en Lean, en [semilla_mathlib](../lean_beta_1_5/README.md). Lo que sigue cubre de 0.20 a 0.64 y su parte numérica está fuera de Lean.

## Enunciado

Acción de Wilson: peso exp(β Σ_p ½ tr U_p), G = SU(2). Sea T_k la matriz de transferencia sobre el toro espacial de lado L_k = 4·2^k, k ≥ 0, en el espacio de estados invariantes de gauge, con todos los sectores de flujo.

> **Teorema.** Para todo β en (0, 0.64] y todo k ≥ 0, el mayor autovalor de T_k es simple y el segundo cumple λ₁/λ₀ ≤ e^{−m}, con m ≥ 0.12 en unidades de la red. La cota no depende de k.

> **Corolario.** En el toro de lado L_k en las cuatro direcciones, sean A y B funciones acotadas e invariantes de gauge, cada una de los enlaces espaciales de una sola rebanada. Si las rebanadas distan t ≤ L_k/2, entonces |⟨AB⟩ − ⟨A⟩⟨B⟩| ≤ 7‖A‖‖B‖e^{−mt}, con m = 0.12. Si A y B no cambian con k, la cota pasa a todo límite de volumen infinito sobre esos cubos.

No se afirma nada para otras cajas, otras condiciones de borde ni observables extendidos en el tiempo.

## 0. Notación

* w(V) = e^{(β/2) tr V}/c₀ = 1 + Σ_{n≥1}(n+1)u_nχ_n(V), con c₀ = 2I₁(β)/β, u_n = I_{n+1}(β)/I₁(β) y χ_n el carácter de espín n/2. Escribo u = u₁. Todas las Z van normalizadas con w. Las normalizaciones se cancelan en las combinaciones que se usan.
* I_{n+1}/I_n decrece en n. De ahí **u_{n+1} ≤ u·u_n, u_n ≤ uⁿ** y u_n/uⁿ decrece.
* Z(N₁,…,N₄): toro de esos lados, todos pares. Leído en la dirección i, Z = Tr T^{N_i}, con T = M^{1/2}EM^{1/2} en la rebanada. M = Π w sobre las plaquetas de la rebanada. E es la convolución por w en cada enlace; en la red de espín con etiquetas n_l vale e_s = Π u_{n_l} ≤ u^{E(s)}, con E(s) = Σ n_l. Integrar los enlaces temporales proyecta a estados invariantes.
* κ = c₀(2β)/c₀(β)². Como w_β² = κ w_{2β}, la integral de M² es κ^{plaquetas} por la Z de la rebanada a acoplamiento 2β.

## 1. La recursión usa un solo defecto

Sea d_i(n) = 2 log Z(n) − log Z(D_i n) ≥ 0, donde D_i dobla el lado i. Es −log de la pureza P = Σ q_j², con q_j los autovalores normalizados de T^{n_i}.

* **Doblar en la misma dirección.** d_i(D_i n) ≤ g(d_i(n)), con g(s) = −log(1 − ½(e^s − 1)²), mientras (e^s − 1)² < 2. En efecto 1 − P′ = Σ_{j≠k}q_j²q_k²/P², y Σ_{j≠k}a_{jk}² ≤ ½(Σ_{j≠k}a_{jk})² si a es simétrica y no negativa; además Σ_{j≠k}q_jq_k = 1 − P.
* **Doblar en otra.** d_i(D_j n) = 2d_i(n) + d_j(D_i n) − 2d_j(n) ≤ 2d_i(n) + d_j(D_i n).

Sea w_N = 2 log Z(N, 2N, 2N, 2N) − log Z((2N)⁴). Con a = g(w), B = 2w + a, b = g(B), C = 2B + b, c = g(C), D = 2C + c, las dos reglas y la simetría de permutación dan

d₁(2N,2N,2N,2N) ≤ a; d₂(4N,N,2N,2N) ≤ B; d₂(4N,2N,2N,2N) ≤ b; d₃(4N,4N,N,2N) ≤ C; d₃(4N,4N,2N,2N) ≤ c; d₄(4N,4N,4N,N) ≤ D,

y al doblar la última, **w_{2N} ≤ ρ(w_N) := g(D)**. Cerca de cero ρ(w) ≈ 32w². La serie de ρ tiene coeficientes no negativos y empieza en w², así que ρ(w)/w² no decrece. Si r = ρ(w₀)/w₀ < 1, entonces w_{2^k·2} ≤ w₀ r^{2^k−1}.

**De w a la brecha.** Con N = 2^{k+1} y rebanada de lado 2N = L_k, P ≥ e^{−w_N} da q₁ ≥ e^{−w_N}, luego (λ₁/λ₀)^N ≤ (1−q₁)/q₁ ≤ e^{w_N} − 1 ≤ r^{2^k−1}(e^{w₀} − 1). Si w₀ ≤ 0.0193, entonces r ≤ ρ(0.0193)/0.0193 < e^{−0.24} y e^{w₀} − 1 < r. Así e^{w_N} − 1 ≤ e^{−0.24·2^k} = e^{−mN}, con m = 0.12, y (λ₁/λ₀)^N ≤ e^{−mN}. Además q₁ > ½, luego λ₀ es simple.

**Corolario.** Sean S = T/λ₀, P₀ el proyector al vacío y R_s = S^s − P₀. Entonces ‖R_s‖ ≤ e^{−ms} y, si s ≥ N = L_k/2, Tr R_s ≤ Tr R_N ≤ (1−q₁)/q₁ ≤ e^{−mN} ≤ e^{−mt}. A y B conmutan con M^{1/2}, así que la correlación es Tr(AS^tBS^{L−t})/Tr S^L. Se abre con S^t = P₀ + R_t y S^{L−t} = P₀ + R_{L−t}. El término P₀P₀ da ⟨A⟩₀⟨B⟩₀. Los otros tres son a lo más ‖A‖‖B‖e^{−mt} cada uno: en dos basta la norma de R y en el tercero la norma de R_t por la traza de R_{L−t} ≤ 1. La normalización y las dos medias cambian el resultado en a lo más 4‖A‖‖B‖Tr R_L. En total, 7. ∎

**Basta probar que w₀ := 2 log Z(4,4,4,2) − log Z(4,4,4,4) < 0.0193 para todo β en (0, 0.64].** El programa comprueba con intervalos que ρ(0.0193) < 0.0193·e^{−0.24}.

## 2. Cota inferior de Z(4⁴)

Con φ = M^{1/2}·1, λ₀ ≥ ⟨1|MEM|1⟩/⟨1|M|1⟩. Los estados χ₁(q), con q plaqueta de la rebanada 4³, son ortonormales y tienen e = u⁴. Quedándose con ellos y con el vacío, λ₀ ≥ M₀₀ + Σ_q u⁴|M_{0q}|²/M₀₀.

**Lema 1.** Si u ≤ ½, la integral de χ₁(q)·M en el toro 3D es al menos 2u·M₀₀. *Prueba.* Se lee en una dirección contenida en q. Insertar χ₁(q) cambia E en un enlace l por la convolución con wχ₁, de coeficientes c_n = [n u_{n−1} + (n+2)u_{n+1}]/(n+1). Para n = 0, c₀ = 2u. Para n ≥ 1, c_n ≥ ½u_{n−1} ≥ u_n/(2u) ≥ 2u·u_n. Así E⁽ˡ⁾ ≥ 2uE, y ambos conmutan con las transformaciones de gauge. Como Tr(XY) ≥ 0 para X, Y ≥ 0, se sigue. ∎

Hay 192 plaquetas en 4³ y 16 en 4². El mismo argumento en 3D y 2D da

**log Z(4⁴) ≥ 16 log(1 + 64u⁶) + 4 log(1 + 768u⁶).**

## 3. De Z(4,4,4,2) a la red 2⁴, con torsiones

Para τ ∈ {0,1}⁶, Z[τ] cambia el signo de U_p en una pila de plaquetas de cada plano con τ_ij = 1. Leído en la dirección i, los planos que contienen a i dan una transformación de centro C y los otros tres dan una M torcida, M_m. Sea P_e el proyector al flujo eléctrico e ∈ {0,1}³ y

W_i(e; m)(n) = Tr(P_e T_m^{n_i}) ≥ 0, Z[τ] = Σ_e (−1)^{e·τ_i} W_i(e; m).

**(D)** W_i(e;m)(2t) ≤ W_i(e;m)(t)². **(C)** Cambio de dirección, con k, l las otras dos:

W_i(σ_ij,σ_ik,σ_il; τ_jk,τ_jl,τ_kl) = ¼ Σ_{τ_ik,τ_il} (−1)^{σ_ikτ_ik+σ_ilτ_il} Σ_{σ_jk,σ_jl} (−1)^{σ_jkτ_jk+σ_jlτ_jl} W_j(σ_ij,σ_jk,σ_jl; τ_ik,τ_il,τ_kl).

Sean Y(e;m) cotas superiores de W(e;m) en 2⁴ (sección 4), Y₁, Y₂, Y₃ las de e con 1, 2 o 3 unos, válidas para toda m, y ℓ(m) una cota inferior de la integral de M_m en 2³. Las direcciones 1, 2, 3 tienen lado 4 y la 4 tiene lado 2.

1. Dirección 1 en (4,2,2,2): W₁(e;m) ≤ Y(e;m)². También W₁(0;m) ≥ ℓ(m)⁴, porque λ₀ ≥ M₀₀.
2. Dirección 2 en (4,2,2,2), por (C). Llamo V(b₁₂,b₂₃,b₂₄;τ₃₄) a la cota resultante, válida para todo τ₁₃ y para τ₁₄ = 0:
   * b₁₂ = 1: V = Y₁² + 2Y₂² + Y₃².
   * b₁₂ = 0 y b₂₃ = b₂₄ = 0: V = ¼Σ_{τ₂₃,τ₂₄} Y(0;τ₂₃,τ₂₄,τ₃₄)² + 2Y₁² + Y₂².
   * b₁₂ = 0 y (b₂₃,b₂₄) ≠ 0: V = ¼[Σ₊ Y(0;m)² − Σ₋ ℓ(m)⁴] + 2Y₁² + Y₂², con ± el signo (−1)^{b·τ}.
3. Dirección 2 en (4,4,2,2): cada W₂ es a lo más V².
4. Dirección 3 en (4,4,2,2), con τ₁₂ = τ₁₄ = τ₂₄ = 0. Sea S(b₂₃,τ₃₄) = Σ_{b₁₂,b₂₄} V(b₁₂,b₂₃,b₂₄;τ₃₄)².
   * a = (0,0,0): A₀ = ½[S(0,0) + S(0,1)].
   * a = (σ₁₃,σ₂₃,σ₃₄) = (0,0,1): A₁ = ½[S(0,0) − z⁴]. Aquí z es cota inferior de la integral de M_m en la rebanada (4,2,2), direcciones 1, 3, 4, con τ₃₄ = 1, τ₁₄ = 0 y τ₁₃ cualquiera.
   * Los otros seis valores de a: A_s = max S(1,·). Para σ₁₃ = 1 y σ₂₃ = 0 se cambia 1 por 2, que tienen el mismo lado.
5. Dirección 3 en (4,4,4,2): **Z(4,4,4,2) ≤ A₀² + A₁² + 6A_s².**

Para z: leída en la dirección 1, z ≥ λ₀⁴ − [W(1,0)]² − [W(1,1)]², con λ₀ ≥ Z₂[1] + 4u⁴h_q[1]²/Z₂[1] en la rebanada 2×2 torcida y W los sectores impares de la sección 5.

## 4. Cotas en 2⁴

Rebanada 2³: 24 enlaces, 24 plaquetas. En el sector neutro, sepárese el vacío s = 0 y Q = 1 − |0⟩⟨0|:

W(0;m) = M₀₀² + 2Σ_{s∈Q} e_s|M_{0s}|² + Tr(E_Q M E_Q M).

**Lema 2 (Araki–Lieb–Thirring, caso trivial).** Si A, B ≥ 0, Tr(ABAB) ≤ Tr(A²B²). Luego el último término es a lo más Σ_{s∈Q} e_s² ⟨s|M²|s⟩.

**Lema 3.** Para etiquetas n = (n_l), F_n(U) = Σ_ι|ψ_{n,ι}(U)|² ≤ B_n := Π_l(n_l+1)·Π_x (dim Inv_x)^{1/2}. *Prueba.* F_n es la integral en g de Π_l(n_l+1)χ_{n_l}(g_xU_lg_y^{−1}U_l^{−1}). El toro 2^d es bipartito. Agrupando los vértices pares y los impares, F_n = Π(n_l+1)⟨Φ_A, ŨΦ_B⟩ con Ũ unitario y ‖Φ_A‖² = Π_{x∈A} dim Inv_x. ∎ Con cargas externas de etiqueta j_x (espín j_x/2) en los vértices, la misma prueba da el factor (dim Inv_x/(j_x+1))^{1/2}, porque ∫χ_j(g)R(g)dg es el proyector a la etiqueta j dividido entre j+1.

**Lema 4 (cola).** Σ_n B_n y^{E(n)} ≤ v(y)^{2^{d−1}}, con v(y) = ∫(Σ_n(n+1)yⁿχ_n)^{2d} dg. *Prueba.* Cauchy–Schwarz entre vértices pares e impares; cada enlace toca un solo vértice par. ∎ Con cargas vale la misma cota: en un vértice con etiqueta j el factor es ∫(Σ_n(n+1)yⁿχ_n)^{2d} χ_j/(j+1) dg ≤ v(y), porque la serie es un núcleo de Poisson positivo y |χ_j| ≤ j+1. Así la suma con E ≥ K es a lo más (y/y₀)^K v(y₀)^{2^{d−1}} para y ≤ y₀. Las sumas con E ≤ 10 (3D) y E ≤ 13 (2D) se cuentan de forma exacta.

Estados neutros con E = 4: 24 plaquetas; 18 pares de rectas paralelas, 12 vecinas y 6 diagonales; y 12 rectas con n = 2. Todo otro estado neutro tiene E ≥ 6. Con cotas superiores z̄ de M₀₀, ā de |∫χ₁(q)M|, H_v, H_d de |∫χ₁(l)χ₁(l′)M| para rectas vecinas y diagonales, H₂ de |∫χ₂(l)M|, e inferiores z̲, a̲:

Y(0;m) = z̄(m)² + 48u⁴ā² + 2u⁴(12H_v² + 6H_d²) + 24u₂²H₂² + 2u⁶[∫M² − z̲(m)² − 24a̲²]
 + 24u⁸⟨χ₁(q)²M²⟩ + 18u⁸⟨χ₁(l)²χ₁(l′)²M²⟩ + 12u₂⁴⟨χ₂(l)²M²⟩ + ∫M²·Σ_{n neutro, E≥6} u^{2E}B_n.

Las tres medias se abren con χ₁² = 1 + χ₂ y χ₂² = 1 + χ₂ + χ₄ y se acotan a acoplamiento 2β. Para e con un solo uno hay 4 rectas con E = 2 y lo demás tiene E ≥ 4:

Y₁ = 4u⁴[(z̄+H₂)² + 2H_v² + H_d²] + 8u⁶⟨χ₁(l)²M²⟩ + ∫M²Σ_{E≥4}u^{2E}B_n; Y₂ e Y₃ son solo el último tipo de suma, en su sector.

## 5. Cotas en 2³ y 2²

Se repite con rebanada 2×2: 8 enlaces, 4 plaquetas, torsión μ. En 2D todo es exacto. Con ε = (−1)^μ:

* Z₂[μ] = Σ εⁿu_n⁴; ∫χ₁(q)M = h_q = Σ εⁿc_nu_n³; ∫χ₂(l)M = h₂ = Σ_{n≥1} εⁿu_n⁴; ∫χ₁(l)χ₁(l′)M = h_l = 2Σ u_n²u_{n+1}² si μ = 0 y 0 si μ = 1; ∫M² = κ⁴Z₂ a 2β.
* Sector neutro, 4 plaquetas, 2 pares de rectas y 4 rectas dobles con E = 4: W(0;μ) está entre Z₂² + 2x y Z₂² + 2x + 2u⁶R + III, con x = 4u⁴h_q² + 2u⁴h_l² + 4u₂²h₂², R = ∫M² − Z₂² − 4h_q² − 2h_l² − 4h₂², y III la suma del Lema 2 (exacta en E = 4, Lema 3 en E ≥ 6).
* Sector (1,0), dos rectas: con X = (Z₂+h₂)² + h_l² y D = ∫χ₁(l)²M², W está entre 2u⁴(Z₂+h₂)² y 2u⁴X + 4u⁶(D − X) + ∫M²Σ_{E≥4}u^{2E}B_n. Sector (1,1): entre 0 y la suma del Lema 3.
* Z₃[m] = Σ_e(−1)^{e·τ}W(e;μ) da z̄(m) y z̲(m). Se toma la mejor de las tres direcciones de lectura.
* **Inserciones.** La pila torcida se pone fuera de q; moverla solo cambia el signo de la integral, y aquí importan los valores absolutos. ∫χ_r(q)M se lee en una dirección contenida en q: E cambia por E′ en un paso, con e′ = (c_n/u_n)e en el enlace l. En cada sector se separan los estados de menor energía. En el sector de las rectas paralelas a l se usa además que e′ es mayor en la recta que contiene a l, lo que vale en el rango usado. Lo demás usa e′_s ≤ R_r u^{E(s)}, con R_r = sup_n c_n/uⁿ, y |Tr(E_QME′_QM)| ≤ [Tr(E_Q²M²)Tr(E′_Q²M²)]^{1/2}. Para χ₂ los coeficientes son d₀ = 3u₂, d₁ = u + 2u₃, d_n = [(n−1)u_{n−2} + (n+1)u_n + (n+3)u_{n+2}]/(n+1). La cota inferior a̲ es 2u·W(0;μ) menos los sectores con flujo.
* **Rectas.** ∫Πχ_{j_x}(l_x)M se lee a lo largo de las rectas: es Tr(EM_μEM_μ·C_τ·Π_J). Aquí Π_J = Π_x∫χ_{j_x}(g)R_x(g)dg ≥ 0 y C_τ es la transformación de centro de las torsiones que contienen la dirección de lectura. Las dos conmutan con todo y C_τ² = 1, así que el valor absoluto es a lo más Tr(EM_μEM_μ·Π_J). Por los Lemas 2 y 3 es a lo más ∫M²·Σ_n u^{2E}B_n^J.

## 6. Cuenta

[semilla4d.py](semilla4d.py) evalúa las fórmulas anteriores con intervalos y redondeo hacia afuera. El logaritmo y la exponencial se calculan por series con resto acotado, no con la biblioteca del sistema. Parte (0, 0.64] en 1280 celdas y en **todas** obtiene w₀ < 0.0193. Tarda menos de un minuto.

| β | w₀ ≤ | ρ(w₀) ≤ |
|---|---|---|
| 0.36 | 0.00007 | 0.00000 |
| 0.50 | 0.00131 | 0.00006 |
| 0.60 | 0.00862 | 0.00263 |
| 0.64 | 0.01863 | 0.01401 |
| peor celda, [0.6395, 0.64] | 0.01927 | 0.01512 |

ρ(0.0193) ≤ 0.0151783 < 0.0151819 ≤ 0.0193·e^{−0.24}. ∎

## 7. Qué se comprobó aparte

**Recuento.** Las tablas de conteos coinciden con una integral por cuadratura que no las usa ([cuentas.py](cuentas.py)): ocho geometrías, con diferencias del tamaño de la cola omitida.

**Simulación.** Todo a β = 0.64. En la red 2³, cada integral de las secciones 4 y 5 queda por debajo de su cota:

| Integral en 2³ | Medida | Cota |
|---|---|---|
| χ₁ de una plaqueta | 0.3171 | 0.3196 (inferior: 0.3109) |
| χ₂ de una plaqueta | 0.0506 | 0.0563 |
| Rectas paralelas vecinas | 0.0498 | 0.0750 |
| Rectas en diagonal | 0.0048 | 0.0147 |
| χ₂ de una recta | 0.0014 | 0.0043 |

En la red 2⁴, con las ocho torsiones que hacen falta ([mc4d.cpp](mc4d.cpp), [salida](mc4d.txt)):

| Cantidad en 2⁴ | Medida (error) | Cota superior |
|---|---|---|
| Sector sin flujo | 1.0113 (0.0002) | 1.0126 |
| Un flujo | 0.0026 (0.0001) | 0.0055 |
| Dos flujos | −0.0001 (0.0001) | 0.0020 |
| Tres flujos | 0.0001 (0.0002) | 0.00007 (la medición no llega a distinguirlo) |

**La sección 4 en un modelo exacto.** En gauge Z₂ los Lemas 3 y 4 son triviales y todo se calcula sin error de muestreo. [sectores_z2.cpp](sectores_z2.cpp) rehace ahí la descomposición: salen las 24 plaquetas, los 18 pares de rectas y las 4 rectas, y en 192 casos el valor exacto queda por debajo de la cota ([salida](z2.txt)). Con u = 0.1573, el neutro da 1.0085259 ≤ 1.0085442. Prueba la estructura de la fórmula, no los números de SU(2): Z₂ no tiene los estados de espín 1 ni los factores B_n.

**Intentos de refutación.** [refutar.py](refutar.py) prueba con datos al azar la fórmula (C) con todos sus signos, la recursión con 200 000 espectros, los Lemas 1 y 2, y el Lema 3 en 122 etiquetas. Ninguno falló.

**Revisión de un segundo modelo de IA.** Recibió solo el texto y el programa, sin las tablas. Dictamen: «con huecos reparables»; no refutó el teorema espectral. Encontró seis defectos, todos corregidos aquí:

1. Faltaba C_τ en la traza de las rectas con torsión. La igualdad escrita era falsa; la cota sobrevive.
2. El programa aceptaba w₀ < 0.0232, que no garantiza m ≥ 0.12. Ahora exige 0.0193.
3. El margen de cuatro unidades en log, exp y raíz no estaba justificado. Ahora hay series con resto.
4. El corolario prometía más de lo demostrado. Se limitó a una rebanada y se escribió la prueba.
5. La cola con cargas externas no estaba probada.
6. No se decía dónde va la pila torcida al insertar una plaqueta.

Un segundo modelo de IA dice que rehízo los conteos y el barrido con un programa propio. Sus totales de las ocho tablas y su última celda (0.019261959734) coinciden con los míos. Es una segunda IA, no una revisión humana.

## 7 bis. Qué está comprobado en Lean

Lean 4.27.0, sin Mathlib. Ningún `sorry`. Axiomas: propext, Classical.choice y Quot.sound.

| Pieza | Archivo | Qué queda probado |
|---|---|---|
| Sección 1 | [Brecha.lean](Brecha.lean) | La recursión completa con infinitos autovalores, la inducción en el tamaño y la brecha: λ₁² ≤ 0.783 λ₀² en todo cubo de lado 4·2^k, que da m ≥ 0.122 |
| Sección 3 | [Torsiones.lean](Torsiones.lean) | La fórmula (C) con todos sus signos y Z(4,4,4,2) ≤ A₀² + A₁² + 6A_s² |
| Paso de los sectores al criterio | [Cuenta.lean](Cuenta.lean) | Con enteros exactos, 28 celdas que cubren (0, 0.64] cumplen Z(4,4,4,2)² ≤ 1.01945·Z(4,4,4,4) |
| Unión | [Semilla.lean](Semilla.lean) | Un solo teorema, `semilla`, de las cotas por sector a la brecha |
| Hipótesis compatibles | [Compatible.lean](Compatible.lean) | Las hipótesis sobre los sectores (`Caja`) no se contradicen: el caso β = 0 las cumple. Las de los toros (`Toros`) tienen su propio ejemplo en Brecha.lean |
| Conteos | [Conteo.lean](Conteo.lean) | Las ocho tablas se rehacen con otra fórmula para los invariantes y coinciden; la mayor suma 294 612 etiquetas. Es una ejecución, no un teorema |

**Qué NO está en Lean.** `semilla` tiene hipótesis, y son estas:

1. El teorema espectral: que cada Z es la suma de potencias de los autovalores de la matriz de transferencia, igual al leerla en cualquier dirección.
2. Las lecturas con torsión, su positividad y la desigualdad (D). Las lecturas se probaron aparte en un modelo que se resuelve exacto, gauge Z₂ en 2⁴ con las 64 torsiones ([lecturas_z2.cpp](lecturas_z2.cpp)): las cuatro direcciones coinciden con error relativo 7·10⁻¹⁰, y al cambiar dos torsiones de sitio la igualdad falla.
3. **Las cotas numéricas de cada sector en 2⁴ (secciones 4 y 5, con los Lemas 2, 3 y 4).** Salen de [semilla4d.py](semilla4d.py), que Lean no comprueba. Es la parte con más riesgo.
4. La cota inferior de Z(4⁴) de la sección 2, con el Lema 1, y el valor de u en cada celda.

Las cuatro piden integrales en SU(2), que sin la biblioteca Mathlib no se pueden enunciar bien. Con Mathlib se formalizó otra cuenta, más simple, que llega a β = 0.20; estas cuatro cotas siguen sin formalizar.

Para repetirlo: `python verifica_lean.py RUTA/lean.exe`, y con la palabra `tablas` al final, también los conteos.

## 8. Dónde se rompe

* El método no llega lejos. En β = 0.66 la cota da 0.028, por encima del punto fijo de ρ, 0.0232. La pérdida viene de ∫M² (12 veces el valor ideal en 2³).
* Afinar las cotas en 2⁴ ayuda poco. Si se quitara toda esa pérdida, la misma cadena llegaría a β ≈ 0.70 y ahí se pararía. Para ir más lejos hay que acotar Z(4,4,4,2) sin pasar por 2⁴.
* La medida numérica de w₀ cruza el umbral cerca de β = 1.3. **Ninguna mejora de estas cotas con esta semilla pasará de ahí.** Hace falta una semilla mayor.
* El continuo está en β → ∞, y el tamaño de la semilla en unidades de red tiene que crecer sin límite. Por eso este resultado no acerca por sí solo la brecha física.
