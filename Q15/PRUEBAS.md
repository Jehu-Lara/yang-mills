# Q15 · Demostraciones

**23 de diciembre de 2026. La desigualdad (15) sigue abierta.** Aquí se demuestra qué dice, qué clase de prueba no puede funcionar y qué versión la sustituye mejor. Nada de esto demuestra la brecha de Yang–Mills.

Las partes marcadas **[Lean]** están demostradas en Lean 4.27.0 con Mathlib, sin `sorry`. Las marcadas **[papel]** no.

## 0. Notación

ν es una medida positiva en [0,∞), no nula, y Q(t) = ∫ e^{−tE} dν(E) es finita para t > 0. En la teoría de campos, Q(t) es la correlación a separación temporal t de un campo local, sin el vacío, y E es la energía. La masa total de ν puede ser infinita.

* S, T > 0, t_j = T·2^j, r_j = log[Q(S)·Q(S+2t_j)/Q(S+t_j)²] ≥ 0.
* **(14)_q:** ∫₁^∞ t^{q−1} Q(t) dt < ∞.
* **(15)_q con constante C:** Σ_{j=1}^n [r_j − q·j·log 2 − log(j+1)]₊/(j+2) ≤ C·log(n+2) para todo n ≥ 1.
* **Brecha:** ν([0,M)) = 0 con algún M > 0. Es la brecha en el canal de ese campo, no la de toda la teoría. Para la densidad de energía T₀₀, PionGap enuncia que la brecha de la teoría está entre la mitad y el total de la del canal; no revisamos esa prueba.
* **Umbral de orden a en M:** ν([0,M+x]) ≥ c·x^a para 0 < x ≤ 1, con c > 0.

El objetivo de D21 era (15) con q = 10 para T₁₁ con el filtro de esfera, después de quitar la red y el volumen.

## 1. (14) y (15) dan la brecha [Lean: `quince_da_brecha`]

Sea ℓ_j = log Q(S) − log Q(S+t_j). Entonces r_j = 2ℓ_j − ℓ_{j+1}, y

ℓ_j = Σ_{i<m} 2^{−i−1} r_{j+i} + 2^{−m} ℓ_{j+m}.

Si no hay brecha, 2^{−m}ℓ_{j+m} → 0. Cada r se acota por su presupuesto más su exceso, y queda ℓ_j ≤ q·j·log 2 + log(j+1) + cte + D_j, con Σ_{j≤n} D_j/(j+2) ≤ 6C·log(n+2). De e^{−D} ≥ e^{−a}(1+a−D) sale Σ_j 2^{qj} e^{−ℓ_j} = ∞, contra (14). ∎

Es el argumento de A21. Lo nuevo es que ya no depende de que alguien lo revise a mano.

## 2. Qué dice (15) por sí sola [Lean: `quince_es_grosor`, `quince_es_brecha`]

Los r_j no cambian si se traslada todo el espectro: Q(t) y e^{−mt}Q(t) dan los mismos. **Por eso (15) sola no puede hablar de brecha.** Lo que dice es esto:

> **Teorema 1.** Sea M ≥ 0 el borde inferior exacto de ν. Hay q ≥ 0 y C con (15)_q si y solo si ν tiene en M un umbral de orden finito.
>
> **Teorema 2.** Hay q ≥ 1 y C con (14)_q y (15)_q a la vez si y solo si hay brecha M > 0 con umbral de orden finito en M.

*Demostración.*

1. **Trasladar.** Se lleva M al origen; los r_j no cambian.
2. **De (15) al umbral.** En el bloque [j, 2j] la suma de los pesos 1/(i+2) es al menos 1/2, así que algún D_i ≤ 12C·log(2j+2) + 1. Como ℓ es creciente, ℓ_j ≤ ℓ_i ≤ A·j + K. Es decir, Q(S+t) ≥ c·t^{−b}.
3. **De la señal a la masa.** Q(S+u) ≤ ν([0,x]) + e^{−ux}Q(S). Con x = 2^{−i} y u = T·4^i el segundo término es despreciable y queda ν([0,x]) ≥ c·x^{2b}.
4. **Al revés.** Q(S+2t) ≤ e^{−Mt}Q(S+t), luego r_j ≤ a·j·log 2 + cte y (15)_q vale para todo **q ≥ a**. La integral (14) converge porque Q decae de forma exponencial. ∎

**Qué enseña.** En Yang–Mills la (14) con q = 10 se cumple de antemano, por covariancia y por el filtro. Entonces la (15) pide que el espectro que ve T₁₁ sea grueso en su borde. Si el borde estuviera en cero, la covariancia lo obligaría a ser fino, y por eso (15) excluye el cero. No hay en (15) nada más fácil que la brecha.

El orden exacto es fino: si ν([M,M+x]) ≍ x^a, (15)_q vale si y solo si q ≥ a **[papel]**. Con una partícula aislada de masa M que T₁₁ cree en reposo, a = 3/2 y sobra margen.

**Una brecha no basta.** Si ν([M,M+x]) = e^{−1/x}, hay brecha y (15)_q falla para todo q, porque r_j crece como √t_j **[papel]**.

## 3. Barrera de escala [Lean: `sin_constante_de_escala`, `barrera`, `potencia_viola`]

> **Teorema 3.** Sean Q_s señales con Q_s(t) → Q₀(t) para cada t > 0 cuando s → 0. Si Q₀ cumple (14)_q y no tiene brecha, para cada C la desigualdad (15)_q con constante C falla en todo s bastante pequeño.

*Demostración.* Para cada n, (15)_q con C fija es una condición cerrada sobre un número finito de tiempos. Si valiera a lo largo de una sucesión s → 0, pasaría a Q₀, y la parte 1 le daría una brecha. ∎

**En Yang–Mills [papel, condicional].** Suponemos la [entrega pública de noviembre](https://github.com/yang-mills-group/OpenAI-YM-20261104) (`MaxwellLimit.mixed`, en `ShortDistance.lean`; no la compilamos), en la que las correlaciones del tensor multiplicado por r⁴ tienden a las de Maxwell libre, en toda fase, cuando r → 0. Con la de octubre (`FirstExtension.jets`) lo mismo sale solo en una sucesión de escalas y para el promedio de fases. Se reescalan juntos S, T, el radio del filtro y la función de prueba, por un factor s. Con el filtro, Maxwell da Q₀(t) ~ c·t^{−12}, que cumple (14)₁₀ y no tiene brecha. Por tanto **la mejor constante C(s) de (15)₁₀ tiende a infinito cuando s → 0.**

*Consecuencia, con cuidado.* Ninguna **cota uniforme en la escala** puede ser cierta. En particular no lo es Q(2t) ≤ K·t^{10}·Q(t)² con K universal y a partir de un tiempo fijo en unidades de s. Eso no prohíbe usar constantes universales en la demostración: la escala tiene que aparecer en algún sitio, sea en la cota o en la distancia desde la que se prueba. Añadir filtros no lo arregla, porque sube a la vez q y el exponente de Maxwell (10 y 12, 12 y 14, 14 y 16).

*Lo que no es.* La demostración es elemental, y Maxwell ya figuraba como adversario en nuestras notas `PRUEBA_WILSON`, `CURL_T00` y `BALANCE`. Lo nuevo es la forma general, que no necesita calcular ningún exponente. No hay ritmo: la convergencia punto a punto no dice cuánto crece C(s). En el campo escalar libre con masa, donde sí se puede calcular, C(s) vale 0 hasta s = 2^{−16}, 0.38 en 2^{−24} y 1.60 en 2^{−32}.

## 4. La versión reparada: una sola escala [Lean: `una_escala`, `dicotomia`]

Se compara la señal con la del límite libre a la misma distancia: y(t) = Q(t)/Q₀(t).

> **Teorema 4.** Si Q₀ está acotada en [t₀,∞), y(2t) ≤ K·y(t)² para todo t ≥ t₀ y K·y(t₀) < 1 en **un solo** tiempo, no hay energías por debajo de M = log(1/(K·y(t₀)))/t₀.
>
> **Corolario (dicotomía).** Con esa misma desigualdad, o Q(t) ≥ Q₀(t)/K para todo t ≥ t₀, o hay brecha.

*Demostración.* K·y(2^i t₀) ≤ (K·y(t₀))^{2^i}, luego Q(2^i t₀) ≤ cte·e^{−2^i t₀ M}. Si hubiera masa por debajo de M−ε, la señal sería mayor. ∎

**Por qué la barrera no la toca.** En el límite libre y ≡ 1, que cumple la desigualdad con K = 1 y nunca baja (`marginal`). Aquí no hace falta el filtro ni la función de prueba: sirve Q(t) = ⟨T₁₁(0)T₁₁(t)⟩ a separación t, con Q₀(t) = c₀·t^{−8}. El tensor tiene dimensión 4 en cualquier límite conforme, así que, con la misma entrega de noviembre, y(t) → 1 a distancia corta y, si la teoría fuera conforme a distancia larga, tendería a una constante positiva.

**K es un número puro.** K = sup_t y(2t)/y(t)² no cambia al reescalar t. Si la teoría es única y K es finita, sería un solo número para cada grupo simple, mientras que la constante de (15)₁₀ crece sin límite.

**Antecedente que encontramos después de publicar.** La desigualdad al doblar el tiempo, C(2t) ≤ A·t^p·C(t)², como condición suficiente para la brecha está en las notas [PionGap](https://github.com/arivero/piongap) y [ym-gap](https://github.com/arivero/ym-gap), del 12 de diciembre de 2026. La caracterización exacta (parte 5) y la forma de media y varianza (parte 6) no están ahí, hasta donde leímos.

## 5. Qué pide exactamente [Lean: `K_exacta`, `una_escala_exacta`]

> **Teorema 5.** Sea Q₀(t) = c₀·t^{−p} con p ≥ 0 y M el borde exacto. Existe K con y(2t) ≤ K·y(t)² para t ≥ t₀ si y solo si t^p·e^{Mt}·Q(t) ≥ B > 0 para t ≥ t₀. Además, que exista K **y** un tiempo con K·y < 1 equivale a M > 0 más esa misma condición.

*Demostración.* (⇐) Q(2t) ≤ e^{−Mt}Q(t) da K = 2^p·c₀/B. (⇒) Al trasladar el borde al origen la desigualdad se conserva; si K·y bajara de 1, el Teorema 4 daría una brecha a un espectro que toca el cero. Luego K·y ≥ 1 siempre. ∎

Así que el problema queda partido en dos, y las dos piezas son honestas:

* **(i)** acotar K por un número explícito K₁;
* **(ii)** ver que y(t₀) < 1/K₁ a **una** distancia.

(i) y (ii) juntas no son más débiles que la brecha: son brecha más señal no más fina que e^{−Mt}t^{−8}.

## 6. La versión más limpia: energía media contra fluctuación [Lean: `media_contra_varianza`, `media_contra_varianza_exacta`, `varianza_da_quince`]

Sean ⟨E⟩_t y Var_t la media y la varianza de la energía con peso e^{−tE}dν. Son la primera y la segunda derivada de −log Q y de log Q.

> **Teorema 6.** Si t²·Var_t ≤ p para todo t ≥ t₀ y t₀·⟨E⟩_{t₀} > p, no hay energías por debajo de ⟨E⟩_{t₀} − p/t₀.
>
> **Teorema 7.** Que existan esos t₀ y p equivale a que haya brecha y t²·Var_t quede acotada a partir de algún tiempo.

*Demostración.* La derivada de ⟨E⟩_t − p/t es p/t² − Var_t ≥ 0, así que esa diferencia no baja de su valor s en t₀. Al integrar, Q(t) ≤ cte·e^{−st}, y eso prohíbe masa por debajo de s. Al revés, con brecha M la media es siempre ≥ M, y t·M supera cualquier p. ∎

**Qué es en física.** t²·Var_t es la capacidad calorífica del espectro que ve el campo, con t como inverso de la temperatura, y ⟨E⟩_t es la masa efectiva que se mide en la red. La identidad ⟨E⟩_{t₀} − M = ∫_{t₀}^∞ Var es conocida. No encontramos el criterio escrito así, pero tampoco lo presentamos como nuevo. Lo más cercano es L. Eriksson, [ai.viXra 2602.0020](https://ai.vixra.org/abs/2602.0020) (versión 2, julio de 2026), con la energía del flujo de gradiente: usa la misma media, la misma identidad con la varianza y la comparación con el campo libre, y también le sale marginal en cuatro dimensiones. Su condición es sobre el acoplamiento, no sobre la varianza.

**Condición equivalente [papel].** Con H(t) = e^{Mt}Q(t), t²·Var_t ≤ (16/e²)·H(t/2)/H(t), y al revés, si t²·Var_t ≤ p desde t₀, H(t/2)/H(t) ≤ 2^p para t ≥ 2t₀. Acotar la fluctuación es lo mismo que pedir que H no caiga demasiado al doblar el tiempo.

**Qué mejora.** No hay señal de comparación, ni normalización del campo, ni constante K. La escala sale sola. El campo de Maxwell da exactamente 8 en los dos lados: es el caso marginal.

> **Teorema 8.** Si t²·Var_t ≤ q para todo t ≥ S, vale (15)_q con C = q·log(1+T/S).

*Demostración.* La cota dice que −log Q(t) − q·log t es convexa desde S. Entre S, S+t_j y S+2t_j eso da r_j ≤ q·log(1+t_j/S) ≤ q·j·log 2 + q·log(1+T/S). ∎

**Relación con (15).** Acotar la varianza es entonces la forma punto a punto de (15), y la constante sale explícita. La (15) solo pide un promedio con tolerancia logarítmica.

**Por qué la libertad asintótica no decide [papel, perturbativo].** A distancia corta, con L = log(1/(Λt)) y b = 10/33, t·⟨E⟩ = 8 + b/L² + O(log L/L³), y t²·Var − t·⟨E⟩ = −2b/L³ + O(log L/L⁴). La media supera a 8, como hace falta, pero la fluctuación también, y en lo mismo al orden dominante. Al alejarse, las dos crecen. Yang–Mills nace justo en el margen, y lo que pase después no es perturbativo.

## 7. Por qué acotar K o la varianza no es gratis

* **Una masa sola da K = 1 [papel].** Para φ² en un campo escalar libre, y(t) = f(mt)² con f(x) = xK₁(x). La derivada de −log f es K₀/K₁, que es creciente, así que −log f es convexa y vale 0 en 0. Luego f(2x) ≤ f(x)².
* **Las propiedades generales no acotan K [papel].** Un campo libre generalizado con dos masas m ≪ L y pesos w y 1−w cumple los axiomas, tiene brecha 2m fija y y(0⁺) = 1. Su K tiende a 1/w². Con masas repartidas de forma continua en [1,2] hay brecha y K = ∞. **Entonces (i) no puede salir solo de positividad, covariancia y comportamiento a distancia corta.** Tiene que usar la dinámica de Yang–Mills. Lo mismo le pasa a la varianza: con dos niveles y peso w, el máximo de t²·Var crece como log(1/w)²/4. Estos campos no tienen tensor de energía local, pero tenerlo tampoco acota K. Un campo libre de masa m y N campos libres de masa L ≫ m, sin acoplar, tienen un tensor canónico local y conservado, la brecha no cambia con N, y K tiende a N+1 cuando L/m → ∞. Una prueba tiene que usar que el grupo es simple, o que hay una sola escala.
* **En Yang–Mills K > 1 [papel, perturbativo].** La correlación de corte a distancia corta es la libre por 1 − (20/9)·g²N/(4π)² + O(g⁴) ([Schröder y otros, ecuación 4.6](https://arxiv.org/abs/1109.6548)). Como g cambia despacio con la distancia, y(2t)/y(t)² ≈ 1 + (20/9)·g²N/(4π)² > 1. Bajar de 1 no basta: hay que bajar de 1/K por un factor finito. Ahí entra la escala Λ.

### Cuánto valdrían en SU(3) [estimación, no cota]

Con las masas y los elementos de matriz medidos en la red por [Meyer (2008)](https://arxiv.org/abs/0808.3151) y un continuo de espín 2 que empieza en m₁, en unidades de r₀ (unos 0.5 fm; la masa del estado más ligero es 3.96):

| Criterio | Resultado al variar m₁, el factor perturbativo y los estados excitados |
|---|---|
| Parte 4: K | entre 1.00 y 2.24 |
| Parte 4: primer tiempo con K·y < 1 | entre 0.05 y 0.89 |
| Parte 4: mejor cota de la masa con t ≤ 1 | entre 0.08 y 0.78 |
| Parte 6: máximo de t²·Var | entre 8.0 y 11.3 |
| Parte 6: mejor cota con t ≤ 2 | entre 1.76 y 3.19 |

Los dos criterios se cumplirían a distancias de alrededor de 1 fm o menos. **Esto corrige lo que daba un juguete anterior** (`comparada.py`), donde hacía falta entre 11 y 20 veces 1/m. Es un modelo de tres piezas: el peso de los estados intermedios está mal conocido, y ahí es donde se decide K. No demuestra nada sobre Yang–Mills. Programas: `su3.py` y `fluctuacion.py`.

## 8. Caminos probados para demostrar la (15)

| Camino | Dónde se para |
|---|---|
| Desigualdad de tipo Simon–Lieb con constante universal y exponente 10 | Imposible, por la parte 3 |
| La misma, con el exponente del campo libre (parte 4) | No contradice nada conocido. Existe en modelos de Ising y XY; no encontramos ninguna para grupos no abelianos |
| Positividad por reflexión | Da la desigualdad contraria: Q(S+t)² ≤ Q(S)Q(S+2t) |
| Propiedades generales (axiomas) | No bastan, por la parte 7 |
| Partícula aislada en el borde (a = 3/2) | Daría (15) y también (i). Está demostrada en la red con acoplamiento fuerte (Schor 1983–84; O'Carroll y otros), no en el continuo |
| Criterio de un tamaño en la red (F21, F8) | Da brecha en la red. No da el umbral, y no sobrevive al límite continuo por sí solo |
| Acotar la varianza de la energía (parte 6) | Es lo que falta demostrar, dicho del modo más corto que encontramos, **pero pide más que la (15), no menos**: hay espectros que cumplen la (15) con t²·Var_t sin tope, y con la misma brecha no hay cota común a todos los observables. No conocemos ninguna cota superior de ese tipo para Yang–Mills en el continuo |
| Cota de Y22 | Solo dice que la caja debe crecer con β |

## 9. Revisión

Dos modelos de IA revisaron las partes 1 a 5 y corrigieron varias frases; uno propuso la identidad con la varianza de la que sale la parte 6, y el otro revisó esa parte. Ninguna persona ha revisado nada de esto.
