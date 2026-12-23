# Y22 · La prueba en papel

Red de Wilson SU(2), 3+1 dimensiones, peso `exp(β·½ Re tr U_p)` por plaqueta. Caja espacial periódica de lado `n`. `T` es la matriz de transferencia: un paso de tiempo, con los enlaces temporales ya integrados. `φ > 0` es su autovector principal, `T φ = l φ`, `∫φ² = 1`. `r` es el cociente entre el segundo autovalor y el primero, así que `1 - r` mide la brecha en unidades de red.

SU(2) se ve como los cuaterniones unitarios, dentro de `R⁴`. Se escribe `s(g) = ½ Re tr g`, que es la primera coordenada, y `|a - b|` es la distancia en `R⁴`: `|a - b|² = 2(1 - s(a b⁻¹))`. `h = s(x₁x₂…x_n)` es el lazo recto que da la vuelta a la caja.

| Sección | Resultado | Estado |
|---|---|---|
| 1 | `1 - r ≤ ½((1+4/β)ⁿ - 1)` y `1 - r ≤ 4n/β`, todo `n ≥ 1` y todo `β > 0` | **Lean** |
| 2 | Lo mismo para SU(N) | Papel, revisado a ciegas |
| 3 | `1 - r ≤ 5/(nβ)` si `β ≥ 18 n⁴` | Papel, atacado a ciegas y corregido |
| 4 | `c e^{-C√β} ≤ 1 - r ≤ C e^{-c√β}` con `n` fijo | Papel, atacado a ciegas en dos rondas y corregido. **No es nuevo:** hay un borrador anterior con más |
| 5 | La primera versión, con logaritmo | **Lean**, superada por la 1 |

«Revisado a ciegas» quiere decir por modelos de IA sin contexto. Ninguna persona lo ha revisado.

---

## 1. La cota lineal

**Teorema 1** (`lineal`, `cota_lineal`). Si la caja de lado `n ≥ 1` tiene un hueco de razón `r < 1` a acoplamiento `β > 0`, entonces

`1 - r ≤ ½((1 + 4/β)ⁿ - 1)` y `1 - r ≤ 4n/β`.

La segunda sale de la primera si `4n/β < 1`, porque `e^t - 1 ≤ 2t` en `[0,1]`. Si `4n/β ≥ 1` no dice nada, porque `1 - r ≤ 1`. No es cierto que el primer lado derecho sea siempre menor que el segundo.

No hay logaritmo ni volumen. Conservar una razón fija pide un lado de al menos `(1-r)β/4`.

### 1.1 Lema del núcleo (`una_linea`)

Se extiende `h` a `(R⁴)ⁿ` como producto de cuaterniones sin normalizar. Es lineal en cada enlace. Sean `ξ₁…ξ_n` gaussianos independientes en `R⁴`, centrados, de covarianza `(1/β)·Id`. Para `x, y` en `(S³)ⁿ` se pone

- `W(x,y) = ∏ exp(β x_e·y_e)`,
- `P(x,y) = E[h(x+ξ) h(y+ξ)] - h(x)h(y)`.

**Lema.** `K(x,y) = [P(x,y) - (h(x)-h(y))²]·W(x,y)` es un núcleo de tipo positivo, y `P ≤ ¼((1+4/β)ⁿ - 1)`.

*Prueba.* En la esfera, `exp(β x·y) = c ∫_{R⁴} e^{-β|t-x|²} e^{-β|t-y|²} dt`. Con ese peso, `t_e = (x_e+y_e)/2 + ξ_e/2`, así que `2t - x = y + ξ` y `2t - y = x + ξ`. Entonces

`c ∫ [h(x) - h(2t-x)]·[h(y) - h(2t-y)]·(pesos) dt = W·E[(h(x) - h(y+ξ))(h(y) - h(x+ξ))] = K(x,y)`,

porque `h` es lineal en cada enlace y `ξ` está centrado. El lado izquierdo tiene la forma `∫ F_t(x) F_t(y) dt`: es de tipo positivo. La cota de `P` sale por Cauchy–Schwarz y la recursión `E|Q_k|² = (1+4/β) E|Q_{k-1}|²`. ∎

En Lean el lema se hace enlace por enlace con momentos gaussianos (`paso`, `lista`), sin escribir la integral de arriba.

**La constante 1 delante de `P` no se puede bajar:** con `P/2` el núcleo deja de ser positivo (`programas/nucleo_gauss.py`).

### 1.2 Energía

`h` y `φ` no cambian con el calibre, así que la integral sobre los enlaces temporales se puede quitar. Con `ψ = m^{1/2} φ ≥ 0`, donde `m` es el peso de las plaquetas espaciales, el lema da

`(1/2l) ∬ φ(x) T(x,y) φ(y) (h(x)-h(y))² ≤ (1/2l) ∬ ψψ W P ≤ ⅛((1+4/β)ⁿ - 1)`.

Los enlaces que no están en la recta multiplican `K` por otro núcleo de tipo positivo, y el producto lo sigue siendo.

### 1.3 El lazo no puede ser chico, con `n` par o impar (`lazo_grande`, `lazo_impar`)

**Lema.** `∫ h² φ² ≥ ¼`.

`φ` es límite de `T^k 1`, así que basta ver `∫ (h² - ¼)(T^k 1)² ≥ 0`. Se mira la dirección de la recta como si fuera el tiempo. `(T^k 1)²` queda como una cadena cerrada de `n` eslabones con un núcleo `κ`, y la holonomía de la recta es el producto de los enlaces `b_a`.

Se arma un núcleo `K̂` que lleva la holonomía acumulada `u`. No cambia al multiplicar las dos holonomías por la izquierda. La integral completa es

`∫_p ∫_u K̂ⁿ((p,1),(p,u)) F(u)`, con `F(u) = s(u)² - ¼`.

- `F(u t⁻¹) = Σ_a ζ_a(u) ζ_a(t)`, con `ζ_{ij} = ξ_i ξ_j - δ_ij/4`. Es de tipo positivo.
- **`n` par:** `K̂ⁿ = K̂^{n/2} K̂^{n/2}` también lo es, por simetría.
- **`n` impar:** `K̂^{2m+1} = K̂^m K̂ K̂^m`. Basta que `K̂` sea de tipo positivo, y lo es porque cada peso `exp(β s(x y⁻¹))` lo es y la clase es cerrada por sumas, productos, exponencial e integración de los mismos enlaces en los dos lados (`Gr`, `kk_gr`, `cadp_op`).

Con las dos holonomías repartidas por invariancia, la integral es `∬ K̂ⁿ((p,u),(p,t)) F(u⁻¹t) ≥ 0`. ∎

*Aviso que hicieron los revisores ciegos.* El operador de rebanada `S` que actúa aquí debe tomarse **sin** proyectar al calibre; si no, la holonomía deja de tener sentido como variable. En la prueba de arriba no se proyecta.

La constante ¼ no se puede subir: a `β = 0` se alcanza.

### 1.4 Cierre

Multiplicar por `-1` los enlaces de la dirección de la recta que cruzan un plano no cambia ninguna plaqueta y cambia el signo de `h`. Así `∫ h φ² = 0`, y

`(1-r)·¼ ≤ (1-r) ∫h²φ² ≤ ⟨hφ, (1 - T/l) hφ⟩ ≤ ⅛((1+4/β)ⁿ - 1)`. ∎

**Qué tan buena es.** Para `β` grande la cota vale `2n/β + …`. Sin plaquetas espaciales el flujo eléctrico cuesta exactamente `1 - (I₂(β)/I₁(β))ⁿ = 3n/(2β) + …`. Cualquier prueba que solo use que `m ≥ 0` y la simetría vale también ahí, así que no puede bajar de `3n/(2β)`. Este método ya está a un factor 4/3 de su límite. Para bajar más hay que usar las plaquetas espaciales, y eso hacen las secciones 3 y 4.

---

## 2. SU(N)

Con peso `exp((β/N) Re tr U_p)`, el mismo argumento con matrices `N×N` y `H = (1/N) tr(x₁…x_n)` da

`1 - r ≤ ½((1 + 2N²/β)ⁿ - 1)` y `1 - r ≤ 2N² n/β`.

Cambian dos cosas: la recursión da `1 + 2N²/β` por enlace, y `∫|H|²φ² ≥ N⁻²`, porque `|tr u|² - 1` es el carácter adjunto. Los tres revisores ciegos la confirmaron. No está en Lean.

---

## 3. Promediar las rectas paralelas

**Teorema 2.** Si `β ≥ 18 n⁴`, entonces `1 - r ≤ 5/(nβ)`.

En ese régimen lo que baja con el lado es la **cota**; no se prueba que la brecha misma baje. Las constantes se comprueban en `programas/promedio.py`.

**a) Cada plaqueta espacial está fría.** `E_{φ²}[1 - s(U_P)] ≤ 6/β` para `β ≥ 1`. Sea `μ(b)` el autovalor principal de `e^{-bV/2} C_β e^{-bV/2}`, con `V = Σ_P (1 - s(U_P))` y `C_β` el producto de los pesos de enlace a acoplamiento `β`, dividido por su norma. Así `μ(0) = 1`. `ln μ(b)` es convexa, porque es límite de `(1/L) ln Tr`, y cada traza es una integral de `exp(-b ΣV)`. Su derivada en `β` es `-E_{φ²}[V]`. Por convexidad, `E_{φ²}[V] ≤ -ln μ(β)/β`. Con la función de prueba que vale 1 cuando todos los enlaces distan menos de `√(0.15/β)` de la identidad sale `-ln μ(β) ≤ 5.7·N`, con `N = 3n³` enlaces. Esa función sí depende del calibre, pero sirve: el operador sin proyectar tiene el mismo autovalor principal, porque su autovector positivo es único y por eso invariante. La cuenta es `1.5 + ln[√(2/π) / ((2/3π)·0.15^{3/2}·√(1-0.0375))] = 5.69`. Hay también `3n³` plaquetas espaciales, todas equivalentes por simetría.

**b) Las rectas vecinas casi coinciden.** Sea `d` la distancia más corta en el toro transversal, sumando las dos direcciones. Dos rectas a distancia `d` se separan por una cinta de `dn` plaquetas. Así `E(h_j - h_{j'})² ≤ (dn)²·E|U_P-1|² ≤ 12 d²n²/β`.

**c) El promedio no es chico.** Sea `h̄` el promedio de las `n²` rectas. `∫h̄²φ² = ∫h²φ² - ½ prom E(h_j-h_{j'})² ≥ ¼ - 2.25 n⁴/β ≥ ⅛`. El `¼` es el lema de 1.3, que está en Lean para todo `n`; la simetría de centro sola no lo daría. El promedio de `d²` no pasa de `0.375 n²`: es `7n²/24 + 1/3` con `n` par y `(n²-1)/6 + (n²-1)²/(8n²)` con `n` impar.

**d) La energía se divide entre `n²`.** Las rectas no comparten enlaces, así que en el lema del núcleo los ruidos de rectas distintas son independientes y centrados, y los términos cruzados de la covarianza se cancelan: `P̄(x,y) = n⁻⁴ Σ_j P_j(x,y)`. Cada `P_j` cumple la misma cota uniforme, así que `P̄ ≤ ((1+4/β)ⁿ - 1)/(4n²)`. No es cierto que `P̄` sea menor que la `P_j` de una recta dada entre `n²`: las `P_j` cambian de una recta a otra. Tampoco se cancelan los cruces de la forma de Dirichlet; solo los de la covarianza.

**e)** `h̄φ` es ortogonal a `φ` por la misma simetría. Con `t = 4n/β ≤ 2/9`, `e^t - 1 ≤ 1.12 t`, y `1 - r ≤ ((1+4/β)ⁿ - 1)/(8n²) · 8 ≤ 4.48/(nβ) ≤ 5/(nβ)`. ∎

---

## 4. Con el lado fijo, la brecha cae de forma exponencial

**Teorema 3.** Sea `d ≥ 2` la dimensión espacial y `n ≥ 1` fijo. Sea `r` el cociente espectral exacto. Hay constantes positivas `c, C, c', C'`, que dependen de `n` y `d`, con

`c' e^{-C'√β} ≤ 1 - r ≤ C e^{-c√β}` para todo `β ≥ 1`.

La cota de arriba vale para cualquier `r` con hueco. La de abajo solo para el cociente exacto.

**Esto no es nuevo.** Dos antecedentes:

- La física es vieja: es el efecto túnel entre vacíos de centro en una caja chica (Lüscher 1983; van Baal y Koller 1987).
- El repositorio público SYLforge, `yang-mills-spectral-tests`, propone más en `papers/electric.tex` (13 de diciembre de 2026): para SU(N), `d = 3` y lado fijo `L ≥ 2`, el límite exacto de `-β^{-1/2} ln E_k` en cada sector. Usa el mismo lema de barrera que 4.5. Es un borrador hecho con IA que pide revisión, igual que este. Lo encontré después de escribir esta prueba.

Lo que queda de esta sección es una prueba independiente y más corta de un enunciado más débil, que también cubre `n = 1` y todo `d ≥ 2`. Sirve de control cruzado: con la barrera de 4.5 se calcula el coeficiente que ellos dan, `12.46372/2 = 6.23186`, y sale `6.23180` (`programas/coeficiente.py`).

Notación. `N = d nᵈ` enlaces. `V(x) = Σ_P (1 - s(U_P)) = ½ Σ_P |U_P - 1|²`, con una plaqueta por sitio y par de direcciones. `C` es el producto de los pesos de enlace, normalizado con norma 1. `B = e^{-βV/2} C e^{-βV/2}`, sin proyectar. `μ = ‖B‖`, y `φ` es también su autovector principal. `T = P₀B` con `P₀` la proyección al calibre. `μ ≤ 1`, y `μ` no baja de una constante positiva para `β ≥ 1`. `m(dx,dy) = φ(x)B(x,y)φ(y)/μ`, que tiene las dos marginales iguales a `φ²`.

### 4.0 Función de prueba

`F = signo(h)`. `h = 0` tiene medida cero, y `Fφ` es ortogonal a `φ` por la simetría de centro. Como `Fφ` no depende del calibre,

`1 - r ≤ ½∬(F(x)-F(y))² dm = 2m(h(x)h(y) < 0) ≤ 4∫_{|h|≤1/4} φ² + 2m(|h(x)-h(y)| ≥ ½)`.

### 4.1 Los pasos grandes son raros

Los autovalores del peso de enlace con parámetro `b` son `2I_m(b)/b`, `m = 1, 2, …` El cociente `I_{m+1}/I_m` crece con el argumento, porque es la derivada de `ln(t^{-m}I_m(t))` y esa función es convexa. Por eso `I_m(β/2)/I_m(β)` es máximo en `m = 1`, y como operadores

`0 ≤ B' ≤ Aⁿ B`, donde `B'(x,y) = B(x,y)·exp((β/4) Σ_{e∈recta}|x_e-y_e|²)` y `A = 2√2` sirve: es una cota de `Z_{β/2}/Z_β`, con `Z_b = ∫e^{-b(1-s)}`.

Es una desigualdad de operadores, no punto por punto. De ella solo se usa `‖B'‖ ≤ Aⁿμ`. En la cadena de Markov de `L` pasos, `|h(x)-h(y)| ≤ Σ|x_e-y_e|` y Chebyshev exponencial dan

`Prob(algún paso t ≤ L tiene |h(X_t)-h(X_0)| ≥ ¼) ≤ A^{nL} e^{-β/(64nL)}`, y `m(|Δh| ≥ ½) ≤ Aⁿ e^{-β/(16n)}`.

### 4.2 Reducción

Sea `A₂ = {|h| ≤ ½}`. Si `|h(X_0)| ≤ ¼`, o la cadena se queda en `A₂` durante `L` pasos o hay un salto grande. Luego

`∫_{|h|≤1/4}φ² ≤ (‖1_{A₂}B1_{A₂}‖/μ)^L + A^{nL}e^{-β/(64nL)}`.

Con `L = ⌈ε√β⌉` y `ε` chico, basta probar que hay `η > 0` y `β₀` con

**(∗)** `‖1_{A₂} B 1_{A₂}‖ ≤ (1-η) μ` para todo `β ≥ β₀`.

Entre 1 y `β₀` la constante `C` lo absorbe, porque `1 - r ≤ 1`.

### 4.3 Cota inferior de `μ`

Para una configuración plana `F`, sea `d_F` la derivada de las plaquetas, `σ_j` sus valores singulares y `E(F) = Σ_j arsinh(σ_j/2)`. El núcleo gaussiano `G_F(z,w) = (2π)^{-3N/2} exp(-½|z-w|² - ¼|d_Fz|² - ¼|d_Fw|²)` se separa por valores singulares. Cada factor es un núcleo de Mehler con norma `e^{-arsinh(σ/2)}`, y norma 1 si `σ = 0`. Así `‖G_F‖ = e^{-E(F)}`.

**Afirmación.** `μ ≥ e^{-E(I)}(1 - O(β^{-1/5}))`.

En las coordenadas `x = exp(z/√β)`, con `|z| ≤ R = β^{1/10}`, los errores de Taylor son `O(R³/√β) = O(β^{-1/5})`. La función de prueba es un producto. En los modos con `σ > 0` va el estado base gaussiano, cortado en `R/2`, con error `e^{-cR²}`. En los modos con `σ = 0` va `R^{-k/2}χ(·/R)`, con `χ` suave de soporte compacto, y cuesta `½‖∇χ_R‖² = O(R^{-2})`. Todo es positivo, así que la comparación punto por punto de los núcleos basta. Que la identidad sea un punto singular de las conexiones planas no molesta: no se pide que esos modos sean tangentes a nada.

### 4.4 Cota superior en `A₂`

Se corta el espacio en cajas de lado `ρ = β^{-2/5}`.

**Localización.** Sea `j` una función suave no negativa en SU(2), con soporte en el radio `ρ`, `∫j² = 1` y `‖∇j‖₂ ≤ C/ρ`, y `J_q(x) = ∏_e j(x_e q_e⁻¹)`. Como `J` es un producto,

`∫(J_q(x) - J_q(y))² dq ≤ Σ_e ‖j(x_e·) - j(y_e·)‖² ≤ (C/ρ²) Σ_e |x_e-y_e|²`.

Se usa el gradiente en `L²`, no una constante de Lipschitz puntual; esa última es imposible con el soporte tan chico. Entonces

`⟨f,Bf⟩ = ∫⟨J_qf, B J_qf⟩dq + ½∬ f(x)B(x,y)f(y) ∫(J_q(x)-J_q(y))²dq`.

Para el resto, `|x_e-y_e|² B ≤ (4/β) B'_e` punto por punto, con `B'_e` el núcleo de 4.1 para un solo enlace, y `‖B'_e‖ ≤ Aμ`. El resto es a lo más `C N μ/(βρ²) = O(β^{-1/5}) μ`. **Es relativo a `μ`.** Aquí `f` es unitaria con soporte en `A₂`, y se puede tomar `f ≥ 0` porque el núcleo es positivo, así que solo cuentan las cajas que tocan `A₂`.

**Cajas calientes.** Sea `Q` una caja que toca `A₂`. Si `V ≥ ρ²` en toda `Q`, `‖1_QB1_Q‖ ≤ e^{-βρ²} = e^{-β^{1/5}}`.

**Cajas frías.** Si no, hay `y ∈ Q` con `V(y) < ρ²` y `|h(y)| ≤ ¾`. Entonces hay una plana `F` a distancia `O(ρ)` de `y` con `|h(F)| ≤ 4/5`:

1. Se corta el toro por las caras `v_j = n-1` y se toma el árbol de coordenadas **dentro** de la caja cortada. Con un árbol cualquiera del toro esto falla. En ese calibre los enlaces internos distan `O(ρ)` de 1, los que cruzan la cara `j` distan `O(ρ)` de un mismo `g_j`, y `|g_ig_j - g_jg_i| = O(ρ)`. Vale también para `n = 1`: el árbol es vacío.
2. `|s(g₁)| ≤ 4/5` da `|Im g₁| ≥ 3/5`. Si `w_j` es la parte de `Im g_j` perpendicular a `Im g₁`, entonces `|w_j| ≤ (5/6)|g₁g_j - g_jg₁|`. El factor sale de `g₁g_j - g_jg₁ = 2 Im g₁ × Im g_j`. Se cambia `g_j` por `(g_j - w_j)/|g_j - w_j|`, que dista a lo más `√2|w_j|`. Todos quedan en el mismo círculo, el de `g₁`, así que conmutan entre sí.
3. Todos los enlaces que cruzan la cara `j` se ponen iguales al `g_j` proyectado, y los internos iguales a 1. Eso es plano. Al final se deshace el cambio de calibre, que no altera distancias.

El paso 2 usa que `h` está lejos de `±1`. Sin eso sería falso: cerca de un punto central, `g₁ = e^{εi}`, `g₂ = e^{εj}` casi conmutan con error `ε²` y distan `ε` de lo plano.

Alrededor de `F` se repite Taylor, ahora por arriba, con errores uniformes en `F`. Como los núcleos son no negativos, `‖1_QB1_Q‖ ≤ (1+o(1)) e^{-E(F)}`.

### 4.5 La barrera

**Lema.** `E(F) ≥ E(I)` para toda plana, con igualdad solo si todas las holonomías son `±1`.

Toda plana se lleva a enlaces constantes `exp(iα_jσ₃)`. En cada momento `k` y peso `0, ±2`, los valores singulares al cuadrado son `Λ_θ(k) = Σ_j 4 sin²((k_j+θ_j)/2)`, con multiplicidad `d-1`, y un cero. Con `q(s) = arsinh(√s/2)`,

`E(F) - E(I) = 2(d-1) Σ_k [q(Λ_{2α}(k)) - q(Λ_0(k))]`.

`q(s) = ½∫₀^∞ (1-e^{-ts}) e^{-2t}I₀(2t) dt/t`, con densidad positiva. Y

`Σ_k e^{-tΛ_θ(k)} = nᵈ Σ_{w∈Zᵈ} ∏_j e^{-2t}I_{n|w_j|}(2t) · cos(n w·θ)`,

que es máximo en `θ = 0` para cada `t`, y de forma estricta si algún `nθ_j` no es múltiplo de `2π`. ∎

El conjunto de planas con `|h(F)| ≤ 4/5` es compacto y `E` es continua, así que ahí `E(F) - E(I) ≥ Δ > 0`. Con 4.3 y 4.4 queda (∗), y con eso la cota de arriba. La fórmula de `E` se comprobó por fuerza bruta en `programas/barrera_armonica.py`.

### 4.6 La cota de abajo

Sea `ψ` un autovector normalizado del segundo autovalor, `rμ`, con `r ≥ ½`. Es invariante gauge y también es autovector de `B`.

1. **Los dos viven donde `βV ≤ K`.** Sea `D = {βV ≤ K}`. Fuera de `D`, `‖1_{Dᶜ}B‖ ≤ e^{-K/2}`, y `μ` no baja de una constante. Con `K` grande, `φ` y `ψ` tienen casi toda su masa en `D`.
2. **Dos puntos de `D` se unen por un camino de longitud acotada con `V ≤ C/β`.** El camino puede salir de `D`; basta que siga en ese conjunto mayor. Con el árbol de 4.4 la configuración dista `O(β^{-1/2})` de la que tiene enlaces internos 1 y `g_1…g_d` en las caras. Se une con ella por geodésicas cortas, enlace por enlace, y queda una tupla que casi conmuta. Se escribe `g_j = ±(cos a_j + u_j sin a_j)`, con `0 ≤ a_j ≤ π/2`, y se encogen todos los `a_j` a la vez. El defecto `2 sin a_i sin a_j |u_i × u_j|` no crece. Se llega a una tupla de `±1`, que se une con la identidad por un camino plano, girando los `-1` dentro de un mismo círculo.
3. **Muchos pasos chicos.** Con `L = ⌈C√β⌉` pasos de tamaño `O(β^{-1/2})` y bolas de ese radio hay `L` factores del núcleo, cada uno `≥ cβ^{3N/2}`, y `L-1` bolas, cada una de volumen `≥ cβ^{-3N/2}`. Las potencias de `β` se cancelan y sobra una a favor, así que no aparece un `log β` en el exponente. Queda `B^L(x,y) ≥ e^{-C√β}` en `D×D`.
4. **Cierre.** `1 - r^L = (1/2μ^L) ∬ B^L(x,y) [ψ(x)φ(y) - φ(x)ψ(y)]²/(φ(x)φ(y))`. De `φ(x) ≤ ‖B(x,·)‖₂/μ` sale `φ ≤ Cβ^{3N/4}`, así que el denominador cuesta una potencia de `β`. En `D×D` la integral del cuadrado es `2[∫_Dψ²∫_Dφ² - (∫_Dψφ)²] ≥ c₀`. Y `1 - r ≥ (1-r^L)/L`. Si `r < ½` no hay nada que probar. En el tramo acotado de `β` que falta, `1 - r` es continua y positiva, porque el autovalor principal es simple. ∎

*Notas.* La definición de `w_j` y la frase sobre los sectores estaban mal en la versión que ataqué con los revisores; aquí ya están corregidas. La versión del paso 4 que dio uno de los revisores no traía el denominador `φ(x)φ(y)`. Así escrita, la identidad es falsa. Con la cota de `φ` se arregla, y el otro revisor llegó por su cuenta a la forma correcta.

### 4.7 Alcance

- **Los sectores de flujo.** Para cada conjunto `S` de direcciones, `F_S = ∏_{j∈S} signo(h_j)` está en un sector distinto de flujo eléctrico. Si el producto cambia de signo, cambia el de alguna `h_j`, así que la energía de `F_S` no pasa de la suma. El nivel más bajo de **cada uno** de los `2ᵈ` sectores se junta con el vacío a ritmo `e^{-c√β}`.
- **Lo que eso no dice.** No prueba que los `2ᵈ` niveles más bajos sean justo uno por sector. Faltaría excluir dos niveles casi iguales al vacío dentro de un mismo sector. `papers/periodic.tex` de SYLforge propone justo esa separación: el siguiente nivel de cada sector queda a distancia de orden `β^{-1/3}`.
- **Cajas que crecen, sin escribir.** Los dos revisores esbozan que, guardando la dependencia en `n`, sale `1 - r ≤ C exp(-c√β/n²)` mientras `n` sea menor que una potencia chica de `β`: `β^{1/23}` según uno y `β^{1/20}` según el otro, en `d = 3`. No lo escribí ni lo doy por probado.

---

## 5. La primera versión

Está en `Caja.lean`, `Par.lean` y `Criterio.lean`, y sigue siendo válida. La sección 1 la mejora salvo en los criterios de partición.

Con `ε(β) = (25 + 24 log(2√(7β) + 3))/β`:

| Nombre en Lean | Enunciado | Lados |
|---|---|---|
| `cota_par` | `1 - r ≤ 4 n² ε(β)` | `n` par |
| `cota_explicita` | `(1 - r)(1 - n⁴ ε(β)) ≤ 6 n² ε(β)` | todo `n` |
| `caja_fija` | Para cada `r < 1` hay un `β₀` desde el cual no hay hueco de razón `r` | todo `n` |
| `criterio_falla` | Con tiempos y lado fijos y umbral `e < 1`, la prueba `Z(τ·m³)² ≤ (1+e) Z(2τ·m³)` es falsa desde algún `β` | todo `m` |
| `criterio_par` | Si esa prueba pasa en `β`, `(1-e)/τ ≤ 4 m² ε(β)` | `m` par |
| `criterio_lineal` | Si esa prueba pasa en `β`, `(1-e)/τ ≤ 4m/β` | todo `m` |
| `dos_caras` | En el cubo de lado `4·2^k` hay hueco 0.885 hasta `β = 1/5` y, desde un `β₀(k)`, no lo hay | `4·2^k` |

En los criterios, `τ ≥ 2` es una potencia de 2.

La prueba vieja usaba tres piezas: la forma de Dirichlet, la simetría de centro y una cota de la acción media por Jensen. De Jensen venía el logaritmo. Para lado impar usaba la desigualdad `(½tr A)² + (½tr B)² + (½tr AB)² ≥ ½ - |AB-BA|²/8`, que costaba el término `n⁴`. El lema del núcleo de la sección 1 reemplaza a las dos.

---

## 6. Qué no dice

- **No dice que no haya brecha en volumen infinito.** Dice que la caja tiene que crecer con `β`, al menos en proporción a `β`.
- **No es la escala verdadera.** Se espera que la caja necesaria crezca como una exponencial de `β`.
- **«Hace falta un lado de al menos `(1-r)β/4`» no quiere decir que con ese lado baste.** Se espera que, con `β` grande, la brecha por paso de red tienda a cero en **toda** caja. SYLforge propone incluso una cota así para lados grandes (`papers/neutral.tex`: `C ln β/√β` si `L ≥ C√β/ln β`). La cota lineal es la más útil para lados chicos frente a `β`.
- **No toca la desigualdad (15) ni el continuo.** No los usa ni los prueba.
- **No descarta criterios de varios tamaños** ni pruebas cuyo umbral dependa de `β`.
- El Teorema 3 es para lado fijo. Sus constantes dependen de `n` y no se calcularon.
