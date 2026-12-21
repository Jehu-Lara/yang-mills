# Del toro periódico a la desigualdad de correlaciones

[Desigualdad original](NOTA.md) · [Cotas para Wilson](TOROS.md) · [Pruebas de refutación](pruebas_termicas.py)

**Proposición condicional.** La curvatura discreta de $\log Z$ en la longitud temporal, medida en tres toros, proporciona una condición suficiente para la brecha. Admite multiplicidad a energía cero. Aquí no se afirma que decaiga exponencialmente en el ajuste físico de Yang–Mills. La prueba trabaja directamente con los momentos de la medida periódica antes de quitar el corte.

## 1. Tres funciones de partición

$L$ es ahora el lado **físico** del toro y $a$ el paso. Para una misma sección espacial de lado $L$, al mismo corte y acoplamiento, sea $Z(t)=\operatorname{Tr}(T^{t/a})$. Es lícito dividir $T$ por su máximo autovalor si se hace lo mismo por paso en las inserciones. Escribir $H=-\log(T)/a$ en el soporte positivo de $T$. Los vectores del núcleo de $T$ no contribuyen a las trazas con intervalos vacíos positivos. Sea $b_a\to b>0$ una duración en pasos enteros. Definir

$$
V_{a,L}=\frac{Z(L+b_a)Z(L-b_a)}{Z(L)^2}-1 .
$$

Se usan los mismos parámetros en los tres toros, incluso cuando la trayectoria depende del volumen. La normalización de energía y el término de volumen en $\log Z$ se cancelan exactamente. Con $p_i=e^{-LE_i}/Z(L)$ y dos energías independientes de esta ley,

$$
 V_{a,L}=\mathbb E[\cosh(b_a(E-E'))-1]\ \ge b_a^2\operatorname{Var}_p(E).
$$

La desigualdad sigue de $\cosh y\ge1+y^2/2$. En particular $V$ detecta dispersión, no el número de estados con igual energía.

En una extracción $L\to\infty$ se pide, para algún $\kappa>0$,

$$
 \limsup_{L\to\infty}\frac1L
 \log\left(\limsup_{a\downarrow0}V_{a,L}\right)\le-\kappa .\tag{V}
$$

Se toma $\log 0=-\infty$. La prueba sólo necesita (V) en una subsucesión que dé **la misma** jerarquía mixta. También bastaría una cota análoga de la varianza con el mismo exponente. El espaciado se retira a volumen fijo.

## 2. Qué ocurre en un toro finito

Sea $W$ una palabra suavizada de campos, con sus puntos en compactos separados en tiempo positivo. Sea $A$ el operador del intervalo de ancho $w$ que contiene la inserción, con margen vacío a ambos extremos. La reflexión conjugada invierte las fronteras y da $A^*$. Sea $t>0$ el espacio vacío entre ambas bandas y $v\ge0$ una traslación adicional. Las longitudes en las identidades finitas están redondeadas en pasos de red. Escribir $P_s=e^{-sH}$, $B=2w+t$. Cortar la integral de Wilson a ambos lados de las bandas da

$$
 C(v)=Z(L)^{-1}\operatorname{Tr}(P_{L-B-v}A^*P_{t+v}A)
 =\sum_{ij}w_{ij}\,e^{-v(E_j-E_i)},\quad
 w_{ij}=\frac{e^{-(L-B)E_i-tE_j}|A_{ji}|^2}{Z(L)} .
$$

Para verlo, se integran los enlaces interiores de cada banda fijando sus dos fronteras y se reparte la raíz del peso espacial entre bandas vecinas. El operador de una banda sin inserción es $P_w$. La invariancia de Haar y de la acción bajo reflexión intercambia los argumentos del núcleo. Para una prueba conjunta dentro de una banda se usa linealidad. Las sumas son finitas en las posiciones a corte fijo y las inserciones son acotadas a ese corte. No se supone que sus normas supremo permanezcan acotadas.

Para una tasa tentativa $m>0$, $h>0$ y $q=e^{-mh}$, fijar las traslaciones $u_i$ de la [nota original](NOTA.md). Usar $h_a$ y $u_{i,a}$ en la malla, y $q_a=e^{-mh_a}$. La forma cuadrática vale

$$
\sum_{ij} w_{ij}
\left|\sum_\ell c_\ell e^{-u_{\ell,a}\omega_{ij}}\right|^2
(1-e^{-h_a\omega_{ij}})(q_a-e^{-h_a\omega_{ij}}),\qquad
\omega_{ij}=E_j-E_i .
$$

Hay diferencias negativas. Su factor es **positivo**. El único signo adverso se da en $0<\omega_{ij}<m$. Para cada prueba fija su contribución en valor absoluto se acota por $\|c\|_1^2$ veces el peso en esa banda. Un vacío simple y una brecha en $H$ no excluyen por sí solos transiciones entre excitados con diferencia arbitrariamente pequeña.

## 3. Cómo controlar los estados excitados con momentos separados

Para un entero fijo $p\ge2$, poner $D=A^*P_t A$, $\widetilde D=A P_t A^*$ y $Y_i=e^{B E_i}D_{ii}$. Entonces $\sum_j w_{ij}=p_iY_i$. Para un margen temporal fijo $\delta>0$, sea $K=P_{\delta/2}DP_{\delta/2}$. Por Jensen en la medida espectral de $K\ge0$,

$$
\sum_i p_i Y_i^p
\le Z(L)^{-1}\operatorname{Tr}(P_{L-p(B+\delta)} K^p)=:M_p.
$$

En efecto, $K_{ii}=e^{-\delta E_i}D_{ii}$ y $(K_{ii})^p\le(K^p)_{ii}$. La traza de la derecha contiene $p$ pares de inserciones con huecos fijos $t$ y $\delta$, más el espacio sobrante. Se exige $L>p(B+\delta)$, lo cual sólo condiciona qué volúmenes se usan para cada $p$ fijo. Repetir con $\widetilde D$ da $\widetilde M_p$ para la medida invertida $\widetilde w_{ji}=e^{-(L-B)E_j-t E_i}|A_{ji}|^2/Z(L)$.

**Hipótesis de regularidad.** Para cada palabra y cada $p$ fijo se necesitan límites superiores finitos de $M_p,\widetilde M_p$ en el orden indicado, y convergencia de las autocorrelaciones a la jerarquía mixta. No se requiere una constante uniforme en $p$ ni una cota de productos de campos coincidentes. Para $p=2$ se necesitan cuatro copias de la palabra.

Fijar $0<\epsilon<m$ y sea $J=\{i:|E_i-\mathbb E_p E|\ge\epsilon/2\}$. Por Chebyshev $p(J)\le 4V_{a,L}/(b_a^2\epsilon^2)$. Si $\epsilon\le E_j-E_i<m$, por lo menos uno de los dos índices pertenece a $J$. Además $w_{ij}/\widetilde w_{ji}=e^{(L-B-t)(E_j-E_i)}$ cuando el peso no es cero. Por Hölder,

$$
\sum_{\epsilon\le\omega_{ij}<m} w_{ij}
\le \left(M_p^{1/p}+e^{Lm}\widetilde M_p^{1/p}\right)
\left(\frac{4V_{a,L}}{b_a^2\epsilon^2}\right)^{1-1/p}. \tag{H}
$$

Para $m<\kappa$ elegir $p$ tal que $m<(1-1/p)\kappa$. El lado derecho desaparece por (V) en el orden de límites estipulado. Para $0<\omega<\epsilon$ el factor adverso está acotado por $h_a\epsilon$ y la suma de pesos es $C(0)$, que tiene límite finito. Finalmente enviar $\epsilon\downarrow0$. Se obtiene exactamente la positividad pedida para cada $m<\kappa$. Una unión creciente de intervalos excluye $(0,\kappa)$. Si sólo están disponibles los momentos para $p=2$, se obtiene al menos $\kappa/2$.

El [argumento de la mezcla](NOTA.md) transfiere esa exclusión a cada fase bajo continuidad, soporte pleno y totalidad. En la versión puntual se retiran las funciones aproximantes de la identidad **después** de los dos límites y antes de aplicar el argumento de fases. No se reclama unicidad del vacío por este camino.

## 4. Comprobación de la interfaz con octubre

La declaración pública de convergencia por sí sola no contenía todas las simetrías necesarias. El código interior permite concretarlas.

* [Source/Construction.lean, 70–98](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Source/Construction.lean#L70-L98) contiene las identidades de traslación, conjugación y transformación bajo permutaciones con signo de las inserciones renormalizadas. Las dos últimas requieren `C.Makes` y superar el umbral del grado. La [aceptación, 34–36](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/checks/AcceptanceSpec.lean#L34-L36) conserva `makes`. Para una palabra fija basta superar finitos umbrales. [Source/Local.lean, 112–166](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Source/Local.lean#L112-L166) da la localización en un conjunto finito de enlaces por grado.
* [Euclid/Words.lean, 58–64 y 119](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Euclid/Words.lean#L58-L119) define las palabras positivas mediante puntos distintos, la reflexión mediante inversión de la lista, conjugación y espejo, y el producto mediante la lectura de la palabra concatenada. [OS/Schwinger.lean, 26 y 80–95](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OS/Schwinger.lean#L26-L95) usa precisamente esos generadores. [Hilbert/Kolmogorov.lean, 34–37](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Hilbert/Kolmogorov.lean#L34-L37) exige densidad de su span. [OS/Dynamics.lean, 57–61](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OS/Dynamics.lean#L57-L61) liga su traslación al semigrupo. Esto identifica la familia total OS de la fuente con mayor precisión que la referencia a palabras de Wightman.
* [PublicWilson.lean, 73–90](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/PublicWilson.lean#L73-L90) usa pesos $a^{4n}$ y pruebas lisas de soporte compacto separado. Una concatenación de copias con márgenes vacíos sigue siendo una prueba de esa clase. Los pesos se multiplican correctamente. La conjugación y reflexión cambian las etiquetas brutas por etiquetas fijas al aplicar las identidades anteriores. Se deben mantener las copias en una carta física interior y lejos de las fronteras de cada banda.

**Control de redondeo.** A volumen apto fijo se puede encerrar la familia de soportes, tras redondear traslaciones, en un compacto común separado. Los momentos reticulares son funcionales lineales continuos en el espacio de Fréchet de pruebas lisas soportadas en ese compacto. La convergencia para cada prueba fija da acotación puntual y por Banach–Steinhaus equicontinuidad. Las pruebas trasladadas convergen en todas las derivadas a las fijas. Por ello el redondeo desaparece al quitar el corte, antes de crecer el volumen. No se necesitó equicontinuidad puntual en todas las posiciones de la malla. Para los productos repetidos se aplica el mismo argumento a cada número fijo de copias y a ambas orientaciones.

Esta comprobación es una lectura de declaraciones y una derivación matemática. No se compiló un adaptador Lean que identifique los núcleos de bandas con las sumas reticulares, ni se reprodujeron las demostraciones de reconstrucción. La conclusión para Wightman utiliza el entrelazamiento del [informe, p. 33](https://alexisdpc.github.io/yang-mills/references/assessment-1-2026-11-10.pdf#page=33).

## 5. Cómo basta el criterio de dos toros

Si en cada regulador de la construcción se cumple una fila de [TOROS.md](TOROS.md) con $as\le\ell$ uniforme y el lado espacial en sitios al menos $cs$, entonces (T) da $R_n\le e^{-C-\mu n}$ para $n=\lceil L/(ac)\rceil$. La brecha logarítmica es al menos $\mu$, con $\mu/a\ge0.03/\ell$. Para $k\ge n$, $R_k\le e^{-\mu(k-n)}R_n$ por la brecha. Para $L$ grande se aplica a $k=(L\pm b_a)/a$ y $L/a$. Tras normalizar el vacío,

$$
 0\le V_{a,L}\le(1+e^{-C-\mu(L-b_a)/a})^2-1.
$$

Así (V) vale con $\kappa=0.03/\ell$, o $0.69/\ell$ bajo los techos del §4 de TOROS. La prueba no invierte los límites.

**Por qué también investigar (V) directamente.** Con $g$ estados de energía cero y un estado de energía $M>0$, $Z(L)=g+e^{-LM}$. El defecto direccional tiende a $(c-1)\log g$ y puede fallar en todas las cajas. En cambio $V$ es de orden $e^{-LM}$. La prueba admite incluso una separación de vacíos que se cierre exponencialmente. En sentido opuesto, una acumulación de energías positivas puede producir una varianza que tienda a cero sólo algebraicamente. Los [controles](pruebas_termicas.py) incluyen estos casos. No se ha deducido (V) para el ajuste físico a partir de positividad, de la ley de corta distancia o de la mera existencia del límite.
