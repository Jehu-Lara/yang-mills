# Qué falla incluso si el vecino se cambia en equilibrio

[Índice de la revisión](REVISION.md) · [Comparación por fronteras](FRONTERAS.md) · [Control del cálculo local](verificar_influencia.py)

## 1. Proposición sobre la medida de Wilson a acoplamiento débil

Trabajamos en toros periódicos 4D de lados enteros al menos cuatro, con $G\subset U(k)$ un grupo compacto de Lie de dimensión real $D\ge1$. Se usa la imagen matricial efectiva y el peso $\exp(\beta\sum_p P_p)$, $P_p=\Re\operatorname{Tr}(U_p)/k$. La representación se mantiene fija. Sea $K_e(U)$ la ley de un enlace $e$ condicionada en todos los demás. Elegir $U$ con la medida de Wilson y **remuestrear** un vecino $f$ que comparte una plaqueta con $e$, independientemente del valor anterior dado el resto, con ley $K_f(U)$. Llamar $U^{(f)}$ a la configuración así obtenida.

Definir una influencia media específica, con variación total entre cero y uno,

$$
 I_{ef}(\beta)=\mathbb E\big[\|K_e(U)-K_e(U^{(f)})\|_{\rm TV}\big].
$$

**Resultado.** Uniformemente en los cuatro lados y en la elección de vecinos,

$$
 \lim_{\beta\to\infty} I_{ef}(\beta)
 =p_D:=\mathbb P\!\left\{|Z|<\frac{|G_D|}{6\sqrt 2}\right\},
 \qquad Z\sim N(0,1),\quad G_D\sim N(0,I_D)
 \ \text{independientes}. \tag{I}
$$

En particular la suma por fila tiende a $18p_D>1$. Para SU(2) el límite por vecino es $0.14868048\ldots$ y la suma $2.67624869\ldots$.

**Alcance.** El criterio de Dobrushin habitual utiliza un supremo. Reemplazarlo sin más por esta media no constituye un teorema de comparación. Aquí se prueba que ni siquiera la desigualdad numérica de suma menor que uno sobrevive a ese reemplazo. Esto no descarta estimaciones de bloque, combinaciones con signo, comparaciones en otra distancia ni la brecha. El objeto (I) es local. No mide la velocidad de relajación en tiempo físico.

## 2. Por qué las caras del entorno se aplanan, uniformemente en el volumen

Sea $V$ el número de sitios y $S=\sum_p(1-P_p)\ge0$. Escribir $F(\beta)=-\log\int e^{-\beta S}dU$ con Haar de probabilidad. La concavidad y $F(0)=0$ dan $\beta\mathbb E_\beta S\le F(\beta)$. Para cada $\eta>0$ existe un entorno de la identidad de masa $a_\eta>0$ tal que, si los cuatro enlaces están en él, $1-P_p\le\eta$. Restringiendo los $4V$ enlaces a ese entorno,

$$
 \mathbb E_\beta S/V\le6\eta+4\log(1/a_\eta)/\beta .
$$

Por traslación, la esperanza de cada sumando individual está acotada por el lado derecho, también para secciones desiguales. Primero aumentar $\beta$ y después disminuir $\eta$. Así converge a cero uniformemente. Como $1-P_p=\|I-U_p\|_{\rm HS}^2/(2k)$, cualquier lista de tamaño acotado de caras se aproxima en probabilidad a holonomía identidad. No se asegura que todas las caras de un volumen creciente lo hagan a la vez.

Bastan las caras incidentes a $e$ o $f$. Son once. El conjunto de variables de este entorno es un producto compacto de tamaño acotado. Hay sólo un número finito de patrones de incidencia. Para toda sucesión de entornos en que estas caras tienden a la identidad, se puede escoger una subsucesión que converja a un entorno plano en esas caras. No se necesita fijar el calibre global.

## 3. Cálculo local condicionado

Fijar provisionalmente todos los enlaces salvo $f$, incluido el valor actual de $e$. Considerar una sucesión de estos datos que converge a la restricción de un entorno plano como en §2. El dato de $f$ omitido en el límite plano es único, pues una sola de sus caras determina el enlace que la cierra. Usar en el álgebra de Lie el producto

$$
 \langle X,Y\rangle=-\Re\operatorname{Tr}(XY)/k .
$$

Es positivo e invariante por adjunción. Para variaciones por multiplicación izquierda, $\Re\operatorname{Tr}(\exp X)/k=1-|X|^2/2+O(|X|^3)$.

Sea $S_f$ la suma de $P_p$ en las seis caras que contienen $f$. En el entorno límite su máximo es único, igual a seis, y el Hessiano en el máximo es $-6I$. En efecto cada cara con los demás enlaces fijos es una traslación del carácter normalizado o de su inverso. El máximo uno exige que el producto sea identidad. Por compacidad fuera de una carta pequeña hay separación estricta y dentro rige concavidad estricta en coordenadas locales. Por continuidad de derivadas y el teorema de la función implícita para entornos próximos hay un único máximo $f_0$ que converge al plano. Con ese $f_0$ fijado, maximizar de igual forma $S_e$ sobre $e$ y llamar $e_0$ al resultado. Es importante que $f_0$ use el $e$ real, mientras $e_0$ se usa sólo como origen común para comparar dos leyes.

Escribir $s=\sqrt{6\beta}$, $f=\exp(Y/s)f_0$, $e=\exp(X/s)e_0$ en esas cartas. Los dos valores de $f$, anterior y nuevo, son condicionalmente independientes con la misma ley. Sus coordenadas $Y,Y'$ convergen en variación total a dos gaussianas estándar independientes en dimensión $D$.

Para ver qué sucede con $e$, en la cara común las variaciones de los dos enlaces se transportan al producto por transformaciones ortogonales $R_e,R_f$ del álgebra. Incluyen el signo y la conjugación de los enlaces inversos. En el entorno plano la parte cuadrática de la cara es

$$
 -\tfrac12|R_e X+R_f Y|^2 .
$$

Aquí se muestran los desplazamientos sin el divisor $s$. La derivada del carácter en la identidad es cero, por lo que no interviene la segunda derivada del producto de grupo. Sólo una cara contiene a ambos enlaces. Por ello el Hessiano mixto de $S_e$ en el límite es $-O$ con $O=R_e^*R_f$ ortogonal. Restar el valor en $X=0$ a $Y$ fijo elimina todos los términos independientes de $X$. Como la derivada en $X$ a $(0,0)$ se anula exactamente por la elección de $e_0$, en compactos de $X,Y$ se obtiene

$$
 \beta[S_e(\exp(X/s)e_0,\exp(Y/s)f_0)-S_e(e_0,\exp(Y/s)f_0)]
 =-\tfrac12|X|^2-\tfrac16\langle X,OY\rangle+o(1).
$$

En consecuencia la ley condicional de $X$ a $Y$ fijado converge en variación total a $N(-OY/6,I_D)$, uniformemente en compactos de $Y$. No se presupone una tasa de aplanamiento comparada con $\beta^{-1/2}$. Centrar en los máximos de los entornos reales elimina esa exigencia.

**Justificación de los límites de densidades.** En cartas de radio fijo suficientemente pequeño, los Hessianos respecto al enlace que se integra son uniformemente negativos definidos para todos los entornos de la cola de la sucesión. Para $|Y|\le M$ el gradiente en $e_0$ es $O(M/s)$ por el teorema del valor medio. El integrando reescalado de $X$, descontado su valor en el origen, tiene mayorante $C\exp(-c|X|^2+C_M|X|)$ con $c>0$, incluido el jacobiano suave de Haar. Fuera de la carta la separación del máximo acota la integral reescalada por $C s^D e^{-c'\beta}$. Para $f$ el mismo argumento tiene gradiente cero. Los jacobianos en el origen se cancelan al normalizar. Truncar primero a una bola grande y usar Taylor en ella da convergencia en $L^1$ de las densidades normalizadas y masa exterior despreciable. Esto permite comparar en la **misma** carta las leyes de $e$ para $Y$ y para $Y'$. Los valores de $Y,Y'$ fuera de compactos se controlan por tightness de las dos leyes y la cota uno para la variación total.

## 4. Cálculo del límite y uniformidad

Dos gaussianas de covarianza identidad con distancia de medias $\delta$ tienen variación total $2\Phi(\delta/2)-1$, integrando en el semiespacio en que domina la primera densidad. En nuestro caso $\delta=|Y-Y'|/6$ y $Y-Y'$ tiene ley límite $\sqrt 2 G_D$. Se obtiene (I) para el promedio condicionado en los demás enlaces. El resultado no depende de $O$.

Para pasar a la medida completa, la función promediada sobre ambos valores de $f$ es acotada por uno y sólo depende del entorno sin $f$. En cualquier sucesión que se aproxima a las once caras planas, toda subsucesión tiene una subsucesión convergente en el entorno compacto, y el cálculo anterior da el mismo límite. De fallar la convergencia uniforme del promedio, §2 permitiría elegir entornos de defecto tendiente a cero con una desviación fija, contradicción. Esto cubre toros que crecen arbitrariamente rápido.

Con $t=1/(6\sqrt2)$, por simetría angular $p_1=2\arctan(t)/\pi$. Se tiene $p_D\ge p_1>1/18$ usando $\arctan t\ge t-t^3/3$. Para $D=3$ la dirección de $(Z,G_3)$ es uniforme en $S^3$ y la primera coordenada tiene densidad $(2/\pi)\sqrt{1-x^2}$. Integrar hasta $t/\sqrt{1+t^2}$ a ambos lados de cero da

$$
 p_3=\frac{2}{\pi}\left(\arctan t+\frac{t}{1+t^2}\right).
$$

## 5. Intentos de refutación y antecedentes

* Una prueba alrededor de la identidad global fallaría por la libertad de calibre y las holonomías del toro. Sólo se usaron once productos de cara y bases locales relacionadas por isometrías.
* Si se toman dos enlaces $f$ de configuraciones independientes completas, sus marginales de Haar no representan el experimento. Aquí se fija el mismo exterior, incluido $e$. Si se usa una sola fluctuación en lugar de la diferencia de dos, se pierde el factor $\sqrt2$.
* El término de la cara compartida entra una vez. En redes degeneradas con más caras comunes la matriz mixta puede cambiar. Por eso se excluyen toros de lados menores que cuatro.
* La suma se ha calculado después de tomar valores absolutos en variación total. La derivada de la media gaussiana tiene signos y rotaciones. La suma absoluta no permite descartar cancelaciones de operadores ni restricciones a observables de calibre.

Se contrastaron las nociones con el [trabajo de umbral de Dobrushin para SU(2)](https://aixiv.online/pdf/2611.02636v1#page=2), las [estimaciones con perturbaciones acotadas](https://rstation.ai/problems/yang_mills/papers/10) y la [energía libre de Chatterjee](https://arxiv.org/abs/1602.01222). No se usa una expansión asintótica global de la energía libre. La búsqueda de antecedentes sobre remuestreo local no garantiza originalidad de (I). La derivación es manuscrita y requiere revisión independiente.
