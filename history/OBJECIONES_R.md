# Qué refuta la cota y qué la haría plausible en el continuo

[Resultado de malla](R10.md) · [Dictamen](CURVATURA.md) · [Definiciones del canal](CURL_T00.md)

## 1. Contraejemplo de vuelta térmica en la propia transferencia de Wilson

A sección espacial finita, acoplamientos positivos y malla fija, considerar una plaqueta espacial real $W$ en una sección. Suponer la fuente no constante. En SU(2) la transferencia normalizada es compacta, inyectiva y positiva en el espacio invariante. Esto se ve a partir del producto de convoluciones con multiplicadores de Bessel estrictamente positivos y del peso multiplicativo invertible. Es de traza finita por suavidad del núcleo a volumen fijo. Su autovalor superior 1 es simple y la función correspondiente es estrictamente positiva. Hay al menos un elemento de matriz no nulo de $W$ entre el vacío y un estado excitado, ya que $W\Omega$ no es múltiplo de $\Omega$.

Sea $2H$ el período en pasos y $x_i$ los autovalores. Para la diferencia de dos copias de $W$ separadas por $h$ pasos, la respuesta a hueco $k$ adicional, con primera copia a $d$ pasos del plano, es exactamente

$$
 J_k=\frac1{Z}\sum_{ij}|W_{ij}|^2
 (x_i^h-x_j^h)^2 x_i^{2d+k}x_j^{2H-2d-k-2h},
 \qquad Z=\sum_i x_i^{2H}.
$$

Se comprueba expandiendo el cuadrado y usando las tres trazas de la segunda diferencia temporal. Sea $k_*=H-2d-h=2l$ escogiendo la paridad de $H$. En el centro de la señal los pesos son simétricos y proporcionales a
$|W_{ij}|^2(x_i^h-x_j^h)^2(x_i x_j)^{H-h}$.
Los pares de energía igual no contribuyen. Escribir $q$ para el mayor producto $x_i x_j$ con prefactor no nulo. Existe por compacidad y es positivo. Hay sólo un número finito de pares con ese producto.

Tras dividir por $q^{H-h}$, dominación por la suma a un período fijo suficientemente grande prueba concentración en esos pares. También se admite el factor $(x_i/x_j)^{\pm2}$ aumentando el período inicial en cuatro, ya que ambas potencias restantes tienen traza finita. Por tanto

$$
 \frac{J_{k_*+2}}{J_{k_*}}
 =\frac{J_{k_*-2}}{J_{k_*}}
 \longrightarrow
   \sum_{ij:\,x_i x_j=q}\omega_{ij}
       \cosh(2\log(x_i/x_j))>1,
$$

con pesos límite normalizados. En consecuencia $R'_l$ tiende a una constante **positiva** mientras $p/l^2$ tiende a cero. Ambas paredes quedan arbitrariamente lejos del soporte. Esta refutación no depende de ajustar los datos ni de una aproximación numérica.

El mismo argumento funciona para una banda simétrica bajo reflexión cuya matriz efectiva es autoadjunta, siempre que después de la diferencia quede algún par de energías distintas. Para una banda no simétrica la igualdad de los pesos de ambos sentidos necesita comprobarse. El ejemplo de una plaqueta ya refuta una afirmación universal en todos los toros y todas las posiciones. No refuta la extracción original, donde la separación física se fija antes de enviar el volumen a infinito. Tampoco identifica la plaqueta con el tensor renormalizado.

## 2. El valor crítico en el límite para una fuente fija

Para la respuesta continua $J(t)=\int e^{-tE}\nu(dE)$ no nula, con norma finita a tiempo positivo, poner $\nu_t=e^{-tE}\nu/J(t)$ y $g=\log J$. Entonces $g''(t)=\operatorname{Var}_{\nu_t} E$. Para $\delta=2a$, $t=l\delta$,

$$
 \log(1+R'_l)=\int_{-\delta}^{\delta}
        (\delta-|u|)\,g''(t+u)\,du . \tag{22}
$$

Para esta señal muestreada, a $t$ fijo se obtiene $l^2 R'_l\to t^2 g''(t)$. Aun para señales de toro, si hay convergencia de los momentos a todas las separaciones fijas (con redondeos compatibles) en un intervalo abierto, el mismo paso es justificable en el interior mediante las transformadas bilaterales positivas. En efecto, inclinar en el punto de malla central y normalizar da leyes de frecuencias reales, incluidas negativas por el retorno térmico. Las dos separaciones vecinas a distancia física fija dan un momento exponencial absoluto común en un intervalo menor. Por compacidad y unicidad de la transformada de Laplace la ley inclinada converge. El momento exponencial controla el resto de Taylor de orden tres uniformemente en un intervalo aún menor. Así la convergencia de valores sola, sin positividad de esas representaciones o sin margen de tiempos a ambos lados, no autorizaría dividir el error por $a^2$. Sobre una extracción iterada basta aplicar esto en el orden correspondiente o en una diagonal que preserve los momentos. Para el objetivo basta también trabajar directamente con el $J$ límite.

La cantidad relevante es

$$
                    p_*=\limsup_{t\to\infty} t^2\operatorname{Var}_{\nu_t} E.
$$

Si $p_*<12$, escoger $p$ estrictamente intermedio. Por (22) la cota tardía vale en la señal límite muestreada con $l$ suficientemente grande. Si el borde es cero, $-g'(t)$ tiende a cero por concentración en el borde. Integrando $g''\le p/t^2$ hacia infinito se obtiene $-g'(t)\le p/t$, luego $J(t)\ge c t^{-p}$. Esto contradice la [sumabilidad (S+)](CURL_T00.md) para la señal derivada. Este argumento no necesita la cota de calor (H).

## 3. La energía de movimiento aporta 7/2

Para la densidad conservada, prueba diferenciada y borde de masa positivo $M$ del [análisis previo](BORDE_SOLAPAMIENTO.md), descomponer en masa $m$ y energía sobrante $y=E-m$. En un rectángulo pequeño en torno a $m=M$, $y=0$, se tiene
$$
 d\nu \propto y^{5/2} b(m,y)\,dy\,\sigma(dm)
$$
donde $b$ es suave y estrictamente positivo. Es la fórmula espectral de ese análisis. En particular $b$ incluye la prueba, la diferencia temporal y los factores $m^4(2m+y)^{5/2}$. La media angular de la prueba espacial es suave en el cuadrado del momento cerca de cero. Se pueden ignorar fuera de ese rectángulo las contribuciones exponencialmente pequeñas en las razones de momentos de orden hasta dos, porque cada vecindad del borde tiene masa positiva. Definir una ley $\pi_t$ en la porción de masas de ese rectángulo con densidad proporcional a
$e^{-t(m-M)}b(m,0)\,\sigma(dm)$.

El cambio $v=ty$ muestra uniformemente en $m$ que las medias y varianzas condicionales de $v$ son $7/2+O(1/t)$. En efecto, en los tres momentos se reemplaza $b(m,v/t)$ por $b(m,0)$ con error acotado por $C v/t$ y se integra contra la ley gamma de forma $7/2$. La ley marginal de $m$ difiere de $\pi_t$ por un factor uniforme $1+O(1/t)$. Las varianzas de $tm$ bajo ambas leyes son comparables con ese mismo error relativo, tomando el ínfimo en el centro de la desviación cuadrática. La covarianza con la media condicional de $v$ tiene módulo a lo sumo $O(1/t)$ por la desviación estándar de $tm$. La descomposición de varianza da entonces, admitiendo el valor infinito,

$$
 \boxed{\quad p_*=\frac72+
      \limsup_{t\to\infty}t^2\operatorname{Var}_{\pi_t}m .\quad} \tag{23}
$$

Si la segunda cantidad es finita los errores son $o(1)$. Si diverge por una subsucesión, los errores son de orden inferior a la varianza en esa subsucesión. La fórmula presupone $M>0$ y por eso no se utiliza para demostrar su existencia.

* Con un átomo en el borde, la varianza de masa reescalada tiende a cero por dominación de $x^j e^{-x}$ para $j=1,2$. Queda $p_*=7/2$. Para densidad de masa asintótica a una constante positiva por $(m-M)^{a-1}$ con $a>0$, el cambio de variable $t(m-M)$ da $p_*=7/2+a$.
* Incluso en el caso favorable de átomo se tiene $F(t/4-1)/F(t)\to4^{7/2}=128$ con $F(t)=e^{Mt}J(t)/J(0)$. **No se debe imponer (H) al canal físico.** En el retículo de acoplamiento fuerte la fuente usada en la prueba tiene amplitud no nula en momento cero. La conservación del tensor físico introduce el factor de momento que cambia el resultado.

## 4. Una masa positiva con solapamiento suficiente y curvatura sin cota

El criterio punto a punto es estrictamente más fuerte que (P+) en el modelo de medidas espectrales positivas. En unidades fijas elegir $M=1$, $\epsilon_j=\exp(-2^j)$, $j\ge1$, y colocar en $m_j=1+\epsilon_j$ pesos $\epsilon_j^3$. No colocar átomo en 1. Utilizar la densidad anterior en $y$ con $b$ suave positivo cerca del borde y cola integrable a tiempo positivo. Esto es compatible con la forma de dos puntos considerada en (23). No se presume una realización con (W).

Si $\epsilon_{j+1}\le1/t<\epsilon_j$, resulta $\epsilon_{j+1}=\epsilon_j^2>1/t^2$. Sólo ese átomo da masa inclinada sin normalizar al menos $c t^{-6}$. Por la contribución del movimiento, $F(t)\gtrsim t^{-19/2}$ y se satisface (P+) por $\alpha(t)^2\ge F(t)$. Ahora tomar
$$
 t_j=\frac{3\log(1/\epsilon_j)}{\epsilon_j-\epsilon_{j+1}}.
$$
Los átomos $j,j+1$ tienen el mismo peso inclinado antes del factor $b(m,0)$, que tiende al mismo valor. Los anteriores se suprimen al menos por $e^{-t_j\sqrt{\epsilon_j}}$ multiplicado por la masa total, y los posteriores aportan $O(\epsilon_j^{12})$. Cada uno de los dos elegidos tiene peso de orden $\epsilon_j^6$. Las probabilidades tienden así a $1/2$ y
$t_j^2\operatorname{Var}_{\pi_{t_j}} m\ge (1/4-o(1))[3\log(1/\epsilon_j)]^2$.
Por (23) el coeficiente buscado es infinito. Los cambios de modo dominante arruinan la cota local sin arruinar el solapamiento acumulado.

**Decisión de investigación.** Una violación de (R10), o incluso de toda cota $p/l^2$, no basta para descartar la [suma angular (14)](GIRO_WILSON.md). Una prueba que controle los picos en promedio logarítmico podría bastar cuando el control uniforme falle.
