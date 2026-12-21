# Cuánto exige realmente la desigualdad de solapamiento

[Dictamen](SOLAPAMIENTO.md) · [Definición previa y sumabilidad](CURL_T00.md) · [Medida de la densidad](CONTRACCION_T00.md)

## 1. Caracterización exacta para una señal positiva

Sea $J(t)=\int e^{-tE}\nu(dE)$ con medida positiva no nula de masa finita y soporte en $[0,\infty)$. Escribir $M=\inf\operatorname{supp}\nu$ y
$F(t)=e^{Mt}J(t)/J(0)$. Entonces $0<F(t)\le 1$, $F$ es decreciente en sentido amplio y $\log F(t)=o(t)$ por la masa positiva de cada vecindad del borde. La información sobre $M$ se cancela en el ángulo,

$$
     \alpha(t)^2=\frac{F(t)^2}{F(2t)}\ge F(t).
$$

Para $t_n=t_0 2^n$, $p>0$, $\gamma\ge0$, $a_n=2^{-pn}(n+1)^{-\gamma}$ hay equivalencia, cambiando constantes independientes de $n$,

$$
   \alpha(t_n)^2\gtrsim a_n
       \quad\Longleftrightarrow\quad F(t_n)\gtrsim a_n. \tag{8}
$$

En efecto, si $\alpha(t_n)^2\ge A a_n$ para todo $n$ tardío, iterar la igualdad logarítmica. El término final $2^{-j}\log F(t_{n+j})$ tiende a cero y se obtiene

$$
 \log F(t_n)=\sum_{j\ge0} 2^{-j-1}\log\alpha(t_{n+j})^2
 \ge\log(A a_n)-p\log 2-\gamma .
$$

Se usó $\log(1+j/(n+1))\le j$ y la media geométrica ponderada de los índices tiene $\sum j\,2^{-j-1}=1$. La conclusión vale tanto para borde cero como positivo. No se puede reemplazar una cota tardía por una selección de tiempos excepcionalmente favorables.

Una cota inferior $\nu([M,M+1/t_n])/J(0)\gtrsim a_n$ basta. En sentido inverso (8) fuerza al menos masa comparable en $[M,M+C\log(t_n/t_0)/t_n]$ para $C>p$ y $n$ grande, por separación de la cola exponencial. No se ha supuesto regularidad de la densidad.

## 2. El exponente exacto que se pide al tensor en cuatro dimensiones

Para la fuente de [CURL_T00](CURL_T00.md), $p=12,\gamma=1$. La [sumabilidad (S+)](CURL_T00.md) impide $M=0$ si se cumple (8), pues $\sum 1/(n+1)=\infty$. Supongamos pues $M>0$ y escribamos $\sigma(dm)$ para la imagen de $\rho(ds)$ restringida a $s>0$ por $m=\sqrt s$. El borde de $\sigma$ es entonces $M$ por la positividad de las pruebas cerca de impulso cero. Elegir $\epsilon>0$ pequeño y fijo. Se tiene, con constantes positivas para $t$ grande,

$$
   F(t)\asymp t^{-7/2}
        \int_{[M,M+\epsilon]} e^{-t(m-M)}\,\sigma(dm). \tag{9}
$$

Para verlo, en (3) de CONTRACCION_T00 con el peso adicional $s^2$ poner $E=m+y$. En el rectángulo $M\le m\le M+\epsilon$, $0\le y\le\epsilon$, todos los factores salvo $y^{5/2}$ están entre constantes positivas, ya que $(E^2-m^2)^{5/2}=y^{5/2}(2m+y)^{5/2}$, $\widehat v(0)=1$ y la prueba temporal es positiva. La integral en $y$ es comparable a $t^{-7/2}$. La parte complementaria está exponencialmente suprimida por $e^{-\epsilon t}$ tras extraer el borde, usando la norma inicial finita. Se absorbe en el término de la derecha por la masa de $[M,M+\epsilon/2]$.

Por tanto (P+) equivale en este contexto a **dos requisitos** para el canal no nulo. El primero es $M>0$. El segundo es

$$
    \int_{[M,M+\epsilon]}e^{-t_n(m-M)}\,\sigma(dm)
       \gtrsim 2^{-17n/2}/(n+1). \tag{10}
$$

Esto no presupone la respuesta a Clay en la deducción original de (P+) a la brecha. Aquí sirve para saber qué hipótesis adicional íbamos a intentar demostrar sin advertirlo. Un átomo en el borde daría $\alpha(t)^2\asymp t^{-7/2}$. Más generalmente, masa acumulada al menos $c\,\delta^{17/2}/(1+|\log(\delta/t_0^{-1})|)$ en $[M,M+\delta]$ basta. Una señal escalar que aparece en una medición numérica por encima de un borde desconocido no certifica esa premisa. El [cálculo de Meyer, SU(3)](https://arxiv.org/abs/0808.3151) mide precisamente elementos del tensor entre el vacío y glueballs y hace extrapolación. Lo uso como motivación física, no como prueba de átomo en el primer borde.

## 3. Refutación dentro de una teoría local con carga correcta

Sea un tensor local conservado simétrico que satisface (W) en una teoría con borde $M>0$ de su canal derivado. Suponer además que hay masa visible arbitrariamente cerca de $M$ por encima de él, por ejemplo en un escalar real masivo libre con tensor canónico, cuyo continuo de dos partículas empieza en $M=2m$. Para ese ejemplo la componente espacial en reposo del par tiene un elemento de matriz no nulo cerca del umbral, pues la parte proporcional a $\delta_{ij}$ contiene el término de masa. El tensor cuadrático normal ordenado no crea una partícula desde el vacío.

Construir la modificación local

$$
    T'_{\mu\nu}=(1+\Box/M^2)^5 T_{\mu\nu}.
$$

Conserva simetría, localidad, covariancia y la identidad (W). Cada potencia positiva de $\Box$ aporta a la carga de conmutador una derivada temporal de una constante o una divergencia espacial de soporte acotado en intervalos de tiempo compactos. Se conserva también la positividad de Wightman por tratarse de derivados reales de los mismos campos. El borde sigue siendo $M$ para el ejemplo de dos partículas, pero la medida en masa se multiplica por $|1-m_{\rm inv}^2/M^2|^{10}$. La integral de (10) es ahora $O(t^{-10})$ por finitud local y por el máximo de $y^{10}e^{-ty}$. Esto contradice (10). Así (P+) puede fallar con brecha positiva, localidad, carga y todos los axiomas usados en la reducción abstracta.

La modificación tiene dimensión ultravioleta superior y cambia las leyes a distancia corta. No refuta (P+) para el representante fijado por la construcción de Wilson. Tampoco se puede hacer pasar por un cambio del suavizado no negativo de integral uno. Con ese suavizado la transformada temporal no se anula en el borde.

## 4. Qué conservar si falla el objetivo fuerte

Para evitar exigir espesor del borde, se puede usar el criterio exacto de la señal original. Para $g_j=-\log\alpha(t_j)^2\ge0$ vale

$$
 M=\frac{-\log(J(t_0)/J(0))-\sum_{j=0}^{\infty}2^{-j-1}g_j}{t_0}.
$$

La identidad se obtiene telescopando, sin suponer una ley de potencia en el borde. Las sumas parciales dan cotas **superiores** de $M$. Una cota posterior de la cola, estrictamente menor que el margen restante, sí daría una cota inferior. Con la estimación de (W) y la prueba de [CURL_T00](CURL_T00.md) se obtendría al menos $M/2$ para el sector del vacío. Esto permite estudiar pérdidas de solapamiento mayores que las de (P+), siempre y cuando se controle su suma ponderada.
