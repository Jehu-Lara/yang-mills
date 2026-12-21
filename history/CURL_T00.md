# Eliminar la órbita nula sin perder la carga

[Dictamen](DICTAMEN_T00.md) · [Discos analíticos](ENERGIA.md) · [Control del canal temporal](CONTRACCION_T00.md)

**Proposición para revisión.** Supongamos las hipótesis de ENERGIA, incluida (W), para el tensor de energía de una fase. Suponer además la ley de Lorentz de un tensor simétrico conservado, con medida de vacío positiva como en CONTRACCION_T00. Si el canal de $\Box T_{00}$ tiene un intervalo sin energía positiva $(0,M)$, entonces el Hamiltoniano en el sector del vacío no tiene espectro en $(0,M/2)$. Aquí se admite de entrada una contribución de masa invariante cero en $T$.

La distinción entre energía y masa invariante importa. En un estado con cuatro-momento $p$ se escribe $s=p^2=(p^0)^2-|\mathbf p|^2$. La nueva inserción multiplica por $-s$ en valores de matriz y por $s^2$ en la medida. Por sí sola no detecta ningún estado de la órbita nula.

## 1. Qué queda ciego y cómo se repara

Sea
$$
 A_{\alpha\mu\nu}=\partial_\alpha T_{\mu\nu}-\partial_\mu T_{\alpha\nu}.
$$
El uso de una derivada antisimétrica y el problema de recuperar traslaciones tienen un antecedente explícito en [el anillo quiral, §§6–7 y apéndice E](https://arxiv.org/pdf/2612.20720v2#page=15). Allí se estudia otra combinación proyectada y se utilizan estimaciones de supersimetría. Aquí la premisa es un hueco de soporte, sin supercorrientes.

Para $s>0$ la forma de vacío del tensor en reposo sólo tiene índices espaciales. Si la norma cuadrada de $n_i n_j T_{ij}$ en esa forma es cero para toda dirección $n$, cada una de las componentes tiene norma cero por polarización y positividad. Por rotaciones, la norma de esa contracción es independiente de $n$. Por eso la medida escalar $\rho$ de (2) de CONTRACCION_T00 detecta toda órbita temporal no nula del tensor. El factor $s^2$ no suprime ninguna de ellas. Que la prueba suavizada de $\Box T_{00}$ tenga hueco $(0,M)$ implica que $\rho((0,M^2))=0$, tomando una bola de impulsos pequeños pero no nulos para cada masa menor que $M$. En particular el tensor completo carece de componentes de masa estrictamente entre cero y $M$.

Sobre la órbita de masa cero, la forma positiva del tensor tiene imagen en la recta $p_\mu p_\nu$, por el argumento del grupo pequeño en CONTRACCION_T00. Se anula entonces $p_\alpha p_\mu p_\nu-p_\mu p_\alpha p_\nu$. La derivada también anula cualquier parte concentrada en el vértice. Por tanto **cada componente de $A$ tiene medida de vacío sin soporte en energía inferior a $M$**. No se está aplicando (W) al campo derivado.

## 2. Un conmutador de transferencia baja sin rotacional

Para una palabra local $B$ y un vector $\psi=\chi(H,\mathbf P)C\Omega$ con soporte de energía-momento en $p^0+|\mathbf p\cdot e|\le a<M/2$, escribir
$$
 D_{\mu\nu}(x)=\langle\Omega,[T_{\mu\nu}(x),B]\psi\rangle .
$$

El argumento de [ENERGIA §§2–3](ENERGIA.md) se aplica a cada componente de $A$ en lugar de $J$. Esos dos apartados sólo emplean el hueco del campo que toca al vacío, la localidad y el espectro futuro, no la carga. En una bola abierta de transferencia cero, común a las finitas componentes, resulta
$$
 q_\alpha\widehat D_{\mu\nu}-q_\mu\widehat D_{\alpha\nu}=0 .
$$
Por conservación se tiene además $q^\mu\widehat D_{\mu\nu}=0$ en todas partes. Esto usa funciones de Wightman, no productos ordenados en tiempo que podrían introducir contactos al derivar.

Elegir $\zeta(q)$ lisa y compacta en esa bola, con $\zeta(0)=1$. Llamar $d_{\mu\nu}$ a la transformada inversa de $\zeta\widehat D_{\mu\nu}$. Es suave. Para todo tiempo fijo es de Schwartz en el espacio, localmente uniformemente con todas las derivadas temporales. En efecto, se ha convolucionado con una función de Schwartz una distribución temperada soportada en $|\mathbf x|\le |t|+R_B$. A tiempo acotado, la distancia euclídea desde un punto de radio espacial grande hasta ese soporte crece linealmente con el radio. Insertar un corte suave igual a uno en el soporte ampliado por un margen fijo y aplicar las seminormas de temperancia a la función trasladada da decaimiento de cualquier orden.

La ausencia de rotacional, la conservación y la simetría dan
$$
 \Box d_{\mu\nu}=0,\qquad
 \partial_0^2 d_{ij}=\partial_i\partial_j d_{00}.
$$
En la primera identidad basta contraer la ecuación de rotacional con $\partial^\alpha$. Para la segunda aplicar dos veces $\partial_0d_{i\nu}=\partial_i d_{0\nu}$ y usar simetría. Haciendo sólo la transformada espacial, para cada tiempo real,
$$
 |\mathbf k|^2\widetilde d_{ij}(t,\mathbf k)
       =k_i k_j\widetilde d_{00}(t,\mathbf k). \tag{C}
$$

**Paso decisivo.** Para $i=j=1$, aproximar cero por el eje 2. La función $\widetilde d_{11}$ se anula allí y es continua en cero. Por el eje 1 coincide con $\widetilde d_{00}$. Por tanto $\widetilde d_{00}(t,0)=0$. La conclusión exige al menos dos direcciones espaciales. No se dividió una distribución singular por $q^2$ en el cono nulo ni se impuso regularidad puntual en las cuatro frecuencias.

## 3. Recuperar la carga

La integral espacial de $D_{00}$ es la constante $c\langle\Omega,[H,B]\psi\rangle$ en el sentido de (W). La integral espacial de $d_{00}$ es la convolución temporal de esa constante con la integral espacial de la inversa de Fourier de $\zeta$. Este intercambio se justifica insertando primero cortes de radio creciente en la variable espacial de salida y probando con una función de Schwartz en tiempo. El núcleo es de Schwartz. En el soporte causal engrosado de $D$, la coordenada espacial de entrada está acotada por $R_B+|t|$, y las cotas ponderadas necesarias para el límite se obtienen de la disminución temporal del núcleo y de la prueba. La integral total del núcleo es $\zeta(0)=1$. La constante queda intacta.

Por (C) la misma integral es cero. Se concluye como en [ENERGIA §4](ENERGIA.md), por totalidad de $B^*\Omega,C\Omega$ y elección de $e$ perpendicular a cada impulso de energía menor que $M/2$. Esto prueba la proposición bajo las hipótesis declaradas. En particular un tensor con sólo una órbita nula visible y, después, un intervalo de masas prohibidas antes de la siguiente contribución no puede ser el tensor que genere las traslaciones de una teoría sin brecha con esos axiomas.

## 4. Un objetivo alternativo de crecimiento polinómico

Usar una sola prueba $u v$ como en CONTRACCION_T00 pero aplicar el laplaciano euclídeo de las cuatro coordenadas a la prueba de la densidad. Por integración por partes en las separaciones, el factor resultante es $E^2-|\mathbf p|^2=s$, salvo un signo irrelevante para el cuadrado. En la red se puede usar la prueba diferenciada suave **fija**, evitando restas de números de malla divididos por $a^2$. Denotar por $J(t)$ la respuesta de Fisher límite de la diferencia a incremento $h$ de esa inserción. La información que interesa sigue siendo de una sola fuente, con una prueba que ha cambiado respecto de la de T00 sin derivar.

En (3) de CONTRACCION_T00 aparece ahora el peso adicional $s^2$. Para $E$ pequeño, la densidad respecto a $dE$ de la respuesta, antes del factor $e^{-tE}$, está acotada por
$$
 C E^{11}\rho((0,E^2]).
$$
En efecto hay $E^5$ procedente del tensor y del volumen de momentos, $E^2$ de la diferencia temporal y $s^2\le E^4$. El átomo en cero se ha eliminado. Por finitud local de $\rho$ la expresión es $o(E^{11})$. Las energías altas se controlan exponencialmente a partir de un tiempo fijo de norma finita. Por dominación o por partición de la integral,
$$
                     t^{12}J(t)\longrightarrow0. \tag{S}
$$

**Condición suficiente que queda abierta.** Si para algún $C<\infty$ y todos los tiempos de una sucesión de duplicación a partir de un $t_0$ se obtiene
$$
                    J(2t)\le C\, t^{12} J(t)^2, \tag{P}
$$
hay brecha. En efecto, con $Z(t)=2^{12} C t^{12}J(t)$ resulta $Z(2t)\le Z(t)^2$. Por (S) existe un tiempo de inicio $t_*$ en esa sucesión con $Z(t_*)<1$. Si $J(t_*)>0$ la iteración y la positividad espectral dan una tasa visible al menos $-\log Z(t_*)/t_*$. La proposición de los apartados anteriores daría al sector entero la mitad de esa tasa. Si $J(t_*)=0$, el canal derivado es nulo y el argumento se aplica para todo $M$, lo que forzaría un sector trivial.

El exponente 12 es el de esta combinación de derivadas y diferencia, no una dimensión anómala postulada. La condición (P) es una **cota superior** de una razón de momentos, no una consecuencia de Cauchy–Schwarz, que va en la dirección contraria. Con $A_t=e^{-tH}$ y el vector OS $w$ ya diferenciado y restado, (P) pide acotar $\|A_t w\|^2/\langle w,A_t w\rangle^2$ por $Ct^{12}$. Su condición espectral equivale a que la proyección del vector normalizado $A_t w/\|A_t w\|$ sobre $w$ no caiga más deprisa que una constante por $t^{-6}$ en la sucesión.

## 5. Intento de romper (P)

Para Maxwell libre, la medida $\rho(ds)$ de la parte cuadrática es proporcional a $ds$, por homogeneidad, positividad y covariancia. La densidad de la nueva respuesta es de orden $E^{13}$ y $J(t)$ de orden $t^{-14}$. En consecuencia $J(2t)/(t^{12}J(t)^2)$ crece como $t^2$. La ley (S) no implica (P). Tampoco basta demostrar que la razón es polinómica con exponente arbitrario.

En la otra dirección, para una medida de prueba positiva con borde $M>0$ pero densidad que se anula como $(E-M)^{13}$, se tiene $J(t)$ proporcional a $e^{-Mt}t^{-14}$ a tiempos grandes y también falla (P). Es una prueba abstracta de que el criterio puede ser innecesariamente fuerte. No se afirma que esa densidad provenga del tensor de Wilson. No se ha deducido (P) de la dinámica ni se ha establecido que sea más fácil que el problema original.

## 6. Medir el ángulo en las paredes de Wilson

Sean $\mathcal B=(X_0,X_H)$ las dos paredes opuestas en el toro y $W'$ la inserción con la prueba diferenciada. Con las dos bandas estrictamente interiores definir

$$
 f_s=\mathbb E[\tau_s(W'-\tau_h W')\mid\mathcal B].
$$

Aquí $s$ traslada la banda, no es una masa. Para tiempos compatibles con la malla y con el espacio disponible, independencia de las mitades dadas las paredes, reflexión y traslación dan

$$
 \mathbb E f_0^2=J_{a,L}(0),\qquad
 \mathbb E f_0 f_t=J_{a,L}(t),\qquad
 \mathbb E f_t^2=J_{a,L}(2t).
$$

En la igualdad central se refleja sólo la primera banda y se expande el producto de diferencias. El desplazamiento de las dos bandas se **suma** en el hueco. Se admite la definición por correlación cruzada para un hueco impar. El producto de señales no centradas necesitaría la resta de medias. Aquí cada diferencia tiene media cero. En el límite se pasan los tres números para cada $t$ fijo, sin tomar límites de las funciones condicionadas. Si son positivos, el coseno límite es

$$
 \alpha(t)=\frac{J(t)}{\sqrt{J(0)J(2t)}}.
$$

Así (P) pide $\alpha(t)^2\ge 1/(C J(0)t^{12})$. Esta formulación usa exclusivamente dos posiciones de la misma perturbación. En una mezcla se toma primero el cociente de los momentos que realmente convergen. El paso a una fase por positividad se hace con el hueco espectral resultante, nunca promediando cocientes.

## 7. Se admite una pérdida logarítmica

Puede debilitarse (P). Para $t_n=2^n t_0$, $t_0>0$, se tiene incluso

$$
 \int_{t_0}^\infty t^{11}J(t)\,dt<\infty,\qquad
 \sum_{n\ge0} t_n^{12}J(t_n)<\infty . \tag{S+}
$$

En (3), para $0<E<P$, usar la cota $C E^7$ antes del factor $s^2$ y de la integración en $\rho$. Por Tonelli la integral en tiempo aporta a lo sumo $11! E^{-12}$. Para cada $s>0$ pequeño queda

$$
  s^2\int_{\sqrt{s}}^P E^{-5}\,dE
      =\tfrac14(1-s^2/P^4)\le\tfrac14.
$$

El átomo nulo no contribuye. Por encima de $P$ se usa la norma finita a $t_0/2$. La serie se deduce integrando en $[t_n/2,t_n]$ por monotonía de $J$ para $n\ge1$.

Por consiguiente basta la siguiente desigualdad de frontera en el límite, para algún $A>0$ y todo $n$ suficientemente grande,

$$
 \boxed{\quad\alpha(t_n)^2\ge
       A\,(t_0/t_n)^{12}/(n+1).\quad} \tag{P+}
$$

En efecto, con $Y_n=(t_n/t_0)^{12}J(t_n)/J(0)$ se obtiene
$Y_{n+1}\le K(n+1)Y_n^2$, $K=2^{12}/A$. Sea $Z_n=2K(n+1)Y_n$. Entonces $Z_{n+1}\le Z_n^2$ porque $(n+2)/(2(n+1))\le1$. La serie (S+) obliga a que $Z_N<1$ para algún $N$ tardío por divergencia de la serie armónica. La cota física para el sector del vacío es al menos $-\log Z_N/(2t_N)$ bajo las hipótesis de la proposición. También se permite reemplazar $n+1$ por $w_n>0$ si $\sup w_{n+1}/w_n<\infty$ y $\sum 1/w_n=\infty$, ajustando el factor 2 en $Z_n$.

**Límite de la mejora.** Para cualquier $\epsilon>0$ tomar el modelo espectral positivo
$\rho(ds)=\mathbf1_{0<s<e^{-1}}ds/[s(\log(1/s))^{1+\epsilon}]$ en unidades fijas. Tiene masa finita. En la integral de (3) con la prueba diferenciada, para $E$ pequeño la cota superior se obtiene de $\int_0^{E^2}s\,ds$ extrayendo el factor logarítmico máximo. La inferior se obtiene en $E^2/4\le s\le E^2/2$. La densidad de respuesta queda entre múltiplos positivos de $E^{11}/(\log(1/E))^{1+\epsilon}$. Por integración en $1/t<E<2/t$ para la inferior, y separación en $E<t^{-1/2}$ y su complemento para la superior, $J(t)$ queda entre múltiplos de $t^{-12}(\log t)^{-1-\epsilon}$. El coseno cuadrado es del mismo orden. Por tanto reemplazar $n+1$ por $(n+1)^{1+\epsilon}$ en (P+) admitiría un espectro sin brecha en esta clase de medidas. Se trata de un límite del razonamiento espectral, sin atribuirle (W) ni una realización de Wilson.

Ni (P+) ni (P) se han probado en el ajuste físico. El control de la suma (S+) tiene la dirección opuesta a una cota inferior de los ángulos.
