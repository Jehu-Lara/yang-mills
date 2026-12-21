# Ensayo de refutación dentro de la propia acción de Wilson

[Dictamen](DICTAMEN_T00.md) · [Lemas de base](BLOQUES.md) · [Contracción de la densidad](CONTRACCION_T00.md)

## La afirmación que se somete a prueba

¿Puede forzarse la contracción física usando la estructura local no abeliana de Wilson y la retirada del corte, sin controlar la relación precisa entre acoplamiento y escala? El siguiente argumento da una obstrucción en otra trayectoria. Se emplean sólo los enlaces de Wilson, con grupo compacto de Lie matricial de dimensión $D>0$, incluido SU(2). No se añade materia ni un término de masa. **La trayectoria no es la del problema de existencia de octubre.**

Sea $a=1/n$ y $\beta=n^{10}$, con $n$ diádico. Los cuatro períodos en sitios serán pares y de tamaño al menos $32 n^2$. Se toma un límite conjunto de volumen y corte, o vacíos temporales a sección espacial finita antes del límite de corte. En particular el volumen físico crece. Se elige esta velocidad para que baste la estimación elemental de transporte por caras y se eviten supuestos sobre el transporte con índices externos.

Se construirá una respuesta de energía mediante pruebas de curvatura, transporte, combinaciones cuadráticas y límites sucesivos. Para tiempos separados su cociente a incremento físico fijo tenderá a uno a gran distancia. El resultado refuta una deducción independiente del ajuste. No identifica los observables con los representantes de grado cuatro del código de octubre ni muestra que la teoría de ese código sea libre.

## 1. Fluctuaciones reescaladas en bandas

Usar las notaciones de [BLOQUES](BLOQUES.md). En cada una de un número fijo de bandas físicas disjuntas tomar pruebas reales de las seis orientaciones $0\le\mu<\nu\le3$ de la forma $f=\partial_1^3 g$ con $g$ suave compacta. Muestrearlas por $h_n=n^{-2} n^3\nabla_1^3[g(\cdot/n)]$. Sea $X(f)$ la suma de las curvaturas proyectadas y multiplicadas por $\sqrt\beta$ con estos coeficientes, transportadas al mismo marco.

Afirmo, como consecuencia de la estimación de BLOQUES, que para cada lista fija de pruebas los vectores tienen límite gaussiano centrado con covarianza de color identidad y proyección sobre dos-formas exactas en $\mathbb R^4$,

$$
 \mathbb E[X^A(f) X^B(g)]_{\rm lim}
     =\delta^{AB}\langle f,d(-\partial^2)^{-1}\delta g\rangle .
$$

Esta fórmula describe la **ley límite**. No afirma convergencia de momentos no acotados. El diferencial exterior y su adjunto son ahora continuos. La justificación no requiere una aproximación uniforme de todos los puntos de un toro.

### Control de las modificaciones al argumento de BLOQUES

1. Elegir un punto de referencia temporal para cada banda y el mismo origen espacial. Ir a ese punto por el eje temporal desde una raíz común. A partir de él llegar a cada sitio avanzando primero en tiempo y después en los ejes espaciales en orden fijo. El prefijo está fuera de la banda pero se cancela exactamente en cada norma de color. El resto está dentro de ella. En la banda reflejada se usan los caminos reflejados. Los segmentos temporales consecutivos sobre el mismo eje se reducen al camino temporal directo, incluso cuando se retrocede. Los caminos completos son por tanto los mismos caminos axiales para todas las caras de una misma orientación. El margen de las bandas deja espacio para los enlaces y el redondeo. En una cara temporal reflejada se puede usar el vértice reflejado como base. Cambiarlo al vértice canónico cuesta el transporte de un enlace sobre esa cara. Por (2) de BLOQUES, Cauchy–Schwarz y el punto siguiente, su error sumado es $O(n^3/\sqrt\beta)$ en media para pruebas fijas.
2. Pasar de un sitio al contiguo con ese orden axial produce un lazo que se llena con $O(1+|x|)$ caras, desplazando el paso unitario por los segmentos posteriores. Por Minkowski y la estimación de energía (2) de BLOQUES, $b_e\le C(1+|x|)/\sqrt\beta$. Los caminos de las pruebas tienen longitud $O(n)$, con constantes dependientes de su soporte físico fijo. Para pruebas en bandas que no caben en un cubo unitario las constantes dependen del tamaño de la banda y de su posición, siempre fijos antes del límite.
3. El cálculo con $d,\delta$ es componente a componente para las seis orientaciones. En una corona de radio $m$ hay $O(m^4)$ enlaces. Multiplicar $C m^5/\sqrt\beta$ por $Cn^5/m^6$ y sumar en escalas diádicas $m\ge n$ da $O(n^4/\sqrt\beta)$. En el centro se usa $C/n$ en vez de $Cn^5/m^6$ y se obtiene el mismo orden. El truncamiento a $R=n^2$ deja $O(1/n)$. Las demás derivadas, incluidas las de los transportes en Haar, son las de BLOQUES §§5–6. Con la elección de $\beta$ queda $O(1/n)$ para cada función característica a frecuencias fijas.
4. La proyección tiene símbolo de exterior por $e^{ip_\mu}-1$ seguido de su adjunto y dividido por $\sum_\mu4\sin^2(p_\mu/2)$. Al reescalar $p=k/n$ converge fuera de cero al proyector continuo. Su norma es uno. La sumación por partes en las muestras suaves da la dominación integrable de [ESCALAS §2](ESCALAS.md). El teorema de continuidad de funciones características da la convergencia en ley. Para la reflexión, la cara de índice temporal cambia signo y las otras no. En una norma cuadrada ese signo desaparece.

Este paso conserva el grupo no abeliano durante toda la integración. La linealización es una consecuencia de que $n^4/\sqrt\beta\to0$. Para la escala física de octubre ese cociente diverge.

## 2. Recuperar una prueba local sin imponer tres derivadas

Fijar una función lisa real compacta $\varphi$ de integral uno en una banda. Se puede aproximar en norma $L^2$ por terceras derivadas en la coordenada espacial $x_1$, sin aumentar el ancho temporal. Para verlo, sea $\xi$ el conjunto de las otras tres coordenadas y $m_j(\xi)=\int x_1^j\varphi(x_1,\xi)\,dx_1$, $0\le j\le2$. Elegir funciones suaves $\eta_j$ en $(1,2)$ con $\int s^i\eta_j(s)\,ds=\delta_{ij}$ para $0\le i\le2$. Existen por la matriz de Gram positiva de $1,s,s^2$ con un peso positivo interior. Poner

$$
 \varphi_R(x)=\varphi(x)-\sum_{j=0}^2 m_j(\xi) R^{-j-1}\eta_j(x_1/R).
$$

Los primeros tres momentos en $x_1$ se anulan y la triple primitiva desde $-\infty$ es suave compacta. El error en $L^2$ es $O(R^{-1/2})$. Aquí $R$ es una distancia física auxiliar, independiente del radio de truncamiento en la prueba anterior. Se fija antes de $n\to\infty$ y se retira **después**. Puesto que el proyector continuo es acotado, las covarianzas gaussianas convergen a las de $\varphi$. No se concluye nada sobre retirar las correcciones lejanas directamente a corte finito.

## 3. Formación de la densidad por límites sucesivos

Para cada orientación usar la función acotada de la norma de color
$Q_\lambda(X)=2(1-\exp(-\lambda^2 |X|^2/2))/\lambda^2$, $\lambda>0$. Formar

$$
 W_{\lambda}=\tfrac12\sum_{i=1}^3 Q_\lambda(X_{0i})
          -\tfrac12\sum_{1\le i<j\le3}Q_\lambda(X_{ij})
$$

y centrar por la media. Es el signo euclídeo de la componente $00$ del tensor de Maxwell, salvo un signo global irrelevante. A cada corte se obtiene una función real invariante de calibre localizada en su banda por cancelación del prefijo. Multiplicar dos copias separadas y tomar primero el límite de Wilson a $R,\lambda,\varphi$ fijos es lícito por acotación y convergencia en ley. Seguir con $R\to\infty$, después $\lambda\downarrow0$ en la ley gaussiana usando $0\le Q_\lambda\le|X|^2$. Finalmente llevar $\varphi$ a una aproximación de la identidad dentro de las bandas. Los tiempos en cada correlación son estrictamente distintos.

Por Wick el centrado elimina las contracciones internas. Las restantes usan sólo el núcleo de Maxwell entre bandas, suave fuera de la diagonal. Al separar los centros por $(t,0,0,0)$, las derivadas de $1/(4\pi^2 |x|^2)$ dan covarianzas $-1/(\pi^2 t^4)$ para las tres orientaciones temporales y $1/(\pi^2 t^4)$ para las tres espaciales, con términos cruzados cero. Por tanto quedan

$$
 C(t)=\frac{3D}{\pi^4 t^8},\qquad
 \mathcal I(t)=\frac{3D}{\pi^4}\left[t^{-8}-2(t+h)^{-8}+(t+2h)^{-8}\right].
$$

Es la respuesta obtenida por la identidad de dos paredes para las perturbaciones construidas. No se ha tomado el límite de la ley completa condicionada en cada frontera. A cada $h,b>0$ fijos,

$$
 \mathcal I(t)\sim\frac{216D h^2}{\pi^4 t^{10}},\qquad
 \mathcal I(t+b)/\mathcal I(t)\longrightarrow1 .
$$

La estructura no abeliana del regulador, la neutralidad de color y la conservación de la energía límite han sobrevivido donde procedía en la prueba. El límite de las correlaciones observadas es libre. No se ha construido en esta nota una teoría de Wightman nueva.

## 4. Qué se refuta y qué queda intacto

No puede haber una estimación de cociente con margen común independiente de estas trayectorias y de todas las aproximaciones descritas, que sobreviva a estos límites y valga a tiempos arbitrariamente tardíos en el sentido de COCIENTE. La conclusión depende de la sucesión de límites. En concreto, una afirmación sobre una única etiqueta reticular fija, con márgenes que se pierdan al retirar $R$ o $\lambda$, requiere un análisis distinto.

En la familia de octubre $\beta/\log n$ tiene límite positivo finito en la notación $n=1/a$. El ejemplo tiene $\beta/\log n\to\infty$. No refuta el enunciado de Clay, el ajuste de octubre ni la proposición de [ENERGIA](ENERGIA.md). Tampoco identifica la combinación anterior de curvaturas con el tensor renormalizado de octubre. Sí muestra qué debe distinguir una prueba basada en la acción local, incluso si el grupo inicial es simple y no abeliano.
