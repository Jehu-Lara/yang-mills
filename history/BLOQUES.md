# Curvatura de Wilson en dos bloques separados

20 de diciembre de 2026, México · [Revisión](BALANCE.md) · [Consecuencias espectrales](ESCALAS.md) · [Comprobaciones](ensayo_bloques.py)

**Manuscrito para intentar refutar.** Se obtiene una comparación con Maxwell en una ventana de longitudes que crece con el acoplamiento inverso. Es una deducción propia sometida a comprobaciones internas. No tiene arbitraje, certificación formal ni prioridad acreditada. Se trabaja directamente en la medida periódica de Wilson.

## 1. Proposición y convenciones

Sea $G\subset U(k)$ un grupo compacto de Lie de dimensión $D>0$, fijo. En su álgebra real usar $\langle X,Y\rangle=-\Re\operatorname{Tr}(XY)/k$, extendida al producto de matrices por $\Re\operatorname{Tr}(X^*Y)/k$. Sean $\pi$ la proyección ortogonal real sobre el álgebra y $\|\,\|$ la norma correspondiente. En un toro rectangular 4D con pasos de red unitarios, orientación positiva de enlaces y una cara por sitio y par de ejes, usar la medida de Haar de probabilidad ponderada por

$$
 \exp(-\beta S),\qquad S=\sum_p(1-\Re\operatorname{Tr}(U_p)/k).
$$

Denotar $d$ la diferencia exterior hacia delante y $\delta=d^*$ en cocadenas reales sobre $\mathbb Z^4$, con la base de caras de índices crecientes ortonormal. Así $\Delta=d\delta+\delta d$ es el laplaciano positivo escalar en cada componente.

Sean $n\ge2$ diádico, $R=n^2$ y los cuatro períodos al menos $32R$. Tomar un número fijo de cubos disjuntos de lado $n$ en una región de diámetro $C_0 n$, alineados con la cuadrícula de paso $n$. Se permiten contactos entre las fronteras. Para cada cubo elegir una prueba real suave compactamente soportada en el interior de su versión a escala uno. Usar como peso de cara, en una orientación espacial $12$,

$$
 h_{j,n}(x)=n^{-2} n^3\nabla_1^3 f_j(x/n).
$$

Aquí $\nabla_1$ es la diferencia de un sitio en la variable entera $x$, y se incluyen en $f_j$ las traslaciones de los cubos. Se puede tomar la diferencia hacia delante. Para $n$ grande no se sale del cubo. El exponente tres se utiliza para hacer decrecer el campo auxiliar a gran distancia. No se aplica una diferencia en la dirección temporal.

Sea $Q_x$ el producto de enlaces en un camino desde un origen común hasta $x$, dado en §3. Definir las variables de color

$$
 F_p=\sqrt\beta\,\pi(Q_x U_p Q_x^{-1}-I),\qquad
 X_j=\sum_{p}h_{j,n}(p)F_p .
$$

Se conjugan simultáneamente en el origen. El observable escalar $W_j=\exp(-|X_j|^2/2)$ es local al cubo porque el prefijo de sus caminos es común. Se admite el reflejo temporal de todos los caminos interiores en cubos elegidos.

**Proposición.** Para $\beta\ge 2$, con el período temporal al menos $\log\beta$ además de la condición anterior, poner $P=d\Delta^{-1}\delta$ en la red infinita y $V_{ij}=\langle h_{i,n},P h_{j,n}\rangle$. El operador $P$ es la proyección ortogonal sobre la clausura de las formas exactas. Para vectores $\theta_j\in\mathfrak g$ y $\theta=(\theta_j)_j$ se tiene

$$
 \left|\mathbb E e^{i\sum_j\langle\theta_j,X_j\rangle}
 -e^{-\frac12\sum_{ij}V_{ij}\langle\theta_i,\theta_j\rangle}\right|
 \le C(|\theta|+|\theta|^2)
 \left(\frac{n^3(1+\log n)}{\sqrt\beta}+\frac{1}{n}\right).
 \tag{1}
$$

Las constantes pueden depender del grupo, representación, número de cubos, sus posiciones reescaladas y pruebas. Son independientes de los períodos, $n$ y $\beta$. La proposición controla pruebas específicas y tiempos comparables al tamaño del bloque. **No es una estimación uniforme en la distancia reescalada entre dos bloques.**

## 2. Coste de una cara y de un rectángulo

Escribamos $V_0$ para el volumen en sitios, $T$ para el período temporal y $Z_\beta=\int e^{-\beta S}$. Por compacidad y por la forma cuadrática no degenerada de $1-\Re\operatorname{Tr}(g)/k$ cerca de la identidad,

$$
 \int_G e^{-b(1-\Re\operatorname{Tr}(g)/k)}\,dg\le Cb^{-D/2},\qquad b\ge1.
$$

Para una cota inferior de $Z_\beta$, fijar los enlaces de un árbol generador a identidad mediante transformaciones de calibre. Por Haar, los otros $3V_0+1$ enlaces tienen medida producto antes de ponderar. Esto se comprueba integrando las transformaciones de los vértices sucesivamente a partir de la raíz. Restringir esos enlaces a una bola de radio $c/\sqrt\beta$. Cada cara cuesta a lo sumo $C/\beta$. Para una cota superior de $Z_{\beta/2}$ eliminar todas las caras salvo las temporales entre tiempos consecutivos sin cerrar el último intervalo. Fijados los enlaces temporales, integrar los espaciales desde la capa final hacia atrás. Cada enlace de la última capa restante interviene en una sola cara conservada. Se obtiene

$$
 Z_\beta\ge e^{-CV_0}\beta^{-D(3V_0+1)/2},\qquad
 Z_{\beta/2}\le e^{CV_0}\beta^{-3D V_0(1-1/T)/2}.
$$

La concavidad de $-\log Z_\beta$ da $(\beta/2)\mathbb E_\beta S\le\log(Z_{\beta/2}/Z_\beta)\le C V_0$, pues $T\ge\log\beta$. Por traslación y positividad, para **cada** orientación,

$$
 \mathbb E\|I-U_p\|^2\le C/\beta,\qquad \mathbb E|F_p|^2\le C. \tag{2}
$$

Para el rectángulo de lados $r,s$ en dos ejes sea $w(r,s)$ la expectativa de la traza real normalizada. Vale $w(r,s)\ge w(1,1)^{rs}$ para $\beta$ suficientemente grande y lados menores que los períodos. Detallamos el argumento porque esta mejora sobre la suma de errores por cara afecta al exponente de (1).

Leer el eje de longitud $r$ como tiempo de período $L$. La transferencia sin cargas es $T_0$. La transferencia con dos índices externos en los extremos del camino de $s$ enlaces es $T_s$. En la sección espacial, la convolución temporal de peso de Wilson es positiva por expansión del carácter y su conjugado. Es equivariante bajo calibre independiente en los vértices. Integrar los enlaces temporales proyecta por Haar a invariantes de la acción sobre la sección, tensorizada en el segundo caso con la representación en un extremo y la dual en el otro. La convolución conmuta con esa proyección. La raíz del peso espacial multiplica a ambos lados. Ambas transferencias son positivas y compactas. El operador $M_s$ que multiplica por la matriz del camino dividida por $\sqrt k$, vectorizada con los dos índices, es isométrico y entrelaza las acciones de calibre con las orientaciones elegidas.

Multiplicar los núcleos durante $r$ pasos con índices externos y cerrar por $M_s^*,M_s$ inserta los transportes temporales de esos dos índices. La contracción de los cuatro caminos es la traza normalizada del rectángulo. Así, para $0\le r<L$,

$$
 w(r,s)=\frac{\operatorname{Tr}(T_0^{L-r}M_s^*T_s^r M_s)}{\operatorname{Tr}(T_0^L)}
       =\sum_{\lambda_i>0,j}
       \frac{\lambda_i^L|\langle j,M_s i\rangle|^2}{\operatorname{Tr}(T_0^L)}
           \left(\frac{\nu_j}{\lambda_i}\right)^r ,
$$

con $\lambda_i,\nu_j$ los respectivos autovalores, incluyendo el núcleo en la segunda base. En $r=0$ se usa $0^0=1$. Los pesos suman uno. Jensen da $w(r,s)\ge w(1,s)^r$. Intercambiar ejes en el argumento para el rectángulo de ancho uno da $w(1,s)\ge w(1,1)^s$. No se permutan los períodos de la medida. Por (2),

$$
 \big(\mathbb E\|I-U_{\rm rect}\|^2\big)^{1/2}\le C\sqrt{rs/\beta}. \tag{3}
$$

Esta parte utiliza el método de positividad para lazos rectangulares. Véanse [Lüscher](https://doi.org/10.1007/BF01614090) y [la revisión de desigualdades por reflexión del bootstrap reticular](https://doi.org/10.1007/JHEP03(2025)099).

## 3. Caminos multiescala y por qué importa contar las interfaces

Trabajar en representantes de la red centrados en el origen. Sea $B_m=[-m,m)^4\cap\mathbb Z^4$. Partir $B_n$ en 16 cubos de lado $n$. Partir cada corona $B_{2m}\setminus B_m$, $m=n,2n,\dots$, en cubos de lado $m$. En una región central mayor $B_{2^a n}$, con $a$ fijo, usar todos los cubos de lado $n$ necesarios para incluir las pruebas, ajustando las primeras coronas. En cada cubo principal elegir una esquina como ancla. Llegar a ella desde el origen por segmentos en orden de ejes. Dentro del cubo ir recursivamente del ancla al ancla del hijo diádico que contiene $x$ hasta llegar a un sitio. Cada tramo usa a lo sumo cuatro segmentos rectos. Los caminos interiores pueden reflejarse con el cubo completo. Los segmentos internos no salen de su cubo. Su longitud total hasta un punto de la corona de escala $m$ es $O(m)$.

Para un enlace $e=(x,y)$ poner $g_e=Q_x U_e Q_y^{-1}$ y $b_e=(\mathbb E\|I-g_e\|^2)^{1/2}$. Si los puntos son del mismo cubo principal y su menor ancestro común tiene lado $\ell$, cancelar el prefijo común. El lazo restante se compone de segmentos de longitudes $l_i$ con $\sum_i\sqrt{l_i}\le C\sqrt\ell$, por la serie geométrica de las escalas. Si pertenecen a cubos principales vecinos vale lo mismo con $\ell$ del orden de $m$, incluyendo los caminos desde el origen. Al reordenar los segmentos por eje, cada intercambio de dos tramos perpendiculares inserta un rectángulo conjugado de lados $l_i,l_j$. Cada par se intercambia a lo sumo una vez y los tramos colineales se cancelan al final. Invariancia de norma bajo productos unitarios, Minkowski y (3) dan

$$
 b_e\le C\beta^{-1/2}\sum_{i<j}\sqrt{l_i l_j}\le C\ell/\sqrt\beta.
$$

En una corona de escala $m$ hay $O(m^4/\ell)$ enlaces que cruzan separaciones de hijos de lado $\ell/2$. Esto resulta de contar los $O((m/\ell)^4)$ padres y las $O(\ell^3)$ aristas que cruzan sus planos medios. Hay $O(m^3)$ cruces de cubos principales, también en los bordes de corona. Por tanto, incluyendo un vecindario de radio fijo al contar caras y cubos,

$$
 \sum_{e\text{ en corona de escala }m} b_e
 \le C\,m^4(1+\log m)/\sqrt\beta. \tag{4}
$$

En el centro se usa $m=n$. Para (4) basta cubrir con un número fijo de coronas contiguas. Los caminos no tienen que formar un árbol global. Las rotaciones entre marcos locales se conservan hasta estimar el error.

## 4. Descomposición lineal de las pruebas

Omitir el índice $j$. En $\mathbb Z^4$ poner

$$
 a=\delta\Delta^{-1}h,\qquad c=d\Delta^{-1}h,\qquad h=da+\delta c,\qquad da=Ph.
$$

El núcleo de una diferencia de orden $j$ de $\Delta^{-1}$ está acotado por $C_j(1+|x|)^{-2-j}$. Una demostración usa el símbolo $4\sum_i\sin^2(p_i/2)$. En una partición suave en anillos de frecuencia $\rho=2^{-l}$ alrededor de cero, el multiplicador diferenciado de orden $j$ tiene tamaño $C\rho^{j-2}$ y cada derivada en frecuencia cuesta $\rho^{-1}$. Integrando por partes $M$ veces en la coordenada de $x$ mayor, la contribución es a lo sumo $C_M\rho^{2+j}(1+\rho|x|)^{-M}$. Sumar con $M>2+j$ y añadir la parte suave alejada de cero demuestra la cota.

Como $\|h\|_\infty\le Cn^{-2}$ y $\|h\|_1\le C n^2$, en el centro $|a|+|c|\le C/n$ por suma del núcleo de orden uno. A distancia $m$ mucho mayor que $n$, mover las tres diferencias al núcleo, con lo que

$$
 |a|+|c|\le C n^5/m^6 .
$$

Sea $\chi$ uno en $B_R$, cero fuera de $B_{2R}$, con diferencias a lo sumo $C/R$. Escribir $a_R=\chi a$, $c_R=\chi c$. Por la regla del producto y $h=0$ en el anillo de transición,

$$
 h=da_R+\delta c_R+r_R,\qquad
 \|r_R\|_1\le C n^5/R^3=C/n. \tag{5}
$$

Además $da_R=Ph$ en el soporte de todas las pruebas. Las afirmaciones se usan para $n$ suficientemente grande. Para los pocos tamaños restantes se puede aumentar la constante en (1), con soportes que quepan, usando el momento de primer orden. Todos los cálculos se realizan dentro de un representante sin vuelta del toro.

## 5. Dos cancelaciones en Wilson

En los marcos $Q_x$ el producto de los $g_e$ de una cara es exactamente $Q_x U_p Q_x^{-1}$. Es importante usar la pequeñez de **una cara completa**, no multiplicar $b_e$ por sí mismo como única cota de error.

**Bianchi.** En un cubo elemental el producto de las seis caras orientadas y transportadas a un vértice común en el orden adecuado es identidad. Puede verse quitando una cara, desplegando las otras cinco como disco y cancelando los enlaces interiores tras concatenar las fronteras con caminos al vértice base. Estos caminos tienen longitud limitada por una constante. Linealizar los productos de las seis holonomías completas da suma de términos lineales y un resto acotado por $C\sum_{p\subset Q}\|I-U_p\|^2$. Invertir una cara cambia el signo tras proyectar, pues $\pi(M^*)=-\pi(M)$. Omitir sus transportes interiores cuesta a lo sumo una constante por $\sum_{e,p\subset Q}\|I-g_e\|\|I-U_p\|$. Usando (2) y Cauchy–Schwarz,

$$
 \mathbb E |(dF)_Q|\le C(\beta^{-1/2}+\sum_{e\subset Q} b_e). \tag{6}
$$

**Integración por partes en Haar.** Para $u\in\mathfrak g$ unitario y un enlace de origen $x$, sea $L_e$ la derivada que varía ese enlace por multiplicación izquierda con generador $Q_x^{-1}u Q_x$. Es un campo dependiente de la configuración. Su divergencia respecto de Haar tiene módulo $O(1)$, ya que el camino a $x$ recorre el propio enlace un número acotado de veces. En efecto la parte axial tiene a lo sumo una aparición, y dentro del cubo se eligen siempre esquinas homólogas, formando un camino monótono en cada coordenada. Esto vale también después de reflejar. En una base ortonormal de campos invariantes la divergencia es la suma de las derivadas de sus coeficientes, cada una acotada por ese número de apariciones por una constante del grupo.

Sea $P_p$ la traza real normalizada de la cara. Si $e$ está en $p$, derivar el producto dentro de la traza equivale a insertar el generador transportado hasta el punto de inserción. Para orientación inversa entra con signo contrario y se incluye el propio enlace en el transporte cuando corresponda. En el marco de la cara el generador difiere del firmado $[p:e]u$ en norma a lo sumo $C\sum_{l\subset p}\|I-g_l\|$. Se usa $\Re\operatorname{Tr}(uM)/k=-\langle u,\pi(M-I)\rangle$. La traza es independiente del cambio de marco. Resulta

$$
 \mathbb E\left|\sqrt\beta L_e P_p+[p:e]\langle u,F_p\rangle\right|
 \le C\sum_{l\subset p} b_l . \tag{7}
$$

Para la derivada de la **variable** de color hay que añadir la variación del camino $Q_{x(p)}$. Denotar por $N_e(p)$ sus apariciones del enlace. Se tiene

$$
 \mathbb E\left|\beta^{-1/2}L_e F_p-[p:e]u\right|
 \le C\,{\bf1}_{e\subset p}\left(\beta^{-1/2}+\sum_{l\subset p} b_l\right)
   +C\beta^{-1/2} N_e(p). \tag{8}
$$

En el término directo se reemplaza la holonomía por identidad después de derivar, lo que cuesta $O(\beta^{-1/2})$ en media. La variación del camino es un conmutador con la holonomía menos identidad. Por eso aparece (2) también en el último término.

## 6. Cierre de la estimación

Sea $B=\exp(i\sum_l\langle\theta_l,X_l\rangle)$ y $\phi=\mathbb E B$. Para una prueba $h_j$, (5), (6) y sumación por partes dan

$$
 \mathbb E[B\langle u,X_j\rangle]=
 \sum_e (a_R)_e\,\mathbb E[B\langle u,(\delta F)_e\rangle]+O(\epsilon),
 \qquad
 \epsilon=n^3(1+\log n)/\sqrt\beta+1/n .
$$

En efecto (2) paga el resto $r_R$. Por (4), los errores de (6) ponderados por $c_R$ cuestan en el centro $C n^3(1+\log n)/\sqrt\beta$ y en las coronas a lo sumo

$$
 \frac C{\sqrt\beta}\sum_{m=2^j n,\ j\ge0}
               n^5 m^{-2}(1+\log m)
 \le C n^3(1+\log n)/\sqrt\beta .
$$

La misma cuenta vale para $a_R$ en (7) y para la divergencia, pues $\|a_R\|_1\le Cn^3$. Integrar la derivada de la densidad multiplicada por $B$ da

$$
 \mathbb E[B\langle u,X_j\rangle]=
 \sum_e(a_R)_e\,\mathbb E[\beta^{-1/2}L_e B]+O(\epsilon).
$$

El signo se obtiene de $0=\mathbb E[L_e B+B\operatorname{div}L_e+\beta B\sum_p L_e P_p]$. En (8) el error directo, multiplicado por $|h_l|\le Cn^{-2}$, cuesta a lo sumo $C|\theta|\epsilon$. Para cada cara de las pruebas $\sum_e N_e(p)\le Cn$, y $\|a_R\|_\infty\le C/n$. Por tanto el término de los caminos cuesta $C|\theta| n^2/\sqrt\beta$. El término principal es exactamente

$$
 i\phi\sum_l\langle u,\theta_l\rangle\langle h_l,da_R\rangle
 =i\phi\sum_l\langle u,\theta_l\rangle V_{lj}.
$$

Aquí se conservaron los signos de todos los enlaces y de las caras. Al derivar $\phi(t\theta)$ para $0\le t\le1$ se obtiene la ecuación escalar $\phi'=-t(\theta V\theta)\phi+O((|\theta|+t|\theta|^2)\epsilon)$. El propagador hacia delante tiene módulo a lo sumo uno porque $V$ es semidefinida positiva. Integrar desde $\phi(0)=1$ prueba (1).

**Auditoría mínima.** La cota no supone gaussianidad de las plaquetas individuales, independencia, un calibre global próximo al trivial ni ausencia de sectores topológicos. Si se sustituye (3) por la suma elemental de errores de caras, el coste de un cruce de escala $\ell$ sube de $\ell$ a $\ell^2$. En esa variante se pierde la tasa de (1). Una ruta independiente con caminos axiales y (2) solamente se desarrolla en [ESCALAS](ESCALAS.md).
