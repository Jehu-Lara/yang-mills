# Una condición variacional exacta para las inserciones renormalizadas

[Dictamen](WILSON_B21.md) · [Desigualdad (15)](FASES_A21.md) · [Obstrucción a controles locales](TORCION_B21.md)

## 1. Dos mitades y tres correlaciones

Considerar Wilson SU(2) en un toro con número par de capas temporales. Cortar por dos secciones espaciales opuestas, incluyendo los enlaces espaciales de ambas en la variable $B$. Condicionado $B$, las mitades son independientes e idénticas por reflexión. Esto se deduce de Haar producto y la separación de la acción de plaquetas, repartiendo entre mitades las plaquetas del corte. Si se elige otra convención, debe mantenerse esa separación.

En la mitad positiva colocar la inserción del tensor $T_{11}$ de [FASES, §1](FASES_A21.md), real, con la prueba de esfera. Usar la **combinación completa** de coeficientes renormalizados. Denotar por $F$ la fuente desplazada en tiempo $S/2$ y por $G$ la misma fuente desplazada un tiempo $t$ más. Los soportes se mantienen en el interior con margen en ambos cortes, incluidos los enlaces del representante. Las traslaciones se redondean a sitios. La inserción reflejada se define por reflexión exacta. Si la etiqueta sólo es par en el límite, usar el promedio de representante y reflejo con paridad positiva, verificando que sus correlaciones convergen a las de la misma etiqueta.

Sean $u=\mathbb E[F\mid B]$, $v=\mathbb E[G\mid B]$. Por la factorización,
$$
 A=\|u\|^2=\langle\theta F\,F\rangle,\quad
 B_2=\|v\|^2=\langle\theta G\,G\rangle,\quad
 C=\langle u,v\rangle=\langle\theta F\,G\rangle .
$$
Se corresponden con los tiempos $S,S+2t,S+t$ por traslación. No se necesita un vacío temporal antes del límite. Para $A,B_2>0$ la cantidad objetivo es $\alpha^2=C^2/(A B_2)=e^{-r}$. Su déficit es exactamente
$$
 1-\alpha^2=\frac{\inf_\lambda\|v-\lambda u\|^2}{B_2}
  =\frac{\mathbb E[(u(B)v(B')-v(B)u(B'))^2]}{2 A B_2},
$$
con $B'$ una copia independiente. Las partes proporcionales desaparecen dentro del cuadrado. Acotar por separado los sumandos del determinante pierde esa cancelación.

## 2. Todas las cancelaciones de enlaces interiores a la vez

Sea $\mathcal D_\beta X=\operatorname{div}X+\beta X S_{\rm Wil}$ en las variables de enlace interiores, donde $S_{\rm Wil}$ es la suma de trazas normalizadas de la acción. Se permite a $X$ depender también de $B$. La integración por partes condicional da $\mathbb E[\mathcal D_\beta X\mid B]=0$. Para cada regulador finito y todo $\lambda\in\mathbb R$,
$$
 \inf_X\mathbb E\big[(G-\lambda F+\mathcal D_\beta X)^2\big]
     =\|v-\lambda u\|^2. \tag{B6}
$$
La clase de la izquierda incluye campos polinómicos de grado y alcance arbitrarios en la mitad y su frontera. La desigualdad inferior es proyección ortogonal. Para la otra dirección escribir $w=e^{\beta S_{\rm mitad}}$, $D=G-\lambda F$ y $d=\mathbb E[D\mid B]$. En Haar producto de los interiores, $w(d-D)$ tiene media cero para cada frontera. Resolver
$$
 \Delta_{\rm int}\phi=w(d-D),\qquad X=w^{-1}\nabla_{\rm int}\phi .
$$
El laplaciano tiene núcleo de constantes en este producto compacto conexo. Se invierte en media cero, por ejemplo por series de Peter–Weyl. La fuente es suave incluyendo parámetros de frontera porque el denominador de la media condicional es positivo en un compacto. La solución de media cero y el campo son suaves y $\mathcal D_\beta X=d-D$. La aproximación por truncaciones de Fourier suaves en el producto completo da convergencia en $C^1$ a volumen finito. Las entradas de representaciones de SU(2) son polinomios en coordenadas fundamentales y conjugadas. El promedio por calibre, cuando se requiere, preserva la identidad. Esta construcción acredita el ínfimo sin dar control de coste uniforme ni una manera de obtener $d$ gratis.

Por dualidad elemental $B_2=\sup_W\mathbb E[2W(B)G-W(B)^2]$, donde también bastan polinomios. En consecuencia, para $0<\eta<1$,
$$
 \alpha^2>\eta
 \quad\Longleftrightarrow\quad
 \exists\lambda,X,W:\quad
 \mathbb E[(G-\lambda F+\mathcal D_\beta X)^2]
 < (1-\eta)\,\mathbb E[2WG-W^2]. \tag{B7}
$$
Basta completar el cuadrado en $\lambda$, que alcanza su óptimo en $C/A$. El margen estricto permite aproximar simultáneamente los dos óptimos. La dirección suficiente con $\le$ sigue siendo válida. Esta fórmula usa sólo integrales ordinarias de Wilson. El certificado se puede buscar sin diagonalizar la transferencia. Si se conoce el valor de la proyección, elegirlo como certificado sería circular.

## 3. Cómo se usaría para (15)

Fijar $t_j=T2^j$, $q=10$ o $14$ con las diferencias adicionales. Para cada lista finita en el orden de límites de (15), bastarían certificados de (B7) con
$$
 \eta_j=\frac{2^{-qj}}{j+1} e^{-d_j},\qquad d_j\ge0,\qquad
 \sum_{j=1}^n\frac{d_j}{j+2}\le C_0\log(n+2).
$$
Se admiten pérdidas constantes en el logaritmo y errores que tienden a cero a cada lista fija. Recíprocamente, si (15) es cierta y los tres límites son positivos, el exceso de cada término límite más una constante positiva permite elegir los certificados a cada lista fija para mallas suficientemente finas y volúmenes de la subsucesión. El margen evita un supuesto de compacidad de los campos de control.

El problema sigue siendo estimar la mejora relativa exigida cuando $B_2$ es muy pequeño. La [cota (B5)](TORCION_B21.md) prueba una dificultad específica de la izquierda. Cuando las dos bandas tienen soportes disjuntos incluso tras ampliarlos por las cajas de los controles, los términos no constantes de ambas tienen soportes disjuntos en la base ortogonal de Haar producto. Así el límite inferior de varianza se aplica al menos a la banda de $G$, sin depender de $\lambda$, para controles que son la suma de dos patrones trasladados con las pruebas respectivas. Si se cumple (B1) y $B_2$ permanece acotado, esa clase no puede verificar (B7) al refinar. El argumento no se extiende a los campos colectivos de (B6).

## 4. Control de convexidad a acoplamiento débil

Se puede verificar una objeción cuantitativa bajo la normalización indicada. En el interior de un cubo físico fijo caben $M\ge c a^{-4}$ enlaces con estrellas de plaquetas disjuntas y sin plaqueta común. Condicionados los demás enlaces, sus coordenadas $u_e\in S^3$ son independientes y de densidad proporcional a $\exp(\beta u_e\cdot A_e)$ donde $A_e$ suma seis grapas de norma uno y $|A_e|\le6$. A volumen finito $A_e\ne0$ casi seguramente por analiticidad y densidad respecto de Haar, ya que no se anula en la configuración identidad.

Para $0<\epsilon<1/2$ la franja $-2\epsilon\le u_e\cdot A_e/|A_e|\le-\epsilon$ tiene medida Haar $c_\epsilon>0$. Su probabilidad condicional es al menos $c_\epsilon e^{-6(1+2\epsilon)\beta}$ por comparación directa del numerador y denominador. En ella la hessiana de la acción negativa $-\beta S_{\rm Wil}$ a lo largo de cualquier geodésica unitaria de ese enlace es $\beta u_e\cdot A_e<0$. Luego
$$
 \Pr(\text{ninguna de estas franjas})
 \le \exp[-c_\epsilon M e^{-6(1+2\epsilon)\beta}].
$$
Si $\limsup\beta/\log(1/a)<2/3$, elegir $\epsilon$ pequeño da probabilidad tendiendo a cero. El resultado usa la normalización de traza dividida por dos. No se trasladan coeficientes de otras convenciones sin convertirlos. La prueba controla la aparición de una dirección negativa en el producto de enlaces, no la percolación, la curvatura del cociente por calibre ni la brecha del hamiltoniano. Una sola mala estrella basta para descartar una hipótesis de convexidad simultánea sobre todas las estrellas en una región típica. No descarta argumentos que integren explícitamente las estrellas malas.
