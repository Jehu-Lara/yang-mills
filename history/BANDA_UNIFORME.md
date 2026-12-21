# Anexo · Por qué el radio analítico puede elegirse independiente del volumen

[Proposición](WILSON_SOLAPAMIENTO.md) · [Dictamen](SOLAPAMIENTO.md)

Se detallan los argumentos del manuscrito para revisión. El volumen espacial es finito en toda la prueba. Las constantes son uniformes en ese volumen. Se permite un campo complejo distinto $s_p$ por cara espacial, con $\sigma=\max_p |s_p|$. El parámetro temporal es real positivo fijo o está en un pequeño disco complejo alrededor de cero para la continuación del segundo régimen. No se necesita ejecutar un algoritmo por todos los estados.

## 1. Norma por soportes y una actualización

En el producto de copias de SU(2) de los enlaces de la sección usar el álgebra de Fourier de funciones con
$\|f\|=\sum_\pi d_\pi\|\widehat f(\pi)\|_1<\infty$, con norma traza en cada bloque. Contiene los polinomios de coeficientes de representaciones y domina la norma uniforme por inversión. Es submultiplicativa. En efecto cada bloque se escribe mediante descomposición singular como suma de coeficientes unitarios con suma de pesos igual a su norma. Un producto es coeficiente de la representación tensorial, y al descomponer ortogonalmente, Cauchy–Schwarz acota la suma de productos de normas de sus componentes por el producto de las normas iniciales.

El soporte de un bloque es el conjunto de enlaces con espín distinto de cero. Escribir $|f|_E$ para la suma anterior sobre bloques cuyo soporte **contiene** al conjunto $E$. Abreviar $|f|_i,|f|_{ie}$, tomando $|f|_{ee}=|f|_e$. Escribir $|f|_*$ para la suma sobre los bloques no constantes y $\ell(f)=\max_i |f|_i$. Las dos últimas son normas en el cociente por constantes. En volumen finito son equivalentes, pero no se usará un coste de equivalencia uniforme. El soporte de un producto está contenido en la unión. En particular

$$
 |fg|_i\le |f|_i\|g\|+\|f\||g|_i .
$$

La convolución $K_e$ deja fijos los bloques que no usan $e$ y contrae los demás por un factor a lo sumo $q<1$, con $q=r$ para $B$ real positivo. En el disco cerca de cero se toma un $q$ común por las series de Bessel, que convergen uniformemente en el índice tras dividir por $I_1$. Sea $a$ la parte de $u$ que usa el enlace $e$. Definir

$$
 \Phi_e(u)=u-a+\log K_e e^a=K_e u+R_e(a).
$$

La rama del logaritmo se desarrolla en 1. No se exige que el potencial total sea pequeño. Basta $\|a\|\le\delta$ con $\delta$ suficientemente pequeño. Se tiene, con una constante absoluta,

$$
 |R_e(a)|_i\le C\delta |u|_{ie},\qquad
 \|DR_e(a)[v_{\ni e}]\|\le C\delta |v|_e. \tag{5}
$$

En efecto la suma de las normas de las formas multilineales de orden $j$ queda mayorada coeficiente a coeficiente por la serie $-\log(1-(e^z-1))$ y el resto empieza en orden dos. Marcar un factor para la incidencia $i$ o para la derivada da el factor $j$. Los productos y la convolución nunca crean un enlace fuera de los factores. Se obtiene

$$
 |\Phi_e(u)|_i\le |u|_i-(1-q-C\delta)|u|_{ie}.
$$

Elegir $\delta$ con $q'=q+C\delta<1$. Durante una pasada por todos los enlaces $\ell$ no crece. En el paso del propio $i$ su seminorma se contrae por $q'$ y en los demás no aumenta. La composición $\Phi$ cumple $\ell(\Phi(u))\le q'\ell(u)$. Su exponencial es $K e^u$ ya que las partes que no usan $e$ salen de la integral. La elección del orden no afecta a la rama analítica conectada al origen.

## 2. Vacío y derivada global

Escribir $V_{\mathbf s}=\frac12\sum_p s_p\chi_p$, con $\ell(V_{\mathbf s})\le4\sigma$ por las cuatro caras incidentes en un enlace espacial y la norma de la traza igual a dos. En la bola $\ell(u)\le\delta$ la parte no lineal $\Phi(u)-K u$ tiene norma local a lo sumo $2\delta$. Por Cauchy en la recta compleja de cada dirección de norma local uno, su derivada tiene norma de operador $O(\ell(u)/\delta)$ para $\ell(u)\le\delta/4$. Para verlo, la derivada está acotada por una constante en la bola de radio $\delta/2$ y se anula en el origen. Aplicar Schwarz en la dirección radial. En el cociente se tiene $\ell(Ku)\le q\ell(u)$. Por tanto en una bola interior fija la aplicación

$$
      u\mapsto \Phi(u+V_{\mathbf s})\pmod{\mathbb C}
$$

es contracción estricta para $\sigma$ suficientemente pequeño, y envía esa bola en sí misma. La iteración da un punto fijo $u$ holomorfo con $\ell(u)=O(\sigma)$, fijando a cero el bloque constante. El radio y el factor son independientes del número de enlaces. Para parámetros reales $h=e^u$ es positivo, $K(e^{V_{\mathbf s}}h)=c h$ para un escalar $c>0$. Por similitud da el vacío de $T_s$. El mapa, el vacío y la derivada son compatibles con el calibre, pues las convoluciones centrales son bi-equivariantes.

La derivada de la pasada en $u+V_{\mathbf s}$, conservando las constantes, es

$$
       P v=\frac{K(e^{V_{\mathbf s}}h v)}{K(e^{V_{\mathbf s}}h)} .
$$

Es Markov reversible en el caso real para la densidad proporcional a $h^2 e^{V_{\mathbf s}}$. Equivale unitariamente a la transferencia normalizada. En la norma **total** también hay un control uniforme. Si $v_j$ es la derivada transportada antes del enlace $e_j$, por (5)

$$
 \|v_{j+1}\|\le\|v_j\|-(1-q-C'\sigma)|v_j|_{e_j}.
$$

Sumar sobre la pasada y telescopar la diferencia con la pasada lineal $K$, usando $\|K_e\|\le1$ en los pasos posteriores, da

$$
 \|P-K\|\le C'\sigma/(1-q-C'\sigma). \tag{6}
$$

La estimación vale también en el cociente total tomando representantes sin término constante. Allí $\bar P$ tiene norma estrictamente menor que uno en el dominio reducido. La funcional estacionaria $\mu$ se obtiene resolviendo el bloque triangular de $P$ respecto de constantes y su complemento de Haar. Si $b$ es la fila que manda el complemento a constantes, $\mu=(1,b(I-\bar P)^{-1})$. Es analítica y acotada en norma dual, y para reales da la ley reversible anterior.

## 3. Banda y divisor temporal pequeño

Restringir el cociente total al subespacio invariante. A $B>0$ fijo, (6) y la separación libre de [§1](WILSON_SOLAPAMIENTO.md) permiten rodear con un círculo el punto 1 de $\bar P/\lambda$ y separar el resto por un disco de radio menor que 1. La resolvente libre es diagonal por bloques, con norma acotada por el inverso de la distancia al espectro. La serie geométrica en esos contornos asegura que la proyección de Riesz $Q$ es analítica, de rango constante y norma acotada. Se puede excluir también toda la región fuera de los discos por la misma cota de distancia. En volumen finito para $B>0$, los autovectores no nulos del operador físico son suaves por el núcleo suave. Pertenecen al álgebra de Fourier por estimación de Sobolev en el producto compacto, sin exigir constante uniforme para esta inclusión. Así no se omiten autovalores físicos no nulos. La proyección de cociente se levanta restando la media $\mu$ a cada representante.

Para incluir la diagonal débil en $B,s$ (acoplamiento físico fuerte) hace falta evitar una división descontrolada por $\lambda$. Para cada volumen y parámetros espaciales pequeños complejos, las funciones $e^{V_{\mathbf s}}h$ y $e^{V_{\mathbf s}}hv$ son invariantes si $v$ lo es. Todos sus bloques no constantes tras $K$ empiezan en orden al menos cuatro en $B$ por la restricción de Gauss. En $B=0$ el denominador es una constante **no nula**, pues es la exponencial de la pasada construida con logaritmos locales. En el cociente $\bar P=O(B^4)$ en cada volumen. En el círculo de un disco fijo pequeño, (6) es uniforme y $r(B)^4$ está separado de cero. Por eliminación de la singularidad y máximo módulo aplicados a los elementos de matriz en el espacio de Banach, $\bar P/\lambda$ es uniformemente acotado en todo el disco y difiere de $\bar K/\lambda$ en $O(\sigma)$. Como $r(B)=B/4+O(B^3)$, los restantes multiplicadores libres divididos por $\lambda$ tienden uniformemente a cero. Esto da contornos y proyección comunes. El cero temporal es aquí un valor de continuación, no una división de señales físicas nulas.

## 4. Localidad de los coeficientes

Sean $z_p$ los levantamientos centrados de $Q\chi_p$. Usar las matrices
$G_{pq}=\mu(z_p z_q)$ y $U_{pq}=\mu(z_p(\bar P/\lambda)z_q)$, entendiendo el segundo factor mediante cualquier representante. Se usa producto bilineal en la continuación compleja. Para parámetros reales las funciones son reales y $G$ es el Gram usual. Cada entrada es analítica y acotada uniformemente por el álgebra y las cotas anteriores.

Al poner a cero todos los campos salvo los de un conjunto de caras, los enlaces se agrupan en componentes según las caras activas que los unen. En el producto completo $K$ y el peso se factorizan. El vacío y la ley estacionaria se factorizan por unicidad o por la propia iteración. Una función de una unión de componentes permanece en esa unión bajo $P$. Lo mismo para la proyección de banda, por la resolvente o, a parámetros reales, por el cálculo espectral en un subespacio reductor. Las trazas son invariantes incluso si dos componentes comparten un vértice sin compartir enlaces. Las entradas entre dos fuentes en grupos disjuntos se anulan por centrado e independencia. Una componente activa que no toca a ninguna fuente tampoco afecta a la entrada.

Por tanto un coeficiente de grado $m$ de una entrada sólo puede ser no nulo cuando las caras de las dos fuentes están unidas por una cadena de a lo sumo $m$ caras activas, con contactos por enlaces. Para extraer el coeficiente basta fijar en cero los parámetros fuera de su monomio y aplicar la factorización. Este razonamiento se prolonga a $B=0$ por analiticidad. Al igualar los campos, la cota de Cauchy de cada entrada de orden $m$ es $C R^{-m}$ en un disco fijo. Sólo hay $O((1+m)^3)$ destinos y la distancia es $O(1+m)$. La suma de filas de los valores absolutos, incluso con un peso $(1+\mathrm{dist})^2$, converge uniformemente en un disco reducido. Lo mismo vale para columnas.

En origen $G=I$. En la norma matricial de suma ponderada, submultiplicativa por la desigualdad triangular de la distancia, se desarrolla $G^{-1/2}$ por serie binomial. Así
$M=G^{-1/2}U G^{-1/2}$ tiene los mismos controles. Para campos iguales se transforma en Fourier espacial. Extender del toro discreto al continuo sumando desplazamientos mínimos, repartiendo simétricamente los empates a media vuelta. Se preservan la hermiticidad y la realidad de los coeficientes. Las dos derivadas en momento se controlan con el peso anterior. La expansión de orden bajo de la matriz en el espacio de índices determina la extensión empleada, ya que sus vecinos no están a media vuelta.

## 5. Inserciones que cruzan un paso

Para una plaqueta temporal de enlace espacial $e$, la media condicional en la sección anterior es, salvo una constante y el factor dos, la derivada en el parámetro temporal de ese **único** enlace de $\log K(e^{V_{\mathbf s}}h)$, manteniendo $h$ y $V_{\mathbf s}$ fijos. Esto se deduce directamente diferenciando el núcleo normalizado de una transición. Para estimarla colocar $e$ al final de la pasada. Sólo hay que derivar $\log K_e e^a$, con $\|a\|=O(\sigma)$. La derivada del núcleo es acotada en el álgebra por la variación total de su densidad derivada, localmente en $B$, y anula las constantes. El denominador está cerca de uno. El resultado centrado tiene norma total $O(\sigma)$, uniforme en volumen. Si se deriva el vacío junto con el núcleo se estaría calculando otra inserción.

El argumento de factorización vale para esta fuente marcando como origen el enlace $e$. Los coeficientes del vector de productos con $z_p$ tienen suma absoluta uniforme y corrección $O(\sigma)$ al origen libre, también tras ortonormalización. Esto justifica la afirmación de peso por momento usada en (4) y termina el control de volumen. Las cotas de esta prueba se deterioran al llevar simultáneamente $B,s$ a infinito. No se dispone aquí de una transformación de escala que devuelva la acción efectiva a estos discos analíticos.
