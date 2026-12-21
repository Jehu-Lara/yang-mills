# Consecuencias espectrales y prueba contra la extrapolación

[Estimación de bloques](BLOQUES.md) · [Cociente original](COCIENTE.md) · [Balance](BALANCE.md)

Usamos la notación de BLOQUES. El período temporal puede tender a infinito antes que las longitudes espaciales, porque los errores se acotaron uniformemente en los períodos suficientemente largos. En esta nota el paso temporal vale uno salvo en el último apartado.

## 1. Una familia explícita de observables

Elegir $f(t,x)=u(t)v(x)$ real, suave, no negativa y no nula, con soporte compacto interior al cubo unidad centrado en su punto medio, $u$ simétrica alrededor de ese punto. Usar la orientación espacial $12$ y la tercera diferencia espacial del manuscrito. Construir $W=\exp(-|X|^2/2)$ con los caminos interiores de ese cubo. Para el segundo cubo usar la copia reflejada en tiempo, con centros a distancia $jn$, entero $j\ge2$. La reflexión de sitios puede tener centro semientero. El peso de la cara en la copia debe ser el de la cara reflejada exacta. El error de un sitio respecto al muestreo del perfil simétrico tiende a cero en norma $\ell^2$ y se conserva la estructura de tercera diferencia espacial. En todo el argumento se usan copias discretas exactamente reflejadas.

El prefijo hasta el ancla de cada cubo se cancela en la norma de $X$. Elegir el mismo ancla y regla interior por traslación en cada correlación y reflejar la regla de la segunda inserción. Así se compara la **misma** palabra al variar $j$. Centrar el primer intervalo en $(n-1)/2$ y el segundo en $(n-1)/2+jn$ deja un hueco de $jn-(n-1)$ entre las secciones extremas. Para la medida periódica, cada par de bandas puede colocarse simétricamente respecto de la primera pared si la paridad lo permite, o se usa directamente la traza. Denotar por $C_{n,\beta}(j)$ la expectativa del producto.

Por (1), tanto para una banda como para dos, las expectativas de las exponenciales cuadráticas difieren de las gaussianas por $O_j(\epsilon)$, con $\epsilon=n^3(1+\log n)/\sqrt\beta+1/n$. En efecto son las integrales de las funciones características contra gaussianas estándar independientes de dimensión $D$. Los factores $|\theta|$ y $|\theta|^2$ son integrables. No se ha empleado una aproximación gaussiana de las colas de la medida de Wilson.

## 2. Límite del núcleo

Para pruebas de orientación $12$, la entrada diagonal del multiplicador de $P$ es

$$
 \frac{\sin^2(p_1/2)+\sin^2(p_2/2)}
      {\sum_{\mu=0}^3\sin^2(p_\mu/2)} .
$$

Se obtiene directamente de los símbolos de la diferencia exterior y su adjunta. Centrar las pruebas reescaladas en el origen. Con $k=np$ y $\widehat f(k)=\int e^{-ikx}f(x)\,dx$, la transformada de $h_n$ dividida por $n^2$ converge a $(ik_1)^3\widehat f(k)$ salvo la fase de centrado. En $[-\pi n,\pi n]^4$ se domina por $C_M(1+|k|)^{-M}$ para cualquier $M$ fijo, aplicando sumación por partes en la coordenada mayor a las muestras suaves y usando $n|e^{ik_i/n}-1|\ge2|k_i|/\pi$. La fase relativa del traslado converge a $e^{ijk_0}$. El multiplicador está acotado por uno, lo que justifica el paso al límite en la covarianza. Denotar por $V$ el límite diagonal, estrictamente positivo y finito. El cruzado es

$$
 K(j)=\int_{\mathbb R^4} e^{ijk_0}
 \frac{k_1^6(k_1^2+k_2^2)}{k_0^2+|\mathbf k|^2}
 |\widehat u(k_0)|^2 |\widehat v(\mathbf k)|^2
 \frac{d^4 k}{(2\pi)^4}.
$$

Integrar en tiempo mediante el núcleo $e^{-|\mathbf k||t|}/(2|\mathbf k|)$ de la resolvente unidimensional. Como las bandas están separadas, con $p=|\mathbf k|$,

$$
 K(j)=\int_{\mathbb R^3}
 \frac{k_1^6(k_1^2+k_2^2)}{2p}
 |\widehat v(\mathbf k)|^2
 \left(\int u(t)e^{pt}dt\right)
 \left(\int u(t)e^{-pt}dt\right)e^{-jp}
 \frac{d^3 k}{(2\pi)^3}>0 .
 \tag{2}
$$

Los programas pueden evaluar el caso discreto, pero la positividad y el exponente aquí no dependen de una cuadratura. Hay masa a frecuencias arbitrariamente pequeñas porque las integrales de $u,v$ son positivas. En particular $K(j)\sim c j^{-10}$ con $c>0$ por cambio de escala $\mathbf k=\mathbf y/j$ y dominación exponencial. La potencia resulta de grado ocho en el numerador, menos uno del denominador, más tres de la medida.

## 3. Una contracción común limitada y su refutación a distancias crecientes

Sea $A=1+V$. La fórmula gaussiana del determinante, con $D$ componentes, da

$$
 C_{n,\beta}(j)=C_*(j)+O_j(\epsilon)+o_{n\to\infty}(1),\qquad
 C_*(j)=[A^2-K(j)^2]^{-D/2}.
$$

El último error proviene sólo del paso de la red al multiplicador continuo. Es uniforme en la elección de períodos admisibles. Además $\mathbb E W=A^{-D/2}+O(\epsilon)+o(1)$. Se trata de un límite de escala corta y no del continuo de octubre.

Para $h=b=n$ en pasos de red, escribir

$$
 Y_{n,\beta}(j)=C_{n,\beta}(j)-2C_{n,\beta}(j+1)+C_{n,\beta}(j+2).
$$

Se usa la misma definición para $Y_*$. Por la serie binomial de $(1-K(j)^2/A^2)^{-D/2}$, $C_*(j)-A^{-D}$ es suma positiva de potencias pares de $K$. Cada potencia es una transformada de Laplace de convoluciones positivas. Se puede integrar la segunda diferencia porque equivale a multiplicar por $(1-e^{-\omega})^2$. En consecuencia

$$
 0< r_j=\frac{Y_*(j+1)}{Y_*(j)}<1,\qquad r_j\uparrow1. \tag{3}
$$

La monotonía sigue de logconvexidad. Para el límite basta que el soporte de la medida tras multiplicar por $(1-e^{-\omega})^2$ llegue arbitrariamente cerca de cero. Si el límite fuese menor que uno, la iteración daría decaimiento exponencial, incompatible con esa masa. Más precisamente $Y_*(j)\sim c'j^{-22}$ con $c'>0$. El término de potencia dos aporta ese equivalente por el cambio de escala en las dos copias de (2) y $j^2(1-e^{-(|\mathbf y|+|\mathbf z|)/j})^2\to(|\mathbf y|+|\mathbf z|)^2$. El resto a partir de potencia cuatro cuesta $O(j^{-40})$ incluso sin la ganancia de la diferencia.

**Conclusión positiva.** Para cualquier familia finita fija de tales perfiles no nulos y $2\le j\le J$ fijo, tomar $q=(1+\max_{f,j}r_{f,j})/2<1$. Si $n\to\infty$ y $n^3(1+\log n)=o(\sqrt\beta)$, para todo $\beta$ suficientemente grande en esa sucesión se cumple

$$
 Y_{n,\beta}(j+1)\le q\,Y_{n,\beta}(j)
$$

simultáneamente en esa familia, en todos los toros suficientemente grandes de BLOQUES. Esto da la comparación pedida con prefijo acotado de posiciones en unidades del bloque y palabras concretas. El umbral de $\beta$ puede depender de $J$ y de los perfiles. En particular puede tomarse una subsecuencia diádica con $n$ del orden de $\beta^{1/8}$.

**Refutación.** Dado cualquier $q<1$, elegir primero $j$ fijo tan grande que $r_j>q$. Luego tomar $n,\beta$ en la misma ventana y con períodos admisibles. Para esa sola familia de inserciones cambia el sentido de la desigualdad tentativa. No existe $q$ común para todas estas separaciones con incremento de un bloque en dicha ventana. No se ha permutado un límite no uniforme en $j$.

Esto también afecta a una estrategia que sólo busque posiciones excepcionalmente tardías a cada corte. En el vacío de transferencia los cocientes de segundas diferencias a incremento fijo son no decrecientes en la separación, por positividad espectral. Una vez que el cociente ha superado $q$ en esta prueba, en ese mismo regulador no puede descender más tarde. En el toro periódico la misma monotonicidad vale mientras quepan las bandas, por la suma de exponentes de diferencias de energía de [COCIENTE](COCIENTE.md).

## 4. Una cota superior de la brecha reticular a acoplamiento débil

Sea $g_{\beta,S}$ la brecha de $-\log(T_S/\lambda_0)$ en la sección espacial periódica finita $S$, con vacío simple. Tomar $T\to\infty$ primero a $\beta,n,S$ fijos en (1). El núcleo continuo estrictamente positivo y la positividad operatorial justifican la proyección al vacío como en [FRONTERAS](FRONTERAS.md). Para $j=2$,

$$
 \delta_*=[A^2-K(2)^2]^{-D/2}-A^{-D}>0.
$$

Elegir $n$ como la mayor potencia de dos no superior a $\alpha\beta^{1/6}/(1+\log\beta)^{1/3}$, con $\alpha>0$ fijo suficientemente pequeño según las constantes de (1) y $\delta_*$. Entonces para $\beta$ grande $C_{n,\beta}(2)-(\mathbb E W)^2\ge\delta_*/2$. Aquí no hace falta que $\epsilon$ tienda a cero, basta que su contribución sea menor que la fracción elegida de $\delta_*$. Las dos bandas, al ser reflejos, generan un mismo vector OS con norma a lo sumo uno. Esto se ve cerrando el hueco hasta cero y usando $|W|\le1$ en la medida de probabilidad. La resta de la media elimina el vacío. El hueco efectivo es al menos $n$ pasos. Por el teorema espectral,

$$
 \delta_*/2\le e^{-n g_{\beta,S}},\qquad
 \boxed{g_{\beta,S}\le C\frac{(1+\log\beta)^{1/3}}{\beta^{1/6}}}
 \quad (\min S_i\ge32 n^2). \tag{4}
$$

La constante no está optimizada ni calculada numéricamente. El mismo argumento excluye una cota inferior mayor en un límite espacial de esos vacíos que preserve las correlaciones locales involucradas. No se requiere interponer un límite relativista ni su unicidad.

**Prueba de respaldo con peor exponente.** Prescindir de (3) de BLOQUES, la desigualdad rectangular. Por (2) de BLOQUES y Minkowski, un rectángulo de lados $r,s$ cuesta $Crs/\sqrt\beta$ en norma cuadrática. En el intercambio de caminos esto da $C\ell^2/\sqrt\beta$. Al multiplicar por $O(m^4/\ell)$ y sumar escalas se obtiene $C m^5/\sqrt\beta$ en una corona. Ponderar por $Cn^5/m^6$ y sumar da $O(n^4/\sqrt\beta)$ en lugar de $O(n^3(1+\log n)/\sqrt\beta)$. Los demás términos son menores. Con los mismos caminos se deduce $g_{\beta,S}\le C\beta^{-1/8}$ para $n$ del orden de $\alpha\beta^{1/8}$ y se preservan los resultados de §3 para $n=o(\beta^{1/8})$. Esta variante evita la transferencia con dos índices externos.

## 5. Por qué la cota superior no decide la brecha física

En la construcción de octubre $\beta$ crece como una constante por $\log(1/a)$ según [WilsonRegularity.running](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/ChallengeSpec.lean#L12-L16). En nuestra ventana $an\to0$. Aun cuando $j$ sea tan grande como se desee antes de elegir los cortes, $jan\to0$ para ese $j$ fijo. Una tasa física $m>0$ sólo requeriría el factor $e^{-man}\to1$ para estos incrementos. La cota (4) dividida por $a$ diverge. El espectro podría tener una brecha física positiva o carecer de ella.

La contracción solicitada en tiempo físico pide controlar inserciones renormalizadas que sobrevivan con un mismo incremento $b>0$ **físico**, a separaciones físicas arbitrariamente grandes. No se puede sustituir esa familia total por los $W$ dependientes del corte empleados aquí. El error de (1) ya pierde todo contenido cuando $n$ es comparable a $1/a$. Tampoco se puede recomenzar la demostración declarando que la acción efectiva después de agrupar enlaces es de Wilson con otro $\beta$. Se necesitaría controlar su cambio de medida y las nuevas interacciones.
