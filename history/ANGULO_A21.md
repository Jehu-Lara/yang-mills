# Del promedio al solapamiento y a un criterio que tolera excesos

[Dictamen](MALLA_A21.md) · [Límites](PROMEDIO_A21.md) · [Precedente interno sobre el ángulo](BORDE_SOLAPAMIENTO.md)

## 1. Dos ventanas en vez de integrar toda la trayectoria

Sea $Q$ una señal como en [el teorema de prefijos](PROMEDIO_A21.md). Elegir $S>0$ y poner $H(t)=Q(S+t)/Q(S)$, $\ell=-\log H$. Es una señal de probabilidad con el mismo borde $M$. En esta nota $F_H$ usa $H$ en los tres argumentos, con $T>0$ fijo. Usar este desplazamiento desde el principio en el regulador. Más abajo justificamos también que no cambia el criterio para la señal límite.

Con $c=\log(4/3)$ y $R>0$ poner
$$
 B(R)=\int_{R/2}^R\ell(s)\frac{ds}{s}
      -\int_R^{3R/2}\ell(s)\frac{ds}{s},\qquad
 r(t)=2\ell(t)-\ell(2t).
$$
El cambio de variables en los tres términos da exactamente $F_H(R)=B(R)-B(T)$. Por concavidad de $\ell$,
$$
 r(R/2)\le B(R)/c\le 3\ell(R)-2\ell(3R/2)\le r(3R/2). \tag{8}
$$
En efecto, para una recta $a+bs$ el funcional $B$ vale $ca$. Usar primero la cuerda del intervalo izquierdo, por debajo de la función a la izquierda y por encima a la derecha. La cuerda del lado derecho da la otra desigualdad. Los términos extremo derecho e intermedio son interceptos de cuerdas consecutivas con punto común $3R/2$ y pendientes decrecientes. La identidad y las dos primeras cotas se contrastaron con Opus Max.

Para la señal sin desplazar se aplica lo mismo a $-\log Q$ sin exigir $\ell(0)=0$. Desplazar por $S$ cambia los logaritmos a tiempos grandes en una cantidad acotada, por convexidad de $\log Q$ y acotación de su derivada en toda semirrecta tardía. Por la identidad de las dos ventanas esto altera $F$ en $O(1)$, aunque la estimación ingenua por valores absolutos en la integral completa daría $O(\log R)$.

**Consecuencia.** Hasta constantes aditivas en el presupuesto, (1) equivale en el límite a
$$
 \alpha(t)^2=\frac{Q(S+t)^2}{Q(S)Q(S+2t)}
   \ge C\,\frac{(t/T)^{-q}}{\log(t/T)}\qquad(t\ \text{grande}), \tag{9}
$$
porque $r=-\log\alpha^2$ y cambiar $t$ por un múltiplo fijo cuesta $O(1)$ en el lado logarítmico. Se puede usar sólo tiempos diádicos por monotonía de $r$ derivada de la concavidad. Es el coseno al cuadrado entre el vector probado a tiempo $S/2$ y su evolución euclídea a tiempo adicional $t$. La cota buscada es **inferior**. Cauchy–Schwarz sólo da $\alpha^2\le1$. Para trasladarla desde la red basta un liminf de los cocientes a cada tiempo diádico fijo, con la misma constante y la convergencia no nula de las tres señales en la misma fase.

## 2. Presupuesto que sólo se cumple en promedio entre escalas

Sea $t_j=T2^j$, $j\ge1$, $r_j=r(t_j)$. La identidad diádica ya presente en el estudio del solapamiento da
$$
 \ell(t_j)-M t_j=\sum_{i=0}^\infty 2^{-i-1}r_{j+i}. \tag{10}
$$
Se obtiene telescopando y usando $\ell(t)/t\to M$. Para $q>0$ definir
$$
 e_j=[r_j-qj\log2-\log(j+1)]_+,\qquad
 D_j=\sum_{i\ge0}2^{-i-1}e_{j+i}.
$$
Se admite reemplazar $r_j$ por una cota superior, por ejemplo $[F_H(2t_j)+B(T)]/c$ por (8). También por la cota en el límite de reguladores para ese prefijo. Por (10), la media geométrica de índices tiene $\mathbb E i=1$ y por concavidad de $\log$,
$$
 M\ge \frac{\ell(t_j)-q(j+1)\log2-\log(j+2)-D_j}{t_j}. \tag{11}
$$
En particular si $\int_1^\infty t^{q-1}Q(t)dt$ es finita y
$$
 \sum_{j\ge1}\frac{e^{-D_j}}{j+2}=\infty, \tag{12}
$$
hay un testigo positivo en (11). De lo contrario $t_j^q H(t_j)\ge T^q 2^{-q} e^{-D_j}/(j+2)$, imposible por integración en los intervalos disjuntos $[t_j/2,t_j]$ y monotonía de $H$.

**Condición más fácil de intentar directamente.** Basta
$$
 \sum_{j=1}^N\frac{e_j}{j+2}\le C\log(N+2)\quad\text{para todo }N. \tag{13}
$$
En efecto, para $i\ge0$, $(j+i+2)/(j+2)\le1+i$, de donde
$$
 \sum_{j=1}^N\frac{D_j}{j+2}
 \le C\sum_{i\ge0}2^{-i-1}(1+i)\log(N+i+2)
 \le C'\log(N+2).
$$
Jensen para $x\mapsto e^{-x}$ con pesos proporcionales a $1/(j+2)$ implica (12). Se pueden controlar directamente las sumas finitas de (13) en la red tomando liminf a $N$ fijo. El exceso positivo debe formarse **antes** de acumular. Se toleran picos sin cota uniforme. Por ejemplo la sucesión abstracta $e_{2^k}=2^k$ y cero fuera cumple (13). No se afirma que ese patrón arbitrario se realice por una señal de Laplace. Si se usa el coste de prefijos en vez de $r_j$, sumar una constante común sólo aumenta (13) en $O(\log N)$.

**Relajación adicional.** Aun si (13) falla, $e_j\le\log\log(j+3)+C$ da $D_j\le\log\log(j+4)+C$ por Jensen y sigue cumpliéndose (12). Esto permite un término $\log\log\log(t/T)$ con coeficiente uno además de la corrección crítica. El ejemplo sin brecha de [Z](PROMEDIO_Z.md) con $p>1$ excede el presupuesto principal en $(p-1)\log j+O(1)$ y ya no pasa esta prueba.

## 3. Prueba adversaria del paso de reguladores

Si $\delta_a$ es el borde en unidades de red y la energía física es $E/a$, el argumento de Opus da $\delta_a\le (2a/R)\log[Q_a(R/2)/Q_a(R)]$. Para afirmar $\delta_a$ de orden $a$ se necesita además control inferior uniforme para los propios reguladores. Si $\delta_a=o(a)$ sólo se concluye que sus bordes físicos tienden a cero. Un límite con brecha sigue siendo posible, como en $Q_a=e^{-t}+a e^{-at}$ de [la identidad de defecto](PROMEDIO_A21.md). No se ha usado como premisa una ley de escala del borde.

En Lean se verificaron la propagación finita de costes afines en $j$ y su consecuencia sin borde en «Angulo». La prueba de (12) y (13), los logaritmos, la representación espectral y las cotas para la medida de Wilson quedan fuera de esa formalización.
