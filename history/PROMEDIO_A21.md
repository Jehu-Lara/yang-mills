# Cuándo se puede quitar el regulador en un promedio

[Dictamen](MALLA_A21.md) · [Criterio previo](PROMEDIO_Z.md) · [Fuente local](ESFERA_A21.md)

## 1. Teorema para una sucesión de reguladores

Trabajar en unidades físicas y en una fase fija. Sean $Q_i$ señales de Laplace positivas de medidas no negativas en $[0,\infty)$, finitas a todo tiempo positivo. Se permite una normalización multiplicativa por regulador. Suponer $Q_i(t)\to Q(t)$ finita y estrictamente positiva a todo $t>0$. La hipótesis se aplica también después de seleccionar una subsucesión. Para tiempo discreto usar la interpolación espectral de la transferencia positiva, descartando su núcleo a tiempo positivo. Convergencia de valores en mallas densas a una función continua basta por monotonía. La traza periódica a temperatura positiva exige un análisis distinto.

La forma de Laplace se conserva. Para verlo, a cada $s>0$ inclinar por $e^{-sE}$. Las masas totales son acotadas y la cola sobre $E>K$ es a lo sumo $e^{-sK/2}Q_i(s/2)$. Compacidad débil y unicidad de Laplace identifican la medida inclinada. Para distintos $s$ son compatibles por la misma unicidad. Desinclinar da $\nu$ y escribimos $M=\inf\operatorname{supp}\nu$.

Definir $g=\log Q$, $c=\log(4/3)$,
$$
 d(t)=g(t/2)+g(3t/2)-2g(t),\qquad
 F(R)=\int_T^R d(t)\,\frac{dt}{t},\quad T>0 .
$$
Los subíndices $i$ indican la misma operación en el regulador. A tiempos positivos $g''$ es una varianza y $d\ge0$. A $R$ fijo se tiene $F_i(R)\to F(R)$ por dominación entre los valores de $\log Q_i$ en $T/2$ y $3R/2$.

**Criterio.** Sean $q>0$, $B$ finito, $R_0>T$. Supóngase
$$
 \int_1^\infty t^{q-1}Q(t)\,dt<\infty,\qquad
 \liminf_{i\to\infty} F_i(R)/c
 \le q\log(R/T)+\log\log(R/T)+B \tag{1}
$$
para cada $R\ge R_0$. Entonces $M>0$. Basta controlar los extremos $R_j=R_0\,2^j$ fijos antes de enviar $i$ a infinito. Por monotonía se paga a lo sumo $q\log2+\log(1+\log2/\log(R_0/T))$ adicional en $B$. Se aceptan errores que tiendan a cero para cada $j$. También vale una ventana creciente con la misma cota para **todos** sus prefijos desde $R_0$. Si el dato es una suma en malla temporal, usar sumas de Riemann de $d_i$ con los pesos logarítmicos correctos. La convergencia es uniforme en compactos por monotonía de $Q_i$ y continuidad de $Q$, usando particiones finitas. El índice de entrada puede depender de $j$.

**Cota cuantitativa.** Poner $S=3T/2$, $x>S$, $2x\ge R_0$, $u=\log(2x/T)$. Con el coste adicional ya incorporado en $B$ si hace falta,
$$
 M\ \ge\ \frac{\log[Q(S)/Q(x)]-q(u+1)-\log u-1/u-B}{x-S}. \tag{2}
$$
En efecto $A(x)=\int_S^x s g''(s)\,ds\le F(2x)/c$ por el núcleo triangular de [Z](PROMEDIO_Z.md). Como $g(t)/t\to-M$ por las cotas de Laplace arriba y abajo en el borde, la convexidad da $g'(t)\to-M$. Por Tonelli
$$
 g(S)-g(x)-M(x-S)=\int_S^\infty(\min(x,s)-S)g''(s)\,ds
 \le x\int_x^\infty A(s)\frac{ds}{s^2}.
$$
En la última integral sustituir $s=xv$ y usar $\log(u+\log v)\le\log u+(\log v)/u$ junto con $\int_1^\infty(\log v)dv/v^2=1$. Sale (2). Si ningún numerador tardío fuera positivo, $Q(x)\ge Cx^{-q}/\log(2x/T)$ para todo $x$ grande con $C>0$, imposible por (1). El testigo usa dos tiempos finitos **y** el control de los prefijos futuros. El dato de dos tiempos por sí solo no certifica el borde.

## 2. Intentos de refutación

**Última escala.** Para $q=7$ o $10$, tomar $r=q+2$, $0<a<1$,
$$
 Q_a(t)=e^{-at}\big[a^r+(1+t)^{-r}\big],\qquad R_a=a^{-2}.
$$
Es una medida gamma trasladada y un átomo de peso $a^r$ en $a$. El factor exponencial desaparece en $d_a$. Integrar el núcleo triangular sobre todo $(0,\infty)$ da
$$
 F_a(R_a)\le c\int_0^\infty s(\log[a^r+(1+s)^{-r}])''ds
     = c\log(1+a^{-r}).
$$
La igualdad final es integración por partes. Por tanto el promedio final dividido por $c\log(R_a/T)$ tiene límite superior a lo sumo $r/2<q$. En cambio $Q=(1+t)^{-r}$ cumple la integrabilidad, tiene borde cero y $d(t)\to rc$. La cota en los prefijos falla. La familia es espectral abstracta. No se le atribuye origen en Wilson.

**Pérdida de la señal.** Para $Q_a=e^{-6t/a}$ vale $F_a=0$ en cada prefijo. Ninguna normalización común produce un límite finito y positivo a dos tiempos distintos. Éste sí es el comportamiento del modo de plaqueta del hamiltoniano eléctrico libre con unidad $1/a$.

**El criterio suficiente admite falsos negativos.** $Q=e^{-mt}(1+t)^{-r}$ con $m>0$, $r>q$, tiene brecha pero falla (1). Un traslado de todas las energías deja $d$ idéntica. El contenido adicional de (1) es la integrabilidad.

## 3. Identidad que conserva la información sobre el origen de energías

Definir $b=\tfrac12\log(27/16)$ y
$$
 J(T)=\tfrac12\int_{T/2}^{T}g(s)\frac{ds}{s^2}
       -\tfrac32\int_T^{3T/2}g(s)\frac{ds}{s^2},\qquad
 I(T,R)=\int_T^R d(t)\frac{dt}{t^2}.
$$
Una constante añadida a $g$ no cambia $J$. Cambiar variables en cada término da $I(T,R)=J(T)-J(R)$. Como $g(Rv)/(Rv)\to-M$ uniformemente para $1/2\le v\le3/2$, $J(R)\to bM$. Resulta
$$
 bM=J(T)-I(T,\infty),\qquad
 b(M-\liminf_i M_i)=\lim_{R\to\infty}\limsup_i I_i(R,\infty). \tag{3}
$$
La segunda igualdad sale de $I_i(R,\infty)=J_i(R)-bM_i$ y la convergencia local. Vale también permutando liminf y limsup. En particular $\limsup_i M_i\le M$. La identidad da una condición necesaria y suficiente sin suponer (1) y sin conocer $M_i$. Basta y es necesario que para algún $\epsilon>0$ y todo extremo fijo $R>T$ se tenga $\lim_i I_i(T,R)\le J(T)-\epsilon$. Entonces $M\ge\epsilon/b$. El margen es la incógnita dinámica.

Ejemplo con energías estrictamente positivas, $Q_a=e^{-t}+a e^{-at}$ tiene $M_a=a\to0$, $M=1$. Para todo $R$ fijo, $I_a(R,\infty)\to b$. El área perdida en el límite se puede calcular exactamente. El argumento de ventanas fue contrastado con Neon. La desaparición de colas se entiende con los límites iterados de (3), sin exigir uniformidad sobre reguladores arbitrarios alejados de cero.
