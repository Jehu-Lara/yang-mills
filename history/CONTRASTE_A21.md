# Comprobar una propuesta de solapamiento enlace por enlace

[Dictamen](MALLA_A21.md) · [Fuentes](FUENTES_A21.md)

## 1. Una integral que vale cero

En [Oliver Odusanya, Paper I, pp. 12–13, proposición 4.5(ii)](https://yangmills.dev/papers/yang_mills_mass_gap.pdf#page=12), PDF de 19 páginas consultado el 21 de diciembre de 2026, la prueba imprime una integral con cuatro variables Haar independientes y le asigna $-1/4$. Con la notación de caracteres por espín, la integral es
$$
 \int_{SU(2)^4}\chi_{1}(g_1)\,\chi_{1/2}(g_1g_2g_3^{-1}g_4^{-1})\prod_{i=1}^4dg_i .
$$
Hacer $g_2\mapsto-g_2$ preserva Haar. El primer carácter no cambia, el segundo cambia de signo porque $-I$ es central y actúa por $-1$ en el fundamental. Por tanto la integral es su propia opuesta y vale **cero**. La convención de dividir una traza por dos no afecta la anulación. El último paso de simetría está formalizado en «Haar.enlace» de [Malla.lean](Malla.lean).

El cálculo se refiere literalmente a cuatro enlaces independientes. Con un toro de un solo sitio se identifican enlaces y esa fórmula no representa el mismo problema. En una red con extremos distintos de $e_1$ hay una comprobación adicional para el estado físico. Frente a cualquier vector invariante de calibre, promediar el carácter de un único enlace en uno de sus extremos da cero para todo espín no trivial. El promedio local actúa también sobre los demás enlaces pero deja fijo el otro vector, por ejemplo una plaqueta por el vacío físico. Esta segunda cancelación sí admite la interacción. La simetría de cambiar sólo el signo de un enlace no es en general una simetría del peso de Wilson.

La observación 4.3 del propio PDF rectifica una diagonalización anterior a un sitio. La sección 4.3 de la página 13 deja pendiente justificar el descarte de los demás sectores para la estimación de $L=2$. El error de la integral no refuta el argumento de existencia de brecha en volumen finito del teorema 2.1. La primera página remite a un volumen complementario con correcciones. No comprobé una corrección concreta de esta integral allí, ni audité todas las versiones.

## 2. Por qué la convolución de un enlace no da la masa física del toro

La [síntesis del sitio, etapa 1](https://yangmills.dev/papers/I) presenta una fórmula mediante un coeficiente de representación. Se puede probar directamente qué sucede si se interpreta como $c=I_2(\beta)/I_1(\beta)$ de un enlace en la transferencia completa de Wilson SU(2).

En un toro espacial fijo de lado par $L\ge 6$, trabajar con Haar en el subespacio de calibre invariante y normalizar la parte cinética $K$ para que $K1=1$. Antes de dividir por el máximo autovalor, $T=M K M$ donde $M=\exp(\beta V/2)$ actúa por multiplicación y $V$ es la suma de trazas espaciales normalizadas. Es la factorización simétrica de una transición. Una constante global no importa. Para $\beta>0$, $M$ no es constante. Si $T1=C1$, se tendría $K M=C/M$ con $C>0$ y por tanto
$$
 0\le\langle M-\bar M,K(M-\bar M)\rangle
  =C(1-\bar M\,\overline{M^{-1}})<0
$$
por Cauchy–Schwarz estricta. Así ni siquiera la recta de funciones constantes es estable en esa base.

Hay además una comparación bilateral. Los autovalores de $K$ en bloques de Peter–Weyl son productos de $I_{2j+1}(\beta)/I_1(\beta)$. El mayor factor no trivial es $c\in(0,1)$ por monotonía en el orden entero. Por Gauss el soporte no puede tener una punta libre y el ciclo más corto tiene cuatro enlaces. Una traza de plaqueta satura $c^4$, de modo que $\lambda_0(K)=1$, $\lambda_1(K)=c^4$. Por min–max, para $j=0,1$,
$$
 (\min M)^2\lambda_j(K)\le\lambda_j(T)\le(\max M)^2\lambda_j(K).
$$
Basta cambiar variables $y=Mx$ en el cociente de Rayleigh y acotar $\|M^{-1}y\|^2$ en cada subespacio. Se obtiene
$$
 e^{-\beta\,\operatorname{osc}V}c^4\le
 \lambda_1(T)/\lambda_0(T)\le e^{\beta\,\operatorname{osc}V}c^4 .
$$
En particular a $L$ fijo y $\beta\downarrow0$ el cociente es asintótico a $(\beta/4)^4$, distinto de $c\sim\beta/4$. Esta comparación a volumen fijo no es uniforme en $L$, pues la oscilación usada es extensiva. No evalúa el encierro numérico concreto a $L=2$. Tampoco excluye una definición diferente de un coeficiente efectivo de toda la red.
