# Una cota directa en la medida de Wilson a acoplamiento fuerte

[Dictamen](MARGEN_V.md) · [Definición de la prueba de reposo](REPOSO_V.md) · [Código Lean](Reposo.lean)

## 1. Enunciado exacto

Sobre la medida positiva de Wilson SU(2) de [WILSON_SOLAPAMIENTO](WILSON_SOLAPAMIENTO.md), en un toro espacial cúbico de lado par $L\ge8$, llevar antes a infinito el período temporal. Usar la transferencia física normalizada $T$. Para $i=1,2,3$ sea $P_i$ la traza de la plaqueta espacial normal a $i$, y $U_i$ la de la temporal orientada hacia el futuro con enlace espacial en dirección $i$. Formar la suma espacial dividida por $L^{3/2}$, centrada, de

$$
            -P_1+P_2+P_3+U_1-U_2-U_3.
$$

Son los signos de una discretización de la parte diagonal sin traza en cuatro dimensiones. También vale la prueba con sólo los tres términos espaciales. En la reflexión del observable se reflejan todos sus enlaces. Sea $f$ la respuesta condicional sobre la sección inicial, $F=T^d(1-T^h)^2f$, $h,d\ge1$ enteros. Escribir
$$
       Q_L(n)=\langle F,T^n F\rangle,\qquad
       \nu_n(dx)=x^n\,d\langle F,\mathcal E_T(x)F\rangle/Q_L(n).
$$

**Proposición de manuscrito, dependiente del análisis de banda previo.** Para $B,s>0$ suficientemente pequeños, incluyendo $B=s$, todos esos volúmenes y $h,d$ y todo $n>0$,

$$
 Q_L(n)Q_L(3n)\le2Q_L(2n)^2,\qquad
 \operatorname{Var}_{\nu_{2n}}(-2n\log x)\le 16/3<13/2 . \tag{33}
$$

La estimación analítica más fuerte da 4 en lugar de $16/3$. El resultado es de malla fija. El observable estudia el canal de reposo. A paso no nulo no se identifica $-\log x$ con una masa invariante relativista. Los umbrales de entrada no son numéricos. Para cada $B>0$ fijo se admite además $0<s<s_0(B)$ con $d\ge d_0(B)$. El límite isotrópico $B=s\to\infty$ queda fuera.

## 2. Por qué interviene el grupo y por qué no se necesita una separación uniforme de los dos niveles

Los únicos resultados anteriores de banda necesarios aquí son [§§1–4 de WILSON_SOLAPAMIENTO](WILSON_SOLAPAMIENTO.md) y [el anexo](BANDA_UNIFORME.md), restringidos a momento cero. Se detallan las dependencias para poder buscar errores en ellos.

1. Con $r=I_2(B)/I_1(B)$ la transferencia centrada dividida por $r^4$ tiene una banda de tres ramas, una por orientación, y el resto está uniformemente por debajo en ese régimen. La ley de Gauss en los vértices obliga a cerrar el soporte. El primer ciclo del toro considerado tiene cuatro enlaces. Al proyectar sobre momento espacial cero la banda tiene dimensión tres, incluso cuando $L$ aumenta.
2. La matriz a momento cero conmuta con las permutaciones de coordenadas. Su espacio escalar tiene vector $(1,1,1)/\sqrt3$ y el complemento es el doblete diagonal sin traza. La diferencia de autovalores escalar menos doblete en unidades $r^4$ es
$$
       12(s^2 r^2/16+s^4/256)+o(s^2r^2+s^4)>0
$$
en el límite conjunto. Para $B$ fijo es $12s^2 b(B)+o(s^2)$ con $b(B)>0$ del cálculo de enlace. La descomposición no abeliana $\frac12\otimes\frac12=0\oplus1$ con pesos $1/4,3/4$ y el cierre de seis caras del cubo determinan el signo. Ese signo fija **cuál** de los dos niveles está más abajo en energía. Una separación cuantitativa uniforme al variar $s,B$ no se usa.
3. El Gram de las tres sumas espaciales centradas converge a $I$ uniformemente, y las amplitudes de sus proyecciones sobre la banda en la base ortonormalizada también. La contribución de los términos temporales condicionados tiende a cero. Para el Gram **sin** proyección la justificación es la misma factorización local que para el Gram proyectado. A campos espaciales cero la ley estacionaria es Haar y las trazas en plaquetas distintas son ortogonales. Las medias temporales centradas son entonces nulas. En el disco analítico de [BANDA_UNIFORME §§2,4,5](BANDA_UNIFORME.md), cada entrada de covarianza es analítica y acotada en forma uniforme. Si sólo están activas las caras de un monomio, dos fuentes que no estén conectadas por esas caras y sus enlaces marcados pertenecen a factores independientes. Esto vale para las medias temporales condicionadas porque la transición también factoriza y el núcleo marcado actúa en su componente. Por tanto el coeficiente de orden $j$ en una fila sólo tiene $O((1+j)^3)$ posibles destinos. La cota de Cauchy $C R^{-j}$ suma tras disminuir el disco. El Gram de las sumas normalizadas es la suma de fila por invariancia traslacional. Esto evita estimar el error de la suma por $L^{3/2}$ veces el de una plaqueta.

Así, para el estado escalar superior $e_S$ y $w_0=|\langle f,e_S\rangle|^2$ se tiene uniformemente
$$
         \|f\|^2=3+o(1),\qquad w_0=1/3+o(1).
$$
El cociente de los demás pesos sobre $w_0$ tiende a 8. En un rectángulo reducido es a lo sumo 10. La fracción $1/11$ es suficiente. No se asume que el operador sea puramente escalar.

El filtro de pesos $k(x)=x^{2d}(1-x^h)^4$ es creciente hasta $x_*$, el autovalor escalar, si $d\ge 2x_* /(1-x_*)$. En efecto $h x^h/(1-x^h)\le x/(1-x)$ por la suma geométrica. En el régimen conjunto $x_*\to0$, basta $x_*\le1/3$. A $B$ fijo y $s$ pequeño se elige una cota superior uniforme menor que 1 para $x_*$ porque $r^4<1$. El filtro preserva entonces la desigualdad entre peso residual y peso de borde. El argumento se aplica al espectro centrado que ve la fuente.

## 3. Pasar de pesos a tres correlaciones

Sea $w=w_0 k(x_*)>0$, $z=(x/x_*)^n\in[0,1]$ y $\lambda$ la medida espectral de $F$ restante en esta variable, de masa $\le10w$. Sean $A,B',C$ los tres momentos de órdenes 1, 2, 3 después de añadir $w\delta_1$. Son $Q_L(jn)/x_*^{jn}$ para $j=1,2,3$. Para $0\le z\le1$,
$$
       10(z-3z^2+z^3)\le1.
$$
Hasta $1/2$ basta $10z-25z^2\le1$, y desde $1/2$ basta $z-2z^2\le0$. En el átomo de borde el polinomio sin el factor 10 vale $-1$. Al integrar resulta $A-2B'+C\le B'$. Como $0\le C\le B'$,
$$
 AC-(B')^2=C(A-2B'+C)-(B'-C)^2\le (B')^2.
$$
El factor de borde se cancela. La comparación de dos copias de [REPOSO_V §3](REPOSO_V.md) prueba (33). No se requiere espectro discreto en este paso. La desigualdad de correlaciones se conserva en todo límite espacial de estos tres momentos y la misma prueba de varianza se aplica a la ley límite no nula.

## 4. Refutación de la extensión a fuentes arbitrarias

Fijar ahora $L,B,s$ en el régimen anterior, con $s>0$. Tomar dos fuentes espaciales con los mismos filtros, una con coeficientes $(1,1,1)$ y otra $(1,-1,0)$. Sus respuestas son ortogonales para toda potencia de $T$ por las permutaciones cúbicas. Sean $Q_S,Q_D$ sus correlaciones. Sus autovalores superiores visibles son distintos, $x_S>x_D>0$, por el cálculo anterior y la continuidad del Gram. Para cada $t$ elegir la fuente
$$
            F_D+\sqrt{Q_D(t)/Q_S(t)}\, F_S .
$$
Al inclinar a tiempo $t$ se obtiene una mezcla equilibrada. Las medias de $-\log x$ en las dos leyes tienden a $-\log x_D$ y $-\log x_S$ por concentración. La varianza de $-t\log x$ es al menos $t^2/4$ veces la diferencia de esas medias al cuadrado. Diverge. Por tanto ni siquiera en Wilson fuerte puede pedirse uniformidad tardía sobre **todas** las combinaciones con umbral temporal común. Es un contraejemplo dentro de la medida de Wilson para una afirmación más fuerte. Para la fuente fija de §1 la razón de pesos está controlada y el ejemplo no la refuta.

## 5. Lo que no sigue al retirar el corte

El peso relativo se obtuvo de la banda próxima a Haar. En el régimen físico la fuente diagonal tiene coeficientes de renormalización y una contribución de traza que no se eliminan por simetría cúbica. La identificación con $T_{11}$ exige controlar esos términos. El intervalo de acoplamiento fuerte no se prolonga por analiticidad local hasta la trayectoria de ajuste. En particular la proyección escalar podría perder peso, el resto podría acercarse o podrían aparecer otros estados. La comparación física puede buscarse a tres tiempos separados sin exigir un polo ni fracción de borde. [REPOSO_V §4](REPOSO_V.md) detalla también el control que falta para intercambiar el momento cero del toro con el de la teoría infinita.
