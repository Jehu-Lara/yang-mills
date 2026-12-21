# El margen suficiente de varianza puede subirse de 4 a 6,5

[Dictamen](CURVATURA.md) · [Notación de la ley inclinada](MASA_R.md) · [Criterio de derivadas](CINCO_MOMENTOS.md)

Este argumento usa el cambio con el tiempo de la masa media. Se formula en el continuo para (24), bajo las hipótesis espectrales del tensor en el expediente. Sea $M$ el ínfimo del soporte de las masas positivas que quedan en (24). No se presupone que sea distinto de cero.

**Proposición condicional.** Si $V(t)=\operatorname{Var}_{\pi_t}(tm)$ cumple $\limsup_{t\to\infty} V(t)\le 13/2$, entonces $M>0$ y la respuesta fija suavizada y diferenciada cumple

$$
       p_*=\limsup_{t\to\infty} t^2(\log J)''(t)\le 10 .
$$

Por tanto se puede usar cualquier $10<p<12$, por ejemplo 11, para la cota discreta tardía de esa señal límite. La hipótesis sigue abierta para el ajuste físico. Una condición suficiente en términos de las cinco cantidades (28) es $\limsup t^2\min(B_2,B_4)\le 13/2$. El margen de 4 de la estimación directa (27) queda como alternativa que no utiliza la separación en casos.

## 1. Una masa media grande tiene que persistir

Bajo $P_t$ poner $X=tm$, $Y=tE$, $u=\mathbb E X$, $w=\mathbb E Y$, $C=\operatorname{Cov}(X,Y)$. Por las dos monotonías de [MASA_R §3](MASA_R.md), usando copias independientes y condicionando en $X$,

$$
 0\le C=\operatorname{Cov}(X,a(X))\le V(t).
$$

La derivada de la media de la masa sin reescalar verifica
$$
            (\mathbb E_{P_t} m)'=-C(t)/t^2 .
$$
En efecto, la dependencia en $t$ viene exclusivamente del peso de Laplace. La derivación y la concentración de la media en $M$ se justifican por dominación exponencial, $0\le m\le E$ y la presencia de peso en toda vecindad del borde. Si $M=0$, integrando hasta infinito se obtiene
$$
     u(t)=t\int_t^\infty C(s)s^{-2}\,ds\le\sup_{s\ge t}V(s).
$$
Así $\limsup u\le 13/2$ en este caso. Esta estimación utiliza información de todos los tiempos posteriores.

## 2. Restricción simultánea de las dos medias

La integración por partes de [MASA_R §2](MASA_R.md) da exactamente
$$
 w+d+f=8+u,\qquad d=5\mathbb E\frac{X}{Y+X},\qquad f=2\mathbb E\frac{X}{Y}.
$$

Para $z>0$ vale $x^2/z\ge 2b x-b^2z$. Usar sucesivamente $z=X(Y+X),X Y$ y $b=1/20,1/13$. Si $X=0$ se usa por continuidad la desigualdad multiplicada, con ambos lados nulos. Como $\mathbb E[XY]=uw+C$, $\mathbb E X^2=u^2+V$, resulta

$$
   80d\ \ge\ 40u-uw-u^2-2V,\qquad
   169f\ \ge\ 52u-2uw-2V.
$$

Tomar una subsucesión que realice el límite superior de $w$ y extraer límites de $u,d,f,V$. Existen porque $u,V$ permanecen acotados, $d,f$ están acotados y $w\le8+u$. Los valores límite satisfacen las dos desigualdades con $2V$ reemplazado por 13 y $0\le u\le13/2$. Entonces

$$
                    20w<239.
$$

Para reproducir el paso, si $w\ge239/20$, sustituir $u^2\le13u/2$ y $uw\le(239/20)u+(13/2)(w-239/20)$ en las dos cotas inferiores. Al sumarlas y usar $w+d+f=8+u$ queda una desigualdad lineal imposible en ese rango. El certificado exacto está en «Ciclos.meanBarrier». La desigualdad de tangente está en «Ciclos.tangentFraction».

## 3. Descartar el borde cero y volver a la curvatura

Sea $Z(t)$ la normalización de (24). Se tiene $-t(\log Z)'=w$. Si $M=0$, por lo anterior $w(t)\le239/20$ para todo tiempo suficientemente grande, luego $Z(t)\ge c\,t^{-239/20}$. Pero $J(t)/Z(t)$ tiende a una constante estrictamente positiva por [MASA_R §4](MASA_R.md). Esto contradice $\int_{t_0}^\infty t^{11}J(t)\,dt<\infty$ de [CURL_T00, (S+)](CURL_T00.md). También se obtiene esta integrabilidad directamente para $Z$ integrando primero en $t$, pues cerca de cero la integral en $E$ queda acotada por $11!\,m^4\int_m^\infty E^{-5} dE=11!/4$ y la medida de masas es localmente finita. A energías altas basta el corte inferior positivo en $t$.

Queda $M>0$. Entonces $X\ge tM$. La ley de $Y-X$ condicional de [MASA_R](MASA_R.md) converge uniformemente en $X\ge tM$ a gamma de forma $7/2$, incluidos los dos primeros momentos. Tras dividir por $(2X)^{5/2}X^2$ en su densidad, domina una exponencial por una potencia y los factores restantes tienden a 1. Por la pendiente de $a$ y la varianza total, $\limsup\operatorname{Var}_{P_t}Y\le7/2+13/2=10$. La comparación al suavizar de (27) conserva esta cota. Integrar la segunda derivada del logaritmo contra el núcleo triangular de la diferencia segunda y usar $e^z-1\sim z$ en cero da el resultado para $R'_l$ de la señal límite.

**Alcance.** El paso de la media al borde usa la ley física del tensor, con su factor $m^4$ y la medida localmente finita. El resultado no establece uniformidad previa en malla, sección, fases ni fuente sin renormalizar. Tampoco demuestra que el tensor detecte el espectro de todo el espacio de estados sin las hipótesis adicionales del expediente. El umbral 6,5 es suficiente. No se afirma que sea óptimo.
