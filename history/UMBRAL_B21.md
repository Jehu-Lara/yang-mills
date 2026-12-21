# Qué exige (15) además de una brecha

[Dictamen](WILSON_B21.md) · [Criterio previo](ANGULO_A21.md) · [Representación de la señal](FASES_A21.md)

## 1. Una equivalencia en términos de energía

Fijar $S,T>0$, $t_j=T2^j$ y $H(t)=Q(S+t)/Q(S)$, transformada de una probabilidad espectral positiva. Escribir $M$ para su borde, $h_j=-\log(e^{M t_j}H(t_j))\ge0$, $r_j=2h_j-h_{j+1}$, y $b_j(q)=qj\log2+\log(j+1)$. El criterio de [A21, (15)](FASES_A21.md), tras los límites para listas finitas, es
$$
 {\cal P}_q(r):\quad \sum_{j=1}^n [r_j-b_j(q)]_+/(j+2)=O(\log(n+2)).
$$
Se tiene la equivalencia exacta $\mathcal P_q(r)\iff \mathcal P_q(h)$. En efecto $r_j\le h_j$ por monotonía de $h$. Por el telescopio de A21, $h_j=\sum_{i\ge0}2^{-i-1}r_{j+i}$, pues $h_j/t_j\to0$. La diferencia entre el promedio de $b_{j+i}$ y $b_j$ está acotada por $q\log2+1$. Para cualquier exceso no negativo $e_j$ con suma ponderada hasta $n$ acotada por $C\log(n+2)$,
$$
 \sum_{j=1}^n\frac{\sum_{i\ge0}2^{-i-1}e_{j+i}}{j+2}
 \le C\sum_{i\ge0}2^{-i-1}(1+i)\log(n+i+2)=O(\log(n+2)).
$$
Esto prueba el otro sentido. En particular la condición es estable al sumar errores acotados o desplazar una cantidad fija de índices.

Para una señal con $\int_1^\infty t^{q-1}Q(t)\,dt<\infty$, (15) fuerza $M>0$. En efecto si $M=0$ se tiene $t_j^q H(t_j)\ge T^q e^{-e_j}/(j+1)$ con $e_j=[h_j-b_j(q)]_+$. La suma de la derecha diverge por Jensen con pesos $1/(j+2)$ y la definición de $\mathcal P_q(h)$. La suma de la izquierda converge por monotonía e integración sobre $[t_j/2,t_j]$. La hipótesis integral está justificada bajo los supuestos de [FASES, (14)](FASES_A21.md).

## 2. El coste espacial exacto es tres medios cuando el borde ya es positivo

Tomar el peso de $T_{11}$ en dimensión cuatro de [ESFERA](ESFERA_A21.md). El filtro esférico multiplica cada órbita positiva por un factor estrictamente positivo. Supóngase ahora $M>0$. Para cualquier $\delta>0$ fija pequeña, sea $\mu$ la restricción de $\sigma$ a $[M,M+\delta]$ trasladada en $-M$ y normalizada a probabilidad. Para la mezcla se necesita la medida espectral positiva común, o integrar los pesos de las fases en la variable de masa con esa representación. Sea $L(t)=\int e^{-tx}\mu(dx)$. A tiempos grandes,
$$
 e^{Mt} H(t)\asymp t^{-3/2}L(t). \tag{B8}
$$
Las constantes se permiten dependientes de la prueba y de $M$. En $m\in[M,M+\delta]$, $|p|\le p_0$ pequeño, los pesos incluyendo el tiempo $S$ están acotados arriba y abajo por constantes positivas. Esto usa una prueba temporal no negativa y espacial de integral no nula. Por $E-m=|p|^2/(E+m)$ la integral en tres momentos queda entre dos múltiplos de $t^{-3/2}$ tras extraer $e^{-tm}$. En el complemento hay una separación positiva respecto de $M$, y la finitud a tiempo $S$ hace que la cola sea exponencialmente pequeña. Ésta es despreciable porque $-\log L(t)=o(t)$. Las diferencias temporales adicionales tampoco se anulan en reposo cuando $M>0$.

Definir una cantidad que sólo usa masas acumuladas, con $-\log0=+\infty$,
$$
 J(t)=\inf_{x>0}\{t x-\log\mu([0,x])\}.
$$
Se cumple $J(t/2)-\log2\le-\log L(t)\le J(t)$. En efecto $L(t)\ge e^{-tx}\mu([0,x])$ y por Tonelli
$$
 L(t)=t\int_0^\infty e^{-tx}\mu([0,x])\,dx
      \le 2e^{-J(t/2)} .
$$
Estas dos cotas sólo difieren en un desplazamiento de un índice para el criterio.

**Caracterización.** Bajo las hipótesis anteriores, incluida la integrabilidad del paso 1,
$$
 \boxed{\quad (15)\ \Longleftrightarrow\
 M>0\quad\text{y}\quad \mathcal P_{q-3/2}\big((J(t_j))_j\big).\quad} \tag{B9}
$$
El término $3/2$ procede de los tres impulsos gaussianos. La condición residual para $q=10$ lleva exponente $17/2$, y para $q=14$ lleva $25/2$. Si se conoce $\mu([0,x])\ge c x^d$ cerca de cero, basta $d\le q-3/2$ eligiendo $x=1/t$. No hace falta polo. Si $\mu([0,x])\asymp x^d$ con $d>q-3/2$, la condición falla, pues $J(t)=d\log t+O(1)$ y la suma crece linealmente. Para una masa aislada de peso positivo se puede tomar $d=0$. Esta equivalencia sirve para refutación y diagnóstico. Usar el lado derecho como premisa para probar la brecha sería circular.

## 3. Un tensor conservado que genera las mismas traslaciones y viola (15)

En cuatro dimensiones tomar el campo escalar real libre de masa $m_0>0$, con tensor canónico de Wick $T_{\mu\nu}$ y métrica $+---$. Con $\Box=\partial_0^2-\nabla^2$ definir para $k\ge1$
$$
 \widetilde T_{\mu\nu}=(1+\Box/(4m_0^2))^k T_{\mu\nu}.
$$
Es local, simétrico y conservado. Tiene las mismas cargas de traslación. En efecto
$$
 \Box T_{\mu\nu}=\partial^\lambda
       (\partial_\lambda T_{\mu\nu}-\partial_\mu T_{\lambda\nu})
$$
por conservación y el tensor entre paréntesis es antisimétrico en los dos primeros índices. La contribución a la carga de tiempo fijo es una divergencia espacial. Puede verificarse en elementos de matriz entre estados de número finito con funciones de onda de Schwartz, tomando el límite de cortes espaciales. Las derivadas superiores son también mejoras de este tipo. Para cargas de Lorentz, la primera derivada del multiplicador en transferencia cuatro-vectorial cero se anula. La afirmación usada aquí sólo necesita traslaciones.

Desde el vacío, la parte de creación del tensor canónico es cuadrática. El soporte empieza en masa invariante $2m_0$. En reposo, los dos momentos son $(E_p,\pm p)$ y la amplitud de $T_{11}$ tiene término constante no nulo al tender $p$ a cero. En la convención $T_{11}=:(\partial_1\phi)^2:+\tfrac12 :[(\partial_0\phi)^2-|\nabla\phi|^2-m_0^2\phi^2]:$ los dos términos sin derivadas espaciales se suman con el mismo signo en la parte de creación. Los factores de normalización son suaves y positivos en el umbral. El volumen de fase relativo es proporcional a $|p|^2d|p|$, y $m-2m_0\asymp |p|^2$. Por tanto la masa acumulada del tensor original en una ventana de anchura $x$ es comparable a $x^{3/2}$.

La mejora multiplica cada amplitud por $(1-m^2/(4m_0^2))^k$, que se anula exactamente a orden $k$ en el umbral. El peso acumulado es ahora comparable a $x^{3/2+2k}$. Por (B8),
$$
 Q(t)\asymp e^{-2m_0 t}t^{-(3+2k)},\qquad
 r_j=(3+2k)j\log2+O(1).
$$
Para $q=10$ tomar $k=4$, y para $q=14$ tomar $k=6$. En ambos casos la suma de (15) es de orden $n$ aunque la teoría y el canal tengan brecha estrictamente positiva. La prueba de esfera y la prueba temporal se mantienen iguales.

**Alcance de la refutación.** Localidad, positividad, conservación, generación de traslaciones e incluso una brecha no garantizan (15) en esa clase amplia. La mejora cambia el grado ultravioleta y no pertenece en general a las etiquetas de peso hasta cuatro de la construcción evaluada. Tampoco se le atribuyen todas las identidades de contacto de esa construcción. El campo escalar no es Yang–Mills. El ejemplo no refuta (15) para la inserción renormalizada de Wilson. Precisa por qué la normalización ultravioleta y el peso cerca del umbral deben entrar de manera sustantiva.
