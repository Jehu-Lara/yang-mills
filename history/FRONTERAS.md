# Wilson 4D · Una estimación directa mediante dos fronteras temporales

[Resumen y versiones](REVISION.md) · [Medida y condicionales de un enlace](TOROS.md) · [Pruebas locales](verificar_fronteras.py)

## 1. Una cota independiente del tamaño espacial

Usar la medida de Wilson de TOROS §1, con traza real normalizada. Sea $p$ una cota común para la variación total de la condicional de un enlace al cambiar sólo un vecino. Se puede tomar $p=\tanh\beta$ para todo grupo y $p=\beta/2$ para SU(2) fundamental, por las pruebas de TOROS §3. Si $0<p<1/18$, definir

$$
 z_p=\frac{1-18p+48p^2}{2p+12p^2},\qquad \gamma_p=\operatorname{arcosh} z_p .
$$

**Resultado a corte fijo.** Para toda sección espacial periódica con los tres lados de al menos cuatro sitios, la transferencia de Wilson satisface, en el complemento del vacío,

$$
 \|T/\lambda_0\|_{\Omega^\perp}\le e^{-\gamma_p}.
 \tag{F}
$$

En particular, para $\beta\le0.05$ en general y $\beta\le0.10$ en SU(2) fundamental se permite $p=1/20$. Resulta $\gamma_p=\operatorname{arcosh}(22/13)>1.1176$ por paso temporal. Para $\beta=0$ la transferencia es de rango uno. Este argumento evita el coste de la traza sobre todos los estados. Como ejemplo, en el mismo intervalo, TOROS §4 con $s=1024$ sólo utilizaba la tasa $0.69/1024$. La mejora se refiere a esas dos cotas propias, sin comparación de optimalidad con la literatura.

La comparación de Dobrushin y la brecha en acoplamiento fuerte son métodos y resultados conocidos. Véanse el [trabajo sobre el umbral de variación total](https://aixiv.online/pdf/2611.02636v1#page=2), la [ruta por curvatura](https://arxiv.org/abs/2204.12737) y el [estudio de la transferencia](https://doi.org/10.1007/BF01614090). El cálculo que sigue explicita el peso direccional y se puede revisar sin aceptar los certificados de otros trabajos. No se reclama prioridad.

## 2. Prueba con pesos por orientación

Cortar un toro de período temporal $2H$ en las secciones $0,H$, fijando los enlaces espaciales de ambas. Tomar $H\ge4$ entero. Las variables interiores son los enlaces espaciales de tiempos $1,\ldots,H-1$ y los temporales con punto medio en $1/2,\ldots,H-1/2$. Cada plaqueta vive en una mitad o en las superficies comunes. Por ello las mitades condicionadas son independientes, y la reflexión en tiempo intercambia sus leyes con las mismas fronteras.

Comparar dos elecciones arbitrarias de las fronteras. Como en TOROS §3, acoplar actualizaciones unitarias en equilibrio y tomar una subsucesión de promedios temporales de las probabilidades de desacuerdo. Para cada enlace interior $e$ se obtiene $d_e\le p\sum_{f\sim e}d_f$, con $d_f=1$ admisible en la frontera y $f\sim e$ si comparten plaqueta y son distintos. Las marginales siguen en equilibrio en cada actualización. En particular para una función acotada de un conjunto $J$ de enlaces interiores la diferencia de expectativas es a lo sumo $2\|W\|_\infty\sum_{e\in J}d_e$. Es suficiente ese límite de probabilidades, sin suponer que exista un acoplamiento estacionario óptimo.

Sea $y$ el tiempo del punto medio del enlace. Para pesos $v_{\rm temp} e^{-\gamma y},v_{\rm esp} e^{-\gamma y}$, sumar sobre vecinos produce, tras extraer la exponencial, la matriz

$$
 B_\gamma=
 \begin{pmatrix}
 6&12\cosh(\gamma/2)\\
 4\cosh(\gamma/2)&12+2\cosh\gamma
 \end{pmatrix}.
$$

* Un enlace temporal ve seis paralelos en su mismo tiempo medio y doce espaciales, seis a cada desfase $\pm1/2$.
* Un enlace espacial ve cuatro temporales, dos a cada desfase $\pm1/2$. Las cuatro caras enteramente espaciales aportan doce vecinos al mismo tiempo. Las dos mixtas aportan además los dos paralelos a desfase $\pm1$.

La matriz es la misma para $+\gamma$. Su determinante relevante es

$$
 \det(I-pB_\gamma)=1-18p+48p^2-(2p+12p^2)\cosh\gamma .
$$

En $\gamma=0$ vale $(1-18p)(1-4p)>0$, así $z_p>1$. A $\gamma=\gamma_p$ elegir $v_{\rm esp}=1$ y $v_{\rm temp}=12p\cosh(\gamma_p/2)/(1-6p)>0$. Entonces $p B_{\gamma_p}v=v$. Para un enlace de tipo $i$,

$$
 b_e=v_i\big(e^{-\gamma_p y}+e^{-\gamma_p(H-y)}\big)
$$

satisface igualdad en el interior y es al menos uno en ambas fronteras. Si el máximo de $d-b$ fuera positivo se alcanzaría en el interior y sería a lo sumo $18p$ veces ese máximo. Es imposible. Este paso permite el exponente en el borde exacto de la ecuación de pesos.

Sea $\mathcal B$ la información de las dos fronteras. Por comparación entre cualesquiera dos valores de $\mathcal B$ e integración contra la marginal de uno de ellos,

$$
 \left|\mathbb E[W\mid\mathcal B]-\mathbb E W\right|
 \le 2\|W\|_\infty\sum_{e\in J} b_e . \tag{B}
$$

Poner $W$ en una sola sección espacial de tiempo $r$ con $0<r<H$. Sea $\Theta$ la reflexión con conjugación. Independencia y simetría dan la identidad exacta

$$
 \mathbb E[(\Theta W) W]-|\mathbb E W|^2
 =\mathbb E|\mathbb E[W\mid\mathcal B]-\mathbb E W|^2
 \le 4\|W\|_\infty^2 |J|^2 (e^{-\gamma_p r}+e^{-\gamma_p(H-r)})^2 .
$$

A sección espacial fija el núcleo de $T$ es estrictamente positivo y continuo por integración de pesos estrictamente positivos. Es compacto y autoadjunto. El autovector superior se puede tomar positivo por el cociente de Rayleigh aplicado al módulo. La ecuación integral lo hace estrictamente positivo. Una segunda función propia real ortogonal cambiaría de signo y su módulo aumentaría estrictamente el cociente, lo que prueba simplicidad. La positividad como operador viene de TOROS §1.

Enviar $H\to\infty$ con $r$ fijo. En la traza normalizada la potencia larga converge al proyector sobre $\Omega$ en norma de traza, por compacidad, simplicidad y sumabilidad de la segunda potencia. Queda, con $Q=1-|\Omega\rangle\langle\Omega|$,

$$
 \langle QW\Omega,(T/\lambda_0)^{2r} QW\Omega\rangle
 \le 4\|W\|_\infty^2 |J|^2 e^{-2\gamma_p r}.
$$

Los productos $W\Omega$ para funciones acotadas de una sección generan un conjunto denso, pues $\Omega>0$ y se puede truncar el cociente de cualquier función por $\Omega$. En el espacio físico se toma $W$ invariante. Dado que toda sección aquí es finita se permite usar todos sus enlaces. El prefactor puede depender de la sección. Al hacer $r\to\infty$, la positividad de la medida espectral excluye todo peso por encima de $e^{-\gamma_p}$ en el complemento. Esto demuestra (F) con tasa independiente de la sección. Una vez obtenida la norma, el prefactor de la cota espectral es la norma cuadrada de cada vector.

## 3. Qué sobrevive a cualquier acoplamiento

Se puede usar la misma geometría sin acotar por el peor cambio de frontera. Poner una palabra renormalizada $W$ en una banda de anchura física $w$ centrada a un cuarto del período $L$ y formar $F=W_{-h/2}-W_{+h/2}$ mediante dos traslaciones del centro. Aquí $h>0$ es fijo y $L>2(w+h)$. Elegir primero la geometría simétrica en la malla, con dos mitades iguales. El desplazamiento se redondea manteniendo la simetría entre los dos centros. Es suficiente una extracción admisible con número par de pasos temporales. Para mallas impares se da abajo una variante de traza.

En las fórmulas siguientes $P_s$ es la transferencia normalizada de [DISPERSION](DISPERSION.md) y $Z$ lleva la misma normalización. Sea $A$ la inserción de la palabra en su banda, y $R=L/2-w$. Por traslación $\mathbb E F=0$. Sin hipótesis de acoplamiento, para $C(x)=\operatorname{Tr}(P_{2R-x}A^*P_x A)/Z(L)$,

$$
 \begin{aligned}
 X_{a,L}(W)&=\mathbb E|\mathbb E[F\mid\mathcal B]|^2\\
 &= C(R-h)+C(R+h)-2C(R)\\
 &=\sum_{ij}\frac{|A_{ji}|^2}{Z(L)}e^{-R(E_i+E_j)}
       2(\cosh(h(E_j-E_i))-1).
 \end{aligned}\tag{X}
$$

La primera igualdad con la diferencia de correlaciones resulta de expandir $\mathbb E[(\Theta F)F]$. En particular todas las transiciones de energía exactamente igual desaparecen, incluso las que provienen de fases diferentes. Se utiliza la varianza de la media condicional con las fronteras distribuidas según la medida real. No se toma el supremo sobre fronteras.

**Criterio alternativo.** Para cada palabra fija de una familia total, con el mismo $m>0$, basta

$$
 \limsup_{L\to\infty} L^{-1}\log(\limsup_{a\to0} X_{a,L}(W))\le -m/2 .\tag{A}
$$

Basta incluso que cada palabra tenga su propia subsucesión de volúmenes que deje la misma jerarquía límite. Para verificarlo, fijar un hueco $t>0$ y escribir $C(t+v)$ con los pesos $w_{ij}$ de DISPERSION §2. En $\epsilon\le\omega_{ij}=E_j-E_i<m'<m$ el sumando de (X) es al menos

$$
 w_{ij}\,e^{-Lm'/2}\,2(\cosh(h\epsilon)-1).
$$

Por (A) el peso de esa banda desaparece en el orden de límites indicado. Las diferencias negativas no dañan la desigualdad matricial de la nota, y en $(0,\epsilon)$ se usa $h\epsilon C(t)$ como allí. El valor de $C(t)$ se controla por convergencia a separaciones fijas. Esto prueba la brecha $m$ bajo las hipótesis de reconstrucción de DISPERSION §4. Para mallas impares se toma la segunda diferencia de $C$ con centro en el paso inmediatamente inferior a $R$. La suma positiva se modifica por un factor $e^{(R-\lfloor R/a\rfloor a)\omega_{ij}}$ y la cota en la banda positiva persiste. En ese caso se utiliza la fórmula de traza sin identificarla con una frontera simétrica.

**Otra forma de intentar (A).** La raíz de $X$ es el supremo de $|\mathbb E[\overline g F]|$ sobre funciones de las dos fronteras con $\mathbb E|g|^2\le1$, por proyección ortogonal. Se puede centrar $g$. La formulación evita controlar la entropía de cada estado del volumen. También evita necesitar momentos de orden arbitrario de $W$. La estimación de esta proyección en el ajuste físico sigue abierta.

## 4. Por qué no funciona la extrapolación más sencilla

En SU(2) los seis vectores de la condicional de un enlace se pueden escoger libremente fijando los tres enlaces restantes de cada cara. Los seis tríos son disjuntos a estos tamaños. Elegir cinco vectores unitarios de suma cero, por ejemplo los vértices de un pentágono regular en un plano. Un solo vecino de la cara restante puede cambiar su vector de $v$ a $-v$. Se obtienen las densidades proporcionales a $\exp(\pm\beta v\cdot x)$ sobre $S^3$. Su variación total tiende a uno, como se ve probando el hemisferio $v\cdot x>0$ y usando concentración en los polos opuestos. La misma construcción vale para cualquiera de los dieciocho vecinos. Por continuidad también aproxima el supremo esencial a cada corte finito.

Así la obstrucción de la comparación por un enlace está presente **en la propia medida de Wilson**. No es sólo el deterioro de una mayorante elegida. Esas fronteras extremas no dan una cota inferior útil para la media cuadrática (X). El paso pendiente consiste en aprovechar la distribución de las fronteras o la cancelación de las inserciones. Los [criterios locales sobre un cubo](https://hexagonmath.org/pdf/2610.00341v7) son un antecedente relevante de la comparación promediada. La geometría, el observable y el exponente requeridos aquí se han especificado de forma independiente.
