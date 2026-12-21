# Una prueba local para retirar la malla sin extraer el modo espacial cero

[Dictamen](MALLA_A21.md) · [Criterio cuantitativo](PROMEDIO_A21.md) · [Fuente de plaquetas](CANALES_Z.md) · [Hipótesis espectrales](REPOSO_V.md)

## 1. Cancelación exacta en una red isotrópica

Supóngase vacío temporal de Wilson, transferencia positiva normalizada, paso $a$, toro espacial que contiene holgadamente la prueba o espacio infinito. Se elige una prueba real suave $f(s,x)=v(s)w(x)$, compacta, no negativa y de integral positiva. Su soporte temporal empieza después de $\rho+\eta$ con $\rho,\eta>0$ físicos. Emplear una inserción local $Y_a$ centrada, par bajo reflexión temporal, por ejemplo la diferencia diagonal de [CANALES_Z](CANALES_Z.md) antes de sumar sobre el espacio. Se admite la renormalización necesaria para su identificación física. Todas las reflexiones se hacen sobre la fuente completa.

Hacer una caminata auxiliar uniforme por los ocho vecinos en cuatro dimensiones, de paso $a$, desde $0$. Pararla al salir de la bola abierta de radio $\rho$ tras $N$ pasos. Es independiente de los campos y sólo sirve para construir **coeficientes deterministas**. Sea $P_a$ la media de vecinos, $H_a f=\mathbb E f(\cdot+X_N)$ y $G_a f=\mathbb E\sum_{n<N}f(\cdot+X_n)$. La prueba propuesta es
$$
 f_a=(H_a-I)f=G_a(P_a-I)f=\frac{a^2}{8}\,G_a\Delta_a f. \tag{4}
$$
Aquí $\Delta_a$ es el laplaciano euclídeo usual de diferencias centrales. Sumar incrementos condicionados hasta $N\wedge n$ prueba (4). Aplicado a $|X|^2$ da $\mathbb E(N\wedge n)\le(\rho+a)^2/a^2$, luego $N<\infty$ casi seguramente y
$$
 \rho^2\le a^2\mathbb E N=\mathbb E|X_N|^2\le(\rho+a)^2 .
$$
Así el factor $a^2 G_a$ tiene masa de orden físico fijo. Los coeficientes de salida menos el centro suman cero y su variación total es 2. El soporte se amplía como máximo en $\rho+a$. Las constantes y toda función discreta armónica en la bola se cancelan exactamente. Esto es una identidad de las inserciones trasladadas, válida configuración por configuración, incluso con interacciones no abelianas. No da un signo a cada covarianza individual de plaquetas.

Para un modo $e^{-Es+ip\cdot x}$ la identidad es
$$
 H_a(E,p)-1 =
 \frac{\cosh(aE)-1-\sum_{j=1}^3(1-\cos(ap_j))}{4}
 \,\mathbb E\sum_{n<N}e^{-E X_n^0+ip\cdot\mathbf X_n}. \tag{5}
$$
En particular elimina la superficie de dispersión de la ecuación de ondas libre discreta. La segunda cantidad puede oscilar. Es incorrecto inferir que el espectro interactuante satisface esa dispersión o que todos los modos ligeros desaparecen. La cota de su módulo es $\mathbb EN\, e^{E(\rho+a)}$. En $p=0$ la simetría temporal da como mínimo $\mathbb EN$. Son estimaciones a energía acotada, con la distancia positiva del soporte al plano de reflexión para amortiguar las energías altas.

Con $a$ suficientemente pequeño la fuente se mantiene en el semiespacio positivo. La autocorrelación reflejada $Q_a$ del campo probado contra $f_a$ tiene representación de Laplace en el tiempo adicional por la transferencia. Al formar su cuadrado aparecen interferencias entre todas las traslaciones. Positividad del total y (4) son las partes incondicionales a malla fija, bajo la hipótesis de transferencia. Para no mezclar la suma de sitios con una prueba distribuciónal, se puede definir $Y_a$ como distribución de masas puntuales incluyendo la normalización de las celdas.

## 2. Paso de la prueba al continuo

La ley de $X_N$ converge a la medida uniforme de la esfera de radio $\rho$ en cuatro dimensiones. Prueba directa sin principio de invariancia. Para un polinomio armónico $p$, $(P_a-I)p=O_p(a^4)$ en la bola por Taylor. La esperanza de pasos da $\mathbb E p(X_N)=p(0)+O_p(a^2)$. Todo límite está en la esfera. Las restricciones de los polinomios armónicos generan por sumas las de todos los polinomios, al descomponer los homogéneos en potencias de $|x|^2$ por armónicos. Por densidad y valor medio se identifica el límite. Para $f$ y cada derivada la convergencia de las convoluciones es uniforme por equicontinuidad en un compacto común. En particular $f_a\to f_*=(H_\rho-I)f$ en el espacio de pruebas suaves compactas.

**Hipótesis que hay que acreditar para Wilson.** Las funciones de dos puntos renormalizadas de la inserción elegida convergen como distribuciones en soportes separados al tensor físico indicado en §3, en la fase y orden de límites escogidos. Bajo esta hipótesis se permiten las pruebas móviles anteriores, pues la convergencia débil de distribuciones implica equicontinuidad sobre cada compacto fijo por acotación uniforme. También se admiten desplazamientos temporales que tienden a cada tiempo prefijado. De ahí $Q_a(t)\to Q_*(t)$. No hace falta identificar la suma sobre una sección completa del toro con una fibra puntual. La demostración de convergencia de un tensor construido de otra manera no identifica automáticamente la diferencia diagonal de Wilson.

## 3. El exponente crítico local

Suponer la representación de [REPOSO_V](REPOSO_V.md) para $T_{11}$ o la diferencia diagonal con $T_{00}$ con el signo de continuación apropiado. Se conservan ambas componentes de espín y una medida $\sigma$ localmente finita, de crecimiento polinómico, no nula en $m>0$. Con $E=\sqrt{m^2+|p|^2}$ el peso de dos puntos antes de $d^3p\,\sigma(dm)$ está acotado por $C E^3$. Para $T_{11}$ es proporcional a $(m^2+p_1^2)^2/E$, para $T_{00}$ a $|p|^4/E$, y Cauchy–Schwarz controla el término cruzado. A $p=0$, $m>0$, el primero es proporcional a $m^3$ y el segundo se anula. La misma continuidad por órbita vale para cada polarización con peso positivo en reposo.

Sobre el modo euclídeo el multiplicador límite de (5) es
$$
 B_\rho(m)=\sum_{n=1}^\infty\frac{(\rho m)^{2n}}{4^n n!(n+1)!}
           =\frac{2 I_1(\rho m)}{\rho m}-1 .
$$
Para verlo promediar la serie exponencial en la esfera. Los momentos impares se anulan y los pares son proporcionales a $(z\cdot z)^n$ por rotaciones y continuación polinómica, con $z=(-E,ip)$ y $z\cdot z=m^2$. La primera coordenada en la esfera unitaria de dimensión ambiente cuatro tiene densidad $2\sqrt{1-u^2}/\pi$, que da los coeficientes escritos. La fórmula de valor medio es clásica, véase [Kuznetsov](https://arxiv.org/abs/2105.09916).

Así $B_\rho(0)=0$, $B_\rho(m)>0$ para $m>0$ y $B_\rho(m)=\rho^2m^2/8+O(m^4)$. En el cuadrado de la fuente el peso añadido es $B_\rho(m)^2|\widehat w(p)|^2|\int v(s)e^{-Es}ds|^2$. La órbita de masa cero queda fuera y no se pierde el borde de masas estrictamente positivas, incluso si es cero. Para cada masa positiva hay peso en toda vecindad de $p=0$ porque $\widehat w(0)\ne0$ y la integral temporal es positiva. Por tanto $Q_*>0$ y su borde de energía es exactamente $\inf\operatorname{supp}(\sigma|_{m>0})$. No identifica por sí solo todo el espectro de la teoría.

**Momento inverso.** Para $0<E\le1$, integrar $t^9 e^{-tE}$ en $[1,\infty)$ cuesta a lo sumo $9! E^{-10}$. Al multiplicar por $C m^4 E^3$ queda la cota uniforme
$$
 m^4\int_0^\infty\frac{r^2\,dr}{(m^2+r^2)^{7/2}}
  =\int_0^\infty\frac{u^2\,du}{(1+u^2)^{7/2}}=\frac{2}{15}.
$$
La parte $E>1$ converge por $|B_\rho|\le 1+e^{\rho m}$, el soporte temporal y el crecimiento polinómico. Se obtiene $\int_1^\infty t^9Q_*(t)dt<\infty$. Conservar además dos diferencias temporales por mitad de paso físico $h$ añade $(1-e^{-hE})^4\le h^4 E^4$, dando $\int_1^\infty t^{13}Q_*(t)dt<\infty$.

Se puede aplicar [el teorema de prefijos](PROMEDIO_A21.md) con $q=10$ o con $q=14$ si se mantienen las diferencias. La señal y el coste cambian juntos. No se puede trasladar a esta prueba sin demostración el valor $17/13$ de la fuente anterior. Tampoco se elimina la necesidad de excluir sectores invisibles o de justificar el argumento de cargas si se quiere pasar del canal a todo el hamiltoniano.

## 4. Primera prueba de resistencia

Bajo las hipótesis anteriores, si se anula el margen de masa, el coste acumulado debe superar el lado derecho de (1) por cantidades arbitrariamente grandes. Un ensayo que sólo estudie las traslaciones armónicas fallará. Por ejemplo una superposición positiva de órbitas masivas con $\sigma(dm)=\mathbf1_{0<m<1}dm$ y peso diagonal $(m^2+p_1^2)^2/E$ cumple la regla de la esfera e integrabilidad, pero no tiene brecha. De hecho con $m=y/t$, $p=z/t$, el peso total da $Q_*(t)\sim C t^{-11}$, $C>0$. Domina una potencia de $\sqrt{y^2+|z|^2}$ por la exponencial decreciente, pues $B_\rho(m)=O(m^2)$ en ese intervalo. Luego $d(t)\to11\log(4/3)$. Es un control espectral, sin atribuirle dinámica de Yang–Mills. La cancelación geométrica no distingue por sí sola una distribución continua de masas ligeras.
