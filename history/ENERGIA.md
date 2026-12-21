# De un canal local a todo el sector del vacío

[Balance](BALANCE.md) · [Derivación de la identidad de carga](CARGA.md) · [Pruebas de control](ensayo_discos.py)

**Proposición para revisión independiente.** En las hipótesis siguientes bastaría demostrar la contracción en una sola autocorrelación de densidad de energía. No se supone que este único campo sea cíclico. El paso esencial usa localidad, el cono espectral y el hecho de que la integral de la densidad de energía actúe como generador de traslaciones. Esta última propiedad es indispensable. No se atribuye este argumento al grupo de evaluación.

## 1. Hipótesis y conclusión

En una fase de Wightman en $1+3$ dimensiones, con vacío único, espectro de traslaciones en el cono futuro, campos locales temperados y vacío cíclico para sus productos, sea $J(x)$ una densidad hermítica local centrada. Usar $U(x)=e^{i(Hx^0-\mathbf P\cdot\mathbf x)}$. Exigir que para toda palabra local $B$ suavizada con soporte compacto, toda palabra $C$ y los vectores $\psi$ construidos más abajo, valga en distribuciones de $t$

$$
 \int_{\mathbb R^3}\langle\Omega,[J(t,\mathbf x),B]\psi\rangle\,d^3x
 =c\,\langle\Omega,[H,B]\psi\rangle,\qquad c\ne0. \tag{W}
$$

La integral se define por localidad en cada intervalo temporal compacto, con una función espacial igual a uno donde puede vivir el conmutador. No se supone convergencia fuerte de cargas no acotadas.

Sea $M>0$ tal que la medida de dos puntos de $J$ en el vacío no tenga soporte en energías menores que $M$. Se ha restado la media. Entonces

$$
 \boxed{\operatorname{spec}H\cap(0,M/2)=\varnothing.}\tag{T}
$$

Si $m_J$ es el borde visible positivo de la densidad y $m_H$ el de todo el sector, esto implica $m_J/2\le m_H\le m_J$ para bordes finitos. La cota superior es inclusión de soportes. Este enunciado no sería correcto para un observable local arbitrario.

## 2. La región donde se anula un conmutador

Para $\chi\in C_c^\infty$ en momento-energía, usar $\psi=\chi(H,\mathbf P) C\Omega$. Las fórmulas con campos no acotados se entienden débilmente, integrando la traslación conjunta de la palabra $C$ contra la transformada inversa de $\chi$. Se obtienen distribuciones temperadas por el teorema del núcleo y las propiedades de Wightman. No se presupone que una proyección espectral arbitraria preserve el dominio de cada campo.

Elegir un vector espacial unitario $\mathbf e$ y un $a$ con $0<a<M/2$ de modo que en el soporte espectral de la prueba

$$
 p^0+|\mathbf p\cdot\mathbf e|\le a.
$$

Poner $D(x)=\langle\Omega,[J(x),B]\psi\rangle$ y usar la transformada con factor $e^{iq\cdot x}$. El primer ordenamiento tiene $q^0\ge M$ porque el lado del vacío ve sólo los estados de $J$. En el orden inverso $q=p-k$ con $p$ en la prueba y $k$ en el cono futuro. Por tanto $q^0+|\mathbf q\cdot\mathbf e|\le a$. Son afirmaciones de soporte, obtenibles insertando las traslaciones antes de tomar valores frontera. En particular $\widehat D$ se anula en el abierto

$$
 \mathcal R=\{q:q^0<M,\quad q^0+|\mathbf q\cdot\mathbf e|>a\}. \tag{G}
$$

Por localidad $D$ está soportada en $|\mathbf x|\le |x^0|+R_B$ para algún $R_B$ finito. Separar $D=D_+-D_-$ con un corte suave en tiempo que valga uno en el futuro y cero en el pasado fuera de una franja. Las dos partes tienen soporte en traslaciones de los conos futuro y pasado. Sus transformadas de Fourier–Laplace son holomorfas en los tubos de partes imaginarias estrictamente futuras y pasadas, respectivamente, con valores frontera temperados. Es suficiente el soporte engrosado. Por el teorema de la arista de la cuña, las funciones se pegan holomórficamente en un entorno complejo de $\mathcal R$. Para este uso de tubos y prolongación, véase [Bros y Epstein, §§2–3](https://arxiv.org/pdf/hep-th/0204118). La región asimétrica (G) se trata a continuación de manera explícita.

## 3. Discos analíticos que alcanzan transferencia cero

Usar coordenadas $U=q^0+\mathbf q\cdot\mathbf e$, $V=q^0-\mathbf q\cdot\mathbf e$, manteniendo nulas de momento las otras dos componentes. Los tubos incluyen los pares con partes imaginarias del mismo signo estricto. La región real (G) es $\max(U,V)>a$, $(U+V)/2<M$.

Para un entero $N\ge2$ y $0<\lambda<1$ construir dos polinomios holomorfos $P_\pm$ de término constante cero por sus datos en la circunferencia

$$
 \Im P_\pm(e^{i\theta})=\sin(2\theta)(1\pm\lambda\sin\theta)^N .
$$

La media de cada polinomio trigonométrico de la derecha es cero por integración de una derivada de una función de $\sin\theta$. Si $b_k$ son sus coeficientes de Fourier, tomar $P(z)=2i\sum_{k>0}b_k z^k$. Salvo en $1,i,-1,-i$ las partes imaginarias de ambos polinomios tienen el mismo signo estricto.

Calcular las partes reales en esos cuatro puntos. Escribir $s=\sin\theta$ y $\mathbb E_\theta$ para media uniforme. Con $w(s)=(1+\lambda s)^N$ poner

$$
 A=2\mathbb E_\theta[(1-s^2)w],\quad
 B=2\mathbb E_\theta[s(1-s)w],\quad
 C=-2\mathbb E_\theta[s(1+s)w].
$$

En $1,-1$ el par vale $(A,A)$ y en $i,-i$ vale $(C,B)$ o $(B,C)$. Se obtiene integrando $\Im P(e^{i\theta})\cot((\theta-\theta_0)/2)$ en los puntos indicados, o por los coeficientes. Por ejemplo en $-i$ el núcleo es $\cos\theta/(1+\sin\theta)$. En particular $(B+C)/2\le0$. Para $\lambda=1$ la variable $(1+s)/2$ tiene ley beta de parámetros $1/2,1/2$ y la cuenta da

$$
 B/A=(N-1)/(2N+1)\longrightarrow1/2 .
$$

Como $a/M<1/2$, elegir $N$ grande y luego $\lambda<1$ próximo a uno para que $B/A>a/M$. La desigualdad estricta $\lambda<1$ preserva el signo. Escalar ambos polinomios por un $r$ con $a/B<r<M/A$. Su borde queda en la unión de los dos tubos y el abierto de pegado. Su centro es cero.

**Justificación del paso al centro.** Se necesita una familia de bordes, no se puede aplicar Cauchy a un interior aún desconocido. Elegir $a<s_0<M$. Deformar ambos polinomios a la vez por

$$
 (U_\tau(z),V_\tau(z))=(1-\tau)(s_0,s_0)+\tau r(P_+(z),P_-(z)),\qquad 0\le\tau\le1 .
$$

Para $\tau>0$ las partes imaginarias siguen en el mismo tubo en cada arco abierto. En los cuatro puntos reales se interpola con el mismo componente mayor que $a$ y el promedio permanece menor que $M$. Para $\tau=0$ todo está en el abierto de pegado. La unión de los bordes es compacta dentro de la región holomorfa.

Sea $F$ la función pegada, $Q_\tau$ la misma aplicación en coordenadas originales. Definir, para traslaciones complejas $h$ en una bola común pequeña de **cuatro** variables,

$$
 G_\tau(h)=\frac1{2\pi}\int_0^{2\pi} F(Q_\tau(e^{i\theta})+h)\,d\theta .
$$

Es holomorfa en $h$ y en $\tau$ en un entorno del segmento. Para $\tau$ pequeño es $F(Q_\tau(0)+h)$ por Cauchy, ahora sí con todo el interior en la región inicial. Si $\Im h$ es estrictamente futura, el lado derecho está definido a lo largo de todo el segmento real de $\tau$ porque los centros son reales. La identidad continúa hasta $\tau=1$ por unicidad analítica en una variable. Lo mismo ocurre para $\Im h$ pasada. Por tanto $G_1$ pega ambas funciones en una bola de cero, también para las componentes transversales. Se concluye que $\widehat D$ se anula en un entorno de cero.

## 4. La carga elimina los estados de energía baja

La distribución $d(t)=\int D(t,\mathbf x)d^3x$ es temperada. Para probarlo se puede insertar un corte espacial suave de radio $2(R_B+1+\sqrt{1+t^2})$ que sea uno sobre el soporte permitido. Multiplicado por una prueba de Schwartz de $t$ da una prueba de Schwartz de las cuatro variables. Escoger $g(t)$ con transformada suave compacta muy cerca de cero e integral uno. Multiplicar además por $\rho(\mathbf x/L)$, con $\rho$ de Schwartz, $\rho(0)=1$ y transformada de soporte compacto. Para $L$ grande la prueba conjunta tiene soporte de Fourier dentro de la bola recién obtenida y el emparejamiento con $D$ es cero. Al enviar $L$ a infinito converge a $d(g)$ por el corte adaptado y la convergencia de Schwartz sobre su soporte. Por (W),

$$
 0=d(g)=-c\langle B^*\Omega,H\psi\rangle .
$$

Los vectores $B^*\Omega$ de palabras compactamente suavizadas son totales por ciclicidad y aproximación de Schwartz. Así $H\chi(H,\mathbf P)C\Omega=0$. Esta función espectral es acotada y los vectores $C\Omega$ también son totales.

Para cada punto $p$ con $0<p^0<M/2$ en el cono futuro elegir $\mathbf e$ perpendicular a $\mathbf p$ y $a$ estrictamente entre $p^0$ y $M/2$. La condición de §2 vale en un entorno suficientemente pequeño de $p$. Se puede tomar $\chi$ no nula allí. El argumento excluye ese punto del espectro conjunto. Una unión numerable da (T). El factor dos no exige una hipótesis de partícula aislada ni una base de estados de dispersión.

## 5. Cómo obtener la hipótesis de un solo experimento de frontera

Fijar $M>0$. Tomar $J=T_{00}-\langle T_{00}\rangle$ con la normalización euclídea que corresponde al campo hermítico. Elegir una prueba temporal positiva no nula en un intervalo estrictamente positivo y una espacial suave de integral uno, no negativa y soportada en una bola de radio menor que $\pi/(3M)$. Su transformada espacial tiene parte real al menos $1/2$ para $|\mathbf p|\le M$, y la transformada de Laplace temporal es estrictamente positiva. El vector OS así obtenido tiene por medida la de dos puntos del campo ponderada por el módulo cuadrado de esas transformadas. Por el cono espectral, la ponderación no borra ninguna energía de $(0,M)$. No se integra sobre el espacio entero, operación que podría anular el propio canal por conservación.

Basta demostrar para esa prueba el cociente (R) de [COCIENTE](COCIENTE.md) con $q=e^{-Mb}$ a separaciones tardías admisibles, o el caso nulo de la segunda diferencia. En una fase con vacío único la resta de la media elimina el átomo cero. Si se empieza en una mezcla, la positividad, la continuidad y el soporte pleno deben verificarse como en [NOTA](NOTA.md) antes de aplicar el argumento en una fase. La conclusión implica el cociente límite para **toda** palabra con $q'=e^{-Mb/2}$. Para la versión finita existencial hay que relajar ligeramente la tasa, según COCIENTE §2.

## 6. Contraejemplos y controles

* Un tensor libre masivo normal ordenado crea pares desde el vacío, mientras el campo elemental crea un estado de masa $m$. El borde del tensor es $2m$ y el del sector $m$. La componente $00$ puede anularse en momento espacial exactamente cero, pero es no nula a momentos totales arbitrariamente pequeños no nulos. El factor dos es compatible con este caso y no se debe prometer igualdad.
* Acoplar por producto tensorial un sistema masivo y otro sin brecha, usando sólo la densidad del primero, viola (W) en observables del segundo. La conclusión sería falsa con la sola localidad del campo escogido.
* Si se borra la propiedad del cono, la cota $q^0+|\mathbf q\cdot\mathbf e|\le a$ no se sigue de la energía positiva sola. Si se escoge una dirección fija paralela a un momento externo arbitrario se puede perder el factor dos.
* No se ha probado que el canal $T_{00}$ de Wilson tenga la contracción requerida. La proposición cambia el conjunto de observables que habría que dominar si se verifica (W). No sustituye la estimación infrarroja.
