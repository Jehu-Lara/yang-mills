# Retirar el paso temporal manteniendo la red espacial

[Dictamen](TRANSPORTE_Z.md) · [Fuente y cociente](CANALES_Z.md) · [Pruebas de constantes](Presupuesto.lean)

**Proposición de manuscrito para revisión.** Fijar la unidad espacial. En cada toro espacial cúbico de lado par $L\ge8$ tomar primero el vacío temporal de Wilson SU(2) y después el límite anisótropo
$$
             a_t=\tau\downarrow0,\qquad B=1/\tau,\qquad s=\kappa\tau,\qquad
                     0\le\kappa\le 2^{-45}.
$$
Usar la diferencia diagonal centrada en el hipercubo de [CANALES_Z](CANALES_Z.md), proyectada a momento espacial cero y normalizada por $L^{-3/2}$. Aplicar el filtro temporal $e^{-dH}(1-e^{-hH})^2$ con $d\ge1$, $h>0$ fijos en unidades físicas de la red espacial. Para la correlación límite $Q$ y todo $t>0$ se obtiene
$$
  D(t)=Q(t/2)Q(3t/2)/Q(t)^2\le 17/13 < 21/16. \tag{Z1}
$$
Por tanto $\log D_{\rm fin}-\log D_{\rm inicio}\le\log(17/13)$ para cualquier punto de partida con $D_{\rm inicio}\ge1$, tomando los extremos en separaciones compatibles. La cota es uniforme en $L$ **después** de retirar $\tau$. No afirma convergencia uniforme de las transferencias en $L$ antes de ese límite. La unidad espacial no tiende a cero. El pequeño intervalo explícito es conservador y no está certificado en su totalidad por Lean.

## 1. Identificar el operador límite

Con Haar producto, sea $L_0=-\frac12\sum_e\Delta_e$ en el subespacio de calibre invariante, normalizando SU(2) como la esfera unitaria $S^3$. Sea $V=\frac12\sum_p\chi_p$ la suma de trazas espaciales divididas por dos. El operador sin resta del fondo es $H_{\rm bruto}=L_0-\kappa V$, y $H$ se obtiene restando su nivel fundamental. A volumen fijo la transferencia antes de normalizar su autovalor máximo es
$$
   T_\tau=e^{\tau\kappa V/2} K_{1/\tau} e^{\tau\kappa V/2}.
$$
El factor de enlace de espín $j$ en $K$ es $I_{2j+1}(B)/I_1(B)=1-2j(j+1)\tau+O_j(\tau^2)$, por la expansión a argumento grande o Laplace en el ángulo de clase. También se obtiene expandiendo $\sin((2j+1)\theta)/((2j+1)\sin\theta)$ en cero y usando $\mathbb E\theta^2\sim3/B$ bajo el peso $\sin^2\theta\,e^{B\cos\theta}$. La cola angular es exponencial fuera de toda vecindad de cero. En cada bloque finito el generador libre es pues $L_0$, de energía $E_\pi=\sum_e 2j_e(j_e+1)$.

Para fijar el paso de vacíos, $(1-K_{1/\tau})/\tau$ converge en resolvente normada a $L_0$ a volumen fijo. Truncar los espines de cada enlace a $J$. Fuera de esa truncación algún factor está acotado por el del primer espín excluido, ya que los cocientes consecutivos de Bessel están entre 0 y 1. El límite inferior de la energía fuera es por tanto al menos la de ese espín, que crece con $J$. Esto controla las colas de resolvente. En $(1-T_\tau)/\tau$ la perturbación es uniformemente acotada a $L$ fijo y converge fuertemente a $-\kappa V$, por expansión de los multiplicadores y $K\to I$ fuertemente. Al componer con la resolvente libre límite compacta hay convergencia en norma. La identidad de resolvente en un punto real suficientemente negativo da el resultado perturbado. La proyección fundamental converge por aislamiento y simplicidad. Tras normalizar la transferencia, sus potencias a $n\tau\to t>0$ convergen al semigrupo. Por ejemplo para el generador normalizado no negativo se usa la convergencia uniforme de $(1-\tau x)^n$ a $e^{-tx}$ en $[0,1/\tau]$, separando una cola exponencial. La normalización exacta del generador es restar el mínimo y dividir por el autovalor máximo de $T_\tau$ que tiende a 1.

Una plaqueta temporal insertada en una transición multiplica el núcleo de enlace por $\chi$. Sustituirla por 2 cuesta en norma a lo sumo $2(1-I_2(B)/I_1(B))$ antes de los factores de $V$, por la norma de convolución de la diferencia. Por tanto su parte centrada desaparece a $L$ fijo. Las dos secciones espaciales de la media del hipercubo coinciden en el límite. La fuente sin filtrar queda dada por la suma centrada de $\chi_{P_2}+\chi_{P_3}$ dividida por $L^{3/2}$. Se omite un factor común inofensivo. Las diferencias actúan después y anulan el vacío.

## 2. Control local de la interacción sin costo de volumen

Se detalla una perturbación directamente en tiempo continuo. Con las normas de Fourier por soporte del [anexo previo](BANDA_UNIFORME.md), escribir $a_\pi(v)=d_\pi\|\widehat v(\pi)\|_1$, $\ell(v)=\max_i\sum_{\pi:\,i\in\mathrm{supp}\,\pi}a_\pi(v)$ y $\|v\|_*=\sum_{\pi\ne1}a_\pi(v)$. Trabajar módulo constantes. El producto de dos bloques tiene suma de normas a lo sumo el producto de sus normas por descomposición tensorial unitaria. Cada una de las tres derivadas ortonormales izquierdas $X_{e,b}$ en un enlace tiene norma en el bloque acotada por $\sqrt{2E_{\pi,e}}$, pues la suma de cuadrados negativos es el Casimir. Poner
$$
 \Gamma(v,w)=\tfrac12\sum_{e,b}(X_{e,b}v)(X_{e,b}w).
$$
Se usa el producto bilineal incluso para fuentes complejas. El costo por par de bloques y enlace es a lo sumo $3\sqrt{E_{\pi,e}E_{\rho,e}}\,a_\pi(v)a_\rho(w)$. Como la energía de enlace no nula es al menos $3/2$, se puede sustituir $3\sqrt{E_{\pi,e}E_{\rho,e}}$ por $2 E_{\pi,e} E_{\rho,e}$. Marcar un enlace $i$ en el primer factor y sumar el segundo sobre bloques que tocan $e$. El costo es a lo sumo $2|L_0v|_i\ell(L_0w)$, porque $\sum_e E_{\pi,e}=E_\pi$. Permutar los factores cuando $i$ pertenece al segundo. Sin marcar $i$ basta sumar el primer factor en norma total. En particular son válidas las cotas holgadas
$$
 \ell(\Gamma(v,w))\le8\ell(L_0v)\ell(L_0w),\qquad
 \|\Gamma(v,w)\|_{\rm Fourier}\le4\|L_0v\|_*\ell(L_0w).
$$
Las derivadas no crean enlaces fuera del soporte y el argumento incluye cualquier término constante en la segunda cota.

Permitir un $\kappa_p$ por cara, $k=\max|\kappa_p|\le1/4096$. Escribir $V_\kappa=\frac12\sum\kappa_p\chi_p$, con $\ell(V_\kappa)\le4k$. Resolver
$$
                L_0u=V_\kappa+\Gamma(u,u)\pmod{\mathrm{constantes}} .
$$
El mapa sobre $L_0u$ envía la bola $\ell(L_0u)\le8k$ en sí misma y tiene constante de Lipschitz a lo sumo $16\cdot8k<1$. En volumen finito el espacio de series absolutas en el cociente es completo en la norma local. La iteración da una solución analítica, invariante de calibre, con representante de media Haar cero. El dominio en norma de $L_0$ permite dos derivadas de la serie en cada dirección. Para parámetros reales $e^u$ es una autofunción estrictamente positiva de $H_{\rm bruto}$ por la regla de cadena. Es el vacío simple por positividad mejorante del calor en el producto conexo con potencial acotado.

## 3. Aislamiento y pesos de las tres orientaciones

Conjugar por el vacío da $A=L_0-2\Gamma(u,\cdot)$ sobre funciones, con $A1=0$. En el cociente invariante la perturbación compuesta con $L_0^{-1}$ tiene norma total a lo sumo $8\ell(L_0u)$. A campo nulo el primer nivel es 6, correspondiente a las trazas de plaquetas. Un soporte no trivial no tiene extremos libres por la ley de Gauss. Un soporte de cuatro enlaces es una plaqueta y sus espines deben coincidir. Fuera de ese nivel y las constantes, la energía es al menos $15/2$. Para $|z-6|=1/2$ se cumple $\|L_0(L_0-z)^{-1}\|\le12$ en el cociente libre. Lo mismo para $\mathrm{Re}\,z\le 13/2$, $|z-6|\ge1/2$. La serie de Neumann es válida porque $12\cdot8\cdot8/4096<1$. El proyector de Riesz $P$ sobre la banda tiene norma a lo sumo 2, usando longitud del círculo y resolvente libre de norma a lo sumo 2. No hay otros estados físicos de energía inferior a $13/2$ en el cociente, excepto los de la banda. En efecto las autofunciones físicas pertenecen al álgebra de Fourier con dos derivadas por regularidad elíptica y Sobolev en volumen finito. La misma identificación del proyector con el espectral físico se sigue de unicidad de la resolvente en las dos realizaciones para fuentes suaves.

Para evaluar Gram, sea $\mu$ la funcional estacionaria normalizada. En reales es la densidad proporcional a $e^{2u}$. En complejo se obtiene resolviendo por bloques la ecuación $\mu A=0$ con $\mu1=1$. Si $b$ es la fila constante de la perturbación actuando en el complemento de Haar, el otro bloque de $\mu$ es $-b\bar A^{-1}$. Su norma es a lo sumo $8\ell(L_0u)/(1-8\ell(L_0u))$, luego $\|\mu\|\le2$. En particular se evita estimar una exponencial del volumen.

Para dos trazas usar las entradas de $\operatorname{Cov}_\mu(\chi_p,\chi_q)$ y $\operatorname{Cov}_\mu(\chi_p,P\chi_q)$ tomando representante sin constante de Haar del proyector. Están acotadas en módulo por 48, pues cada traza tiene norma 2 y $\|P\|\le2$. Se puede usar 100 como cota común. En el origen ambas matrices son la identidad.

Para los coeficientes de Taylor de orden $j$, poner a cero los parámetros ajenos al monomio. Al separar las caras activas por contactos de enlaces, la ecuación del vacío se descompone por componentes. Sobre enlaces de componentes disjuntas el producto estacionario factoriza. Una función de una unión de componentes permanece en ella bajo la resolvente y el proyector, por reducción en reales y continuación analítica. Por ello ambas entradas centradas se anulan entre fuentes no conectadas, incluyendo el caso de que queden enlaces libres. Una conexión con $j$ caras activas requiere distancia en norma máxima a lo sumo $j+2$ entre esquinas. Hay a lo sumo $3(2j+5)^3$ posibles destinos por fila. En la recta de campo constante, Cauchy a radio $1/8192$ da por entrada y orden $100(8192\kappa)^j$ tras evaluar. Con $q=8192\kappa\le 2^{-32}$ la suma de fila de la corrección no supera
$$
   300\sum_{j\ge1}(2j+5)^3 q^j
      \le37500\sum_{j\ge1}(8q)^j
      \le 600000 q .
$$
Aquí $(j+1)^3\le8^j$. En los tres modos espaciales constantes los mismos errores acotan la norma matricial por simetría y suma de fila. Por tanto para el vector $(0,1,1)$ el error en el peso total o en una proyección cúbica de la banda es menor que $1/100$.

En esa fibra la banda tiene dimensión tres por continuidad de rango y se descompone en escalar y doblete de las permutaciones, cada uno una sola vez. Las trazas proyectadas efectúan la identificación por invertibilidad del Gram. Schur hace escalar el operador en cada componente, aunque los dos autovalores pueden coincidir. Los pesos libres son $4/3$ y $2/3$. El peso del nivel inferior visible es al menos $197/300$, cualquiera que sea el orden. El total es a lo sumo $603/300$. Así la fracción del borde supera $13/40$.

El filtro de pesos $e^{-2dE}(1-e^{-hE})^4$ es decreciente para $E\ge11/2$ cuando $d\ge1$, porque la derivada logarítmica es $-2d+4h/(e^{hE}-1)\le-2d+4/E$. No empeora esa fracción. El lema de [CANALES_Z](CANALES_Z.md) con razón de cola $27/13$ da (Z1). No se usó el signo de la separación entre las dos energías.

**Qué queda fuera.** La demostración en papel necesita revisión de las estimaciones de Fourier y del paso de regulador. Lean comprueba sólo las implicaciones algebraicas enumeradas en [LEAN_Z](LEAN_Z.md). La restricción a $\kappa$ pequeño significa interacción magnética débil frente al término eléctrico en unidades de la red espacial. No se puede dejar que el acoplamiento efectivo salga de este intervalo, ni aplicar directamente esta prueba a una trayectoria isotrópica que retire la red espacial.
