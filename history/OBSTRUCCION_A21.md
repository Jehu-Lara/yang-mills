# Por qué falla la continuación directa del régimen hamiltoniano controlado

[Dictamen](MALLA_A21.md) · [Hipótesis y normas de la prueba previa](HAMILTON_Z.md)

**Alcance.** Proposición de manuscrito que usa las estimaciones perturbativas de Z, sujetas a revisión. Se retira primero el paso temporal a $L$ fijo en Wilson SU(2). El paso espacial es $a\downarrow0$, $L$ par, $L\ge8$, $aL\to\infty$. Se permite variar $0\le\kappa_a\le2^{-45}$ y convertir el hamiltoniano adimensional $H$ de Z en $b_a H$ con cualquier $b_a>0$. Se estudia $Y_x=\chi_{P_2(x)}+\chi_{P_3(x)}$ centrada, o su promedio de traslaciones de celda con coeficientes fijos de suma uno. Esta última precisión importa fuera de momento cero. La conversión de amplitud $Z_a>0$ es común a todos los tiempos e impulsos.

Sea $\nu_{a,k}$ la medida espectral para $L^{-3/2}\sum_xe^{ik\cdot x}Y_x$, $k$ permitido en el toro, y
$$
 Q_a(t,k)=Z_a\int e^{-(t+2d)b_a E}(1-e^{-h b_a E})^4\nu_{a,k}(dE),\qquad d\ge0,\ h>0 .
$$
Aquí $t,d,h$ son físicos. El resultado vale también sin el factor de diferencias, cambiando las potencias de $b_a$ que siguen por 1.

**Conclusión.** Esta familia no puede tener un límite no nulo de correlaciones a tiempo separado con espectro en $E_{\rm físico}\ge |p|$ para todo momento físico. Para $b_a$ acotado las señales normalizadas se aplanan en $p=k/a$. Para $b_a$ no acotado hay una subsucesión que pierde la señal. Es una obstrucción a esta trayectoria, canal y renormalización. La estimación de $D$ del manuscrito anterior queda intacta.

## 1. Aceleración del reloj

En el complemento del vacío el espectro adimensional está en $[11/2,\infty)$ por Z. Luego
$$
 Q_a(t+\delta,k)\le e^{-11 b_a\delta/2} Q_a(t,k).
$$
En una subsucesión $b_a\to\infty$ esto implica señal límite cero a todo tiempo positivo si es finita a todos ellos. Vale para paquetes por integración positiva. En particular con $b_a=1/a$ y $d>0$ fijo se cumple $b_a d\ge1$ eventualmente. Z da $D_a(t,0)\le17/13$ en cada prefijo y, aun así, falla la no trivialidad. Ya para $\kappa=0$ hay un solo nivel 6 y $D=1$. La obstrucción de unidades de red tiene [antecedentes explícitos](FUENTES_A21.md).

## 2. Relojes acotados, incluido el intento de seleccionar energías muy altas

Para $0<b=b_a\le B$ y $t$ en compacto de tiempos positivos, sea $C_a(t,x)$ el núcleo de la correlación de dos fuentes locales sin $Z_a$, con el mismo filtro, de modo que $Q_a(t,k)=Z_a\sum_x C_a(t,x)\cos(k\cdot x)$. Es real y par por reversibilidad, traslaciones y realidad. Probaremos con constantes uniformes en $L,a,\kappa,b$
$$
 \sum_x(1+|x|^2)|C_a(t,x)|\le C b^4,\qquad
 \sum_x C_a(t,x)\ge c_0 b^4,\qquad c_0>0 . \tag{6}
$$
$|x|$ usa el representante de distancia mínima en unidades de malla. Para la segunda desigualdad, en $k=0$ la banda $[11/2,13/2]$ tiene peso mayor que 1 por Z. Usar $1-e^{-y}\ge y e^{-y}$ con $y=hbE$. La primera desigualdad es la parte que impide rescatar la propagación mediante el filtro a $b\downarrow0$.

### Prueba del momento espacial

Trabajar en el cociente de Fourier invariante módulo constantes de Z con $A=L_0+D$, $D=-2\Gamma(u,\cdot)$. Para evitar confusión, $D$ aquí denota la perturbación. Dar al bloque $\pi$ el peso $\lambda^{N_\pi}$ con $1\le\lambda\le2$, $N_\pi=\sum_e2j_e$. El producto sigue siendo submultiplicativo por Clebsch–Gordan y las derivadas conservan el bloque. Cada plaqueta cuesta a lo sumo 16 veces su norma original. En el polidisco complejo $|\kappa_p|\le r=2^{-18}$ la iteración de Z con $k$ reemplazado por $16r$ da
$$
 \ell_\lambda(L_0u)\le 128 r,\qquad
 \|Dv\|_\lambda\le \theta\|L_0v\|_\lambda,\qquad \theta=1024 r<1.
$$
Las cotas admiten un radio algo mayor. La unicidad de la iteración identifica el mismo $u$. Como $E_\pi\le 3 N_\pi^2/2$ en cada bloque no constante, $L_0$ es acotado de peso $\lambda$ a $\lambda'<\lambda$ por $\sup_{n\ge1}(3n^2/2)(\lambda'/\lambda)^n$. Pasando sucesivamente por $2,7/4,3/2,5/4,1$ se obtiene $\|A^4Y_x\|_1\le C$ independiente del volumen. El subíndice 1 aquí significa peso uno. Se puede tomar $Y_x$ sin centrar en el cociente.

La extensión analítica de la evolución a los parámetros complejos se controla sin una constante exponencial en el volumen. Con $S_0(s)=e^{-s L_0}$,
$$
 \int_0^\infty\|D S_0(s)v\|_1ds\le
 \theta\int_0^\infty\|L_0 S_0(s)v\|_1ds=\theta\|v\|_1.
$$
La última igualdad usa la suma absoluta por bloques. Iterar $S_{n+1}(t)=-\int_0^t S_n(t-s)D S_0(s)\,ds$ da $\sup_t\|S_n(t)\|\le\theta^n$. Se obtiene una familia continua fuerte y holomorfa en los parámetros aplicada a cada vector, por convergencia uniforme e integración dominada. Su transformada para $z>0$ es $(L_0+z)^{-1}(I+D(L_0+z)^{-1})^{-1}$. Para parámetros reales coincide con la evolución física conjugada en el cociente. En efecto la solución de la ecuación de resolvente pertenece al dominio de $L_0$ por la fórmula, y la inclusión en el espacio físico módulo constantes es continua a volumen fijo. Unicidad de resolvente y de Laplace dan la identificación.

En reales se representa el factor filtrado como
$$
 e^{-(t+2d)b A}(1-e^{-hbA})^4Y_x
  = b^4\int_{[0,h]^4}
       e^{-b(t+2d+s_1+\cdots+s_4)A} A^4Y_x\,d^4s .
$$
La derecha define la extensión analítica. Tomar covarianza con $Y_0$ usando la funcional estacionaria de Z, de norma a lo sumo 2. Su módulo resulta $\le C' b^4$ en todo el polidisco. Sin diferencias basta la estimación del semigrupo y se omite $b^4$.

Para un monomio de grado $j$, poner a cero los parámetros de caras ajenas. Si no existe cadena de caras activas por enlaces compartidos entre las fuentes, los conjuntos de componentes de enlaces que tocan a cada una son disjuntos. En reales el vacío factoriza en ellos y la evolución de la segunda fuente permanece en sus componentes. También los enlaces libres forman factores. La covarianza se anula, luego el coeficiente es cero por analiticidad. En consecuencia a grado $j$ sólo contribuyen $|x|_\infty\le j+C_1$ con $C_1$ fijo para los soportes elegidos. Aplicar ahora Cauchy a la recta con todos los parámetros iguales, **después** de establecer esa anulación. La suma ponderada está acotada por
$$
 C'' b^4\sum_{j\ge0}(1+j)^5(\kappa_a/r)^j,\qquad \kappa_a/r\le 2^{-27}.
$$
Esto prueba (6) sin contar los monomios por separado. La prueba usa la perturbación pequeña en todas las caras, condición ausente en la trayectoria física débilmente acoplada.

## 3. Una condición espacial necesaria

Dar a $C$ su normalización $Z_a$ y escribir $W_a(t)=Z_a\sum_x |x|^2|C_a(t,x)|$. Por $1-\cos u\le u^2/2$,
$$
 |Q_a(t,k)-Q_a(t,0)|\le \tfrac12 |k|^2 W_a(t).
$$
Si existen límites puntuales con $k_a/a\to p$, $Q(t,0)>0$ y espectro en el cono, es necesario, con $r_p=e^{-\delta|p|}$,
$$
 Q(t+\delta,0)-r_p Q(t,0)\le
 \liminf_a \tfrac12 |k_a|^2 [W_a(t+\delta)+r_p W_a(t)]. \tag{7}
$$
En efecto la diferencia a impulso $k_a$ tiene límite no positivo. La desigualdad finita con ese error se verifica en «Malla.cono». Si $Q(t+\delta,0)>0$, el lado izquierdo es positivo para algún $p$ finito grande. Se requiere entonces un segundo momento absoluto de orden al menos $a^{-2}$ entre esos dos tiempos. En (6), finitud de $Q_a(t,0)$ en el límite acota $Z_a b_a^4$ y contradice (7).

**Control sin evaluar una distribución a momento cero.** Usar paquetes con pesos de momento no negativos, suaves de soporte físico compacto e integral uno, con sumas de Riemann normalizadas en el toro. En ese soporte $k=O(a)$, luego (6) da a cada paquete una cota inferior $(c_0-O(a^2))Z_a b_a^4$ y superior $C Z_a b_a^4$. Basta finitud de un paquete para acotar el producto. Todos los paquetes tienen entonces el mismo límite a cada tiempo. Para paquetes soportados en $|p|\ge P$ el cono exige un cociente entre tiempos como máximo $e^{-\delta P}$. Hacer $P$ arbitrariamente grande excluye toda señal posterior positiva. También se puede promediar el tiempo inicial con una función positiva de integral uno en un compacto de tiempos separados y comparar con su trasladada. Así se evita suponer la existencia de valores puntuales temporales. En esta versión se presupone convergencia contra dichos paquetes, como en un límite temperado en momento.

**Límite de la refutación.** Una inserción con mezcla y normalización singular que anule la banda, una trayectoria que salga del intervalo pequeño o una construcción distinta no satisfacen necesariamente (6). Tampoco se excluye una teoría sin propagación espacial si se renuncia a la condición relativista. Esta conclusión no refuta la brecha de Yang–Mills.
