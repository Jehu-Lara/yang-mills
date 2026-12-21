# Wilson 4D · De dos toros a una cota uniforme en el volumen

20 de diciembre de 2026 en México · [Paso al continuo](DISPERSION.md) · [Fuentes y límites](REVISION.md) · [Verificador](verificar_toros.py)

**Resultado.** Doy una demostración condicional para cualquier grupo compacto con la acción de Wilson indicada abajo. Doy además una demostración incondicional en acoplamiento fuerte. El dato faltante en el ajuste hacia el continuo es una desigualdad sobre dos funciones de partición. La idea de propagación por potencias tiene precedentes directos. Aquí desarrollo una variante con un parámetro de entropía, alargamiento en tres direcciones y dos opciones de proporción temporal. No se afirma novedad bibliográfica.

## 1. Normalización y teorema

Sea $G$ compacto en una representación unitaria de dimensión $d$. Usar Haar de probabilidad independiente en los enlaces del toro periódico, una cara por par de orientaciones y sitio, y peso $\exp(\beta\sum_p P_p)$, donde $P_p=\Re\operatorname{Tr}(U_p)/d$. Se puede restar $1$ a cada $P_p$ sin cambiar los cocientes empleados. $\beta\ge0$ es el coeficiente de la traza normalizada. Es la convención de [PublicWilson.lean](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/PublicWilson.lean#L24-L46).

Sean $Z(t;S)$ la función de partición de lados $t,S_1,S_2,S_3$ y $F=\log Z$. Todas las longitudes de este documento se cuentan en pasos de red. A $\beta$ fijo la permutación de ejes conserva $Z$ y en cada eje $Z(t;S)=\operatorname{Tr}T_S^t$ con $T_S$ positivo. Estos son los únicos datos de la medida que exige la propagación.

Para $c=2$ o $3$ definir

$$
D_c(t;S)=cF(t;S)-F(ct;S),\qquad
D_c(s)=D_c(s;cs,cs,cs).
$$

**Teorema.** Sea $s\ge128$ entero. Cualquiera de las dos filas basta, por separado.

| $c$ | Hipótesis suficiente | $r_*$ | $K$ | $C$ | $k$ |
|---|---:|---:|---:|---:|---:|
| 2 | $D_2(s)\le0.050$ | $1/32$ | $19/16$ | $3.60$ | 38 |
| 3 | $D_3(s)\le0.110$ | $1/20$ | $17/16$ | $3.22$ | 26 |

En toda sección espacial rectangular de lados enteros $S_i\ge cs$ el vacío de transferencia es simple. La brecha logarítmica en unidades de red satisface

$$
-\log(\lambda_1/\lambda_0)\ \ge\ (\log k-C)/s\ > 0.03/s .
$$

En general se permite cualquier $u_0>C$ tal que $D_c(s)\le c\,d_c(e^{-u_0})$, donde $d_c(r)=\log(1+r)-c^{-1}\log(1+r^c)$. Entonces la tasa es $\mu=(u_0-C)/s$. Hay control del **peso de todos los estados excitados**. Para cualquier entero $n\ge s$ y lados $cs\le S_i\le cn$,

$$
 R_n(S):=\sum_{j>0}(\lambda_j/\lambda_0)^n
 \ \le\ \exp[-C-\mu n]. \tag{T}
$$

En particular, para un toro simétrico de lado $L$, al tomar $n=\lceil L/c\rceil$ se controla la traza a un tiempo mucho menor que $L$. El límite espacial no precede forzosamente al del paso de red.

### Por qué se aplica a Wilson

En una sección espacial se parte de $L^2$ del producto de grupos en los enlaces espaciales. La convolución de un enlace usa $w(g)=\exp[\beta\Re\operatorname{Tr}(g)/d]$. El carácter y su conjugado son de tipo positivo, y productos y sumas con coeficientes positivos conservan esa propiedad. Por la serie exponencial, la convolución es positiva. El producto de convoluciones conmuta con las transformaciones de calibre de la sección por centralidad. Integrar los enlaces temporales inserta la proyección ortogonal de Haar sobre invariantes. Multiplicar a ambos lados por la raíz del peso espacial da $T_S$. El núcleo es continuo sobre un compacto y el operador es Hilbert–Schmidt, por lo que las potencias usadas son de traza. Al multiplicar núcleos y cerrar el tiempo se recuperan exactamente las integrales de Wilson. No se descartan sectores de flujo. Véanse la [construcción de Lüscher](https://doi.org/10.1007/BF01614090) y la [descripción explícita en §6](https://rstation.ai/problems/yang_mills/papers/4).

## 2. Demostración de la propagación

### 2.1. Parámetro de defecto

Escribir $x_j=(\lambda_j/\lambda_0)^t$ para $j>0$, $R=\sum x_j$, $S_c=\sum x_j^c$. Los autovalores se cuentan con multiplicidad. Entonces

$$
D_c/c=\log(1+R)-c^{-1}\log(1+S_c)=d_c(r).
$$

Si $D_c/c\le d_c(r_*)$, el parámetro $r\in[0,r_*]$ está bien definido. En efecto, $S_c\le R$ da $D_c\ge(c-1)\log(1+R)$, por lo que $R<1$ y el autovalor mayor es simple. Como $S_c\le R^c$ y $d_c$ crece hasta $1$, se obtiene $R\le r$. Escribir $u=-\log r$. El caso $r=0$ se entiende por continuidad o por rango uno.

### 2.2. Alargar el tiempo multiplica al menos $u$ por el factor de alargamiento

Para la misma sección espacial interpolar potencias reales del operador positivo. Sean $l_j=-\log x_j$ y $d=D_c/c$. Al diferenciar,

$$
 -t d'(t)=\sum_j l_j x_j
 \left(\frac1{1+R}-\frac{x_j^{c-1}}{1+S_c}\right).
$$

Los términos con $x_j=0$ valen cero. La diferenciación es legítima por sumabilidad de una potencia estrictamente menor, pues $t\ge128$. Los paréntesis son positivos en el rango considerado. Como $l_j\ge u$,

$$
 -t d'(t)\ge u\left(\frac1{1+S_c}-\frac1{1+R}\right)
 \ge u\left(\frac1{1+r^c}-\frac1{1+r}\right)=u\,r d_c'(r).
$$

La segunda desigualdad usa que $z^{-1}-e^{-d}z^{-1/c}$ decrece para $1\le z\le1+r_*^c$, con $z=1+S_c\le1+r^c$. El defecto decrece al alargar el tiempo, por lo que el argumento permanece en el rango. Así $t u'(t)\ge u(t)$ y $u(qt)\ge q u(t)$ para $q\ge1$. Esta derivación se aplica también a $c=3$.

### 2.3. Coste de alargar un lado espacial

Tomar $t=n$ y un lado transversal exactamente $cn$, dejando libres los otros dos. Cambiarlo por $qcn$ entero, $q\ge1$. Leyendo ese lado como tiempo, la monotonía de las normas de potencias da $F(n;qcn,\ldots)\le qF(n;cn,\ldots)$. En el segundo término de $D_c$ aparece el espectro original, porque se permutan los dos lados iguales antes del cambio. Resulta

$$
 d_{\rm nuevo}\le q\log(1+R)-c^{-1}\log(1+\sum_j x_j^{cq}).
$$

Restar $d$ y usar $1-x^{c(q-1)}\le c(q-1)\log(1/x)$. Dado que $x^{c-1}\log(1/x)$ crece hasta $r_*$,

$$
 d_{\rm nuevo}-d\le(q-1)\left(r+r^c\log(1/r)\right).
$$

Por otro lado $z d_c'(z)\ge z[(1+r_*)^{-1}-r_*^{c-1}]$ para $0<z\le r_*$. Integrando en $\log z$ desde $r$ hasta $r e^{K(q-1)}$, basta tomar

$$
 K \ge \frac{1+r_*^{c-1}\log(1/r_*)}{(1+r_*)^{-1}-r_*^{c-1}} .
$$

Si $r e^{K(q-1)}\le r_*$, la comparación prueba a la vez la existencia del nuevo parámetro y $u_{\rm nuevo}\ge u-K(q-1)$. No se presupone que el nuevo defecto sea pequeño.

### 2.4. Inducción y lados desiguales

Fijar un objetivo $S_i\ge cs$. En el paso $n$ usar lados $\min(S_i,cn)$. Los que crecen parten exactamente de $cn$ y cada razón es a lo sumo $1+1/n$. Los que alcanzaron su objetivo quedan fijos. Alargar primero los tres lados, después el tiempo de $n$ a $n+1$. Se obtiene

$$
u_{n+1}\ge(1+1/n)(u_n-3K/n).
$$

Las constantes satisfacen $C-3K/128>\log(1/r_*)$ y $C>3K(1+1/128)$. Si $u_n\ge C+\mu n$, ningún intermedio sale del rango y $u_{n+1}\ge C+\mu(n+1)$. Por inducción vale (T) una vez que los lados llegan al objetivo. El término $(\lambda_1/\lambda_0)^n$ está en esa suma. Enviar $n$ al infinito en esa misma sección da la tasa anunciada.

**Comparación.** La descomposición de [Grover](https://arxiv.org/abs/2611.07400) implica $D_2(s)\le-\log Q$ para $Q=Z(2s,2s,2s,2s)/Z(s,s,s,s)^{16}$, al dejar para el final el eje temporal. Así $1-Q\le1-e^{-0.05}$, aproximadamente $0.04877$, también basta para el teorema cuando $s\ge128$. El [artículo de rStation, Prop. 4.7](https://rstation.ai/problems/yang_mills/papers/4) comunica $1/69$ en dimensión cuatro para su iteración. Son condiciones suficientes con diferentes restricciones sobre el lado inicial y la tasa. La [prueba tridimensional de diciembre, §3](https://hexagonmath.org/pdf/2612.03348v1#page=7) ya utiliza defectos direccionales y pasos pequeños. No se traslada su umbral tridimensional. Nada de esta comparación decide qué valor tiene $Q$ en el ajuste físico.

## 3. Una estimación obtenida para la medida de Wilson

El siguiente resultado es independiente de los cálculos publicados para SU(2). Se sacrifica rango de acoplamiento para tener un argumento breve para cualquier grupo en la convención indicada.

Para $18\tanh\beta<1$, $s\ge128$, poner $\rho=18\tanh\beta$ y $R_0=\lfloor s/2\rfloor-4$. Entonces

$$
0\le D_c(s;\beta)\le 48 c^4 s^4\,\beta\,\rho^{R_0}/(1-\rho). \tag{W}
$$

**Prueba.** Un enlace participa en seis plaquetas y cada una contiene otros tres enlaces. A estos tamaños dos enlaces distintos comparten a lo sumo una cara. Cambiar un vecino altera el logaritmo sin normalizar de la condicional en una función de oscilación a lo sumo $4\beta$. La distancia de variación total es a lo sumo $\tanh\beta$. En efecto, si el cociente de densidades toma valores en $[a,b]$ con media uno, la cuerda de $(x-1)_+$ da $(b-1)(1-a)/(b-a)$ como cota. Maximizar a $b/a$ fijo da $(\sqrt{b/a}-1)/(\sqrt{b/a}+1)$.

Los dos toros coinciden localmente en la bola de radio $R_0$ del grafo de enlaces en torno a una plaqueta. Cada paso cambia las coordenadas de origen en a lo sumo una unidad y se deja margen para las caras de borde. Condicionar en los exteriores. En el interior acoplar las actualizaciones de un enlace elegido al azar por acoplamiento maximal. Las probabilidades de desacuerdo al actualizar quedan acotadas por la suma de las vecinas multiplicada por $\tanh\beta$, usando uno en el exterior. Se puede iniciar con ambas marginales en equilibrio y promediar las desigualdades durante $M$ pasos. Al pasar a una subsucesión de promedios con $M\to\infty$ desaparece el término de extremos. Iterar la desigualdad desde una de las cuatro aristas de la plaqueta suma caminos de longitud al menos $R_0$ con peso total a lo sumo $\rho^{R_0}/(1-\rho)$. La unión sobre cuatro enlaces y $|P|\le1$ dan $8\rho^{R_0}/(1-\rho)$ para la diferencia de esperanzas.

Hay seis caras por sitio. Si $\bar P_{\rm corto},\bar P_{\rm largo}$ son promedios por cara en los dos toros, se tiene exactamente

$$
 \partial_\beta D_c=6 c^4 s^4 (\bar P_{\rm corto}-\bar P_{\rm largo}). \tag{P}
$$

Integrar (P) desde $D_c(s;0)=0$ usando la cota uniforme anterior da (W). La no negatividad se sigue de la representación por potencias.

A $\beta\le1/20$ vale $\rho\le0.9$. Con $s=1024$ ambas filas se cumplen con holgura. Se obtiene la desigualdad matricial de la [nota](NOTA.md) en el estado de vacío de la transferencia para todas las palabras y todas las secciones del teorema, con $q=e^{-\mu h}$ para pasos temporales enteros $h$. A tiempo periódico finito sobreviven transiciones térmicas. [La estimación de dispersión](DISPERSION.md) explica cómo tratarlas.

### Refinamiento elemental para SU(2) en la representación fundamental

En (W) puede sustituirse $\rho$ por $9\beta$ para $0\le\beta<1/9$. Es un rango conocido por otros argumentos, por ejemplo [rStation 10](https://rstation.ai/problems/yang_mills/papers/10). Se incluye una prueba directa como control de la dependencia del grupo.

Representar cada enlace por un cuaternión unitario $x\in S^3$. La traza real normalizada de una cara que contiene el enlace es un producto escalar de $x$ con un vector unitario, también si el enlace lleva orientación inversa. La condicional es proporcional a $\exp(h\cdot x)$ sobre la esfera y cambiar un vecino modifica $h$ en a lo sumo $2\beta$.

Escribir $r=|h|$, $M(r)=\int\exp(r x_1)\,d\sigma(x)$ para la medida de probabilidad uniforme de la esfera y $m=M'/M$. Las varianzas en la dirección axial y las tres perpendiculares son $m'(r)$ y $m(r)/r$, por la Hessiana radial de $\log M$. Como su suma es $1-m^2$, se cumple $m'=1-3m/r-m^2$. Los momentos uniformes de orden dos y cuatro son $1/4$ y $1/8$ por integración contra la densidad proporcional a $\sqrt{1-x_1^2}$. Dan $m=r/4-r^3/96+O(r^5)$.

Así $m'<1/4$ al principio. Si hubiese un primer contacto con $1/4$ en radio positivo, entonces $m/r<1/4$ por integración y $m>0$ por simetría. Pero $m''=3(m/r-m')/r-2mm'<0$ allí, imposible para un primer contacto desde abajo. En consecuencia todas las varianzas direccionales unitarias son a lo sumo $1/4$. A lo largo del segmento de parámetros, la derivada de la densidad es la densidad multiplicada por $\Delta h\cdot(x-\mathbb E x)$. Su norma de variación total es a lo sumo $|\Delta h|/4$ por Cauchy–Schwarz con el factor $1/2$ de la variación. La influencia es a lo sumo $\beta/2$ por vecino y la suma a lo sumo $9\beta$.

En particular la misma cuenta racional de $s=1024$ con $\rho\le0.9$ funciona hasta $\beta=0.10$ multiplicando por dos el lado derecho de (W) del ejemplo general. El [estudio específico de variación total para SU(2)](https://aixiv.online/pdf/2611.02636v1#page=4) comunica un umbral aún mayor de aproximadamente $0.13103$. No se usa ese número en la prueba.

## 4. Cuánto se puede perder al cambiar de acoplamiento

Sea $s_{j+1}=2s_j$ y $\beta_j$ el acoplamiento en el nivel $j$. Se recomienza en cada escala a partir del defecto del toro corto y el largo de la misma fila. Las siguientes condiciones suficientes se comprueban con [aritmética racional](verificar_toros.py).

| $c$ | Techo $D_c(s_j;\beta_j)$ | Subida admisible $D_c(2s_j;\beta_{j+1})-D_c(2s_j;\beta_j)$ | Brecha mínima a cada nivel |
|---|---:|---:|---:|
| 2 | $2d_2(1/76)$ | $0.013$ | $0.69/s_j$ |
| 3 | $3d_3(1/50)$ | $0.029$ | $0.69/s_j$ |

En efecto, si el techo es $c d_c(1/k')$, al duplicar a acoplamiento fijo la inducción de §2.4 da $r_{2s}\le e^C/(k')^2$. Por tanto el margen es al menos $c[d_c(1/k')-d_c(e^C/(k')^2)]$, superior a la subida indicada. Se permiten bajadas arbitrarias. La fórmula (P) identifica la subida con una integral **con signo** de dos esperanzas de plaquetas. Los dos presupuestos no son comparables sin sus respectivas geometrías.

**Dónde se detiene la prueba.** Para $c=3$ se necesitaría controlar, por ejemplo, $486(2s_j)^4\int_{\beta_j}^{\beta_{j+1}}(\bar P_{\rm corto}-\bar P_{\rm largo})\,d\beta$ por $0.029$ desde un nivel inicial certificado. La cota elemental $|P|\le1$ crece como el volumen. La comparación local anterior sólo funciona cuando la suma de influencias es menor que uno. No se demostró esa cancelación a $\beta$ grande. La duplicación es una condición suficiente para una sucesión compatible. El teorema de un solo tamaño es utilizable también para otros ajustes. En octubre $\beta$ puede depender tanto del corte como del volumen, por lo que una sucesión elegida por conveniencia no sustituye el ajuste efectivo.
