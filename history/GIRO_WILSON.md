# Una estimación microscópica a cualquier acoplamiento

[Dictamen](SOLAPAMIENTO.md) · [Qué pierde una red de líneas desnudas](REDES_WILSON.md) · [Criterio previo](CURL_T00.md)

Este cálculo permite conservar la medida isotrópica física en cada toro, las dos paredes y la fuente renormalizada si se dispone de su representante local. No se reemplaza el límite de volumen fijo por el vacío de la transferencia a malla fija. Las estimaciones que siguen reducen el trabajo de representación necesario. No dan todavía el margen infrarrojo.

## 1. Presupuesto de variación angular

Sea $F$ la diferencia centrada interior y $f_j=\mathbb E[\tau_{ja}F\mid\mathcal B]$ para las dos paredes opuestas. Definir $J_k$ por la correlación reflejada de hueco $ka$. Entonces $\mathbb E f_i f_j=J_{i+j}$. Usar índices compatibles con las bandas y con valores positivos. Poner

$$
 D_m=\log\frac{J_0J_{2m}}{J_m^2},\qquad
 b_k=\log\frac{J_{k-1}J_{k+1}}{J_k^2}.
$$

Por telescopado,

$$
 D_m=\sum_{k=1}^{2m-1}\min(k,2m-k)b_k. \tag{13}
$$

Para índices impares $b_{2j+1}=\log(1+R_j)$ con
$$
 c_j=J_{2j+1}/J_{2j},\quad
 H_j=\tau_{(j+1)a}F-c_j\tau_{ja}F,\qquad
 R_j=\frac{J_{2j}}{J_{2j+1}^2}\|\mathbb E[H_j\mid\mathcal B]\|^2 .
$$
Esto es exacto por proyección de una señal sobre la precedente. No se intercambian las dos paredes por una sola.

Para tratar los índices pares sin presuponer una geometría de reflexión adicional, **usar sólo la secuencia de huecos pares** $K_l=J_{2l}$. También se puede comprobar el signo de los términos de (13) por transferencia. Por positividad de la transferencia de Wilson, las correlaciones de una banda y su reflejo, separadas en un toro, son sumas positivas de potencias $z^k$. En la base propia de la transferencia, las amplitudes son módulos cuadrados de elementos de la banda y las potencias provienen de los dos intervalos vacíos. Los cocientes $z$ pueden superar uno por la vuelta térmica. Dejar un margen vacío a los dos lados evita autovalores cero. Entonces $b_k\ge0$ para todo $k$, por Cauchy–Schwarz.

Para cada $l$ con $2l+2$ admisible se obtiene

$$
 b_{2l-1}+2b_{2l}+b_{2l+1}
 =\log\frac{J_{2l-2}J_{2l+2}}{J_{2l}^2}
 =\log(1+R'_l),
$$

donde $R'_l$ usa la proyección de $f_{l+1}$ sobre $f_{l-1}$, con prefactor $J_{2l-2}/J_{2l}^2$. Es mejor aplicar (13) directamente a $K$. Para $m=2r$ da, sin desigualdad ni doble conteo,

$$
     D_{2r}=\sum_{l=1}^{2r-1} \min(l,2r-l)\log(1+R'_l). \tag{14}
$$

En particular todo término se mide en las mismas dos paredes. La prueba de (14) sólo requiere Gram y telescopado.

Para el objetivo físico basta que el límite superior en la extracción, con $2ra\to t_n=2^n t_0$ a $n$ fijo, esté acotado por $12n\log 2+\log(n+1)+C$ para todo $n$ tardío. El incremento angular en **todas** las escalas es el que se debe pagar. Por ejemplo, una cota $R'_l\le p/l^2$ a partir de tiempo físico fijo con $p<12$, y una contribución inicial acotada uniformemente, bastaría. En efecto la primera mitad de la suma cuesta a lo sumo $p\log(t_n/t_0)+O(1)$ y la segunda $O(1)$. Esto es suficiente y no se ha probado para el ajuste de Wilson.

## 2. Cancelaciones entre enlaces sin asumir signos de correlaciones

Para cada $l$ poner $H=\tau_{(l+1)a}F-(J_{2l}/J_{2l-2})\tau_{(l-1)a}F$. Revelar sucesivamente los enlaces de las paredes, con $\mathcal A_i$ la información de los primeros $i$ y $\mathcal A_0$ trivial. Por ortogonalidad de incrementos de martingala,

$$
 \|\mathbb E[H\mid\mathcal B]\|^2=
 \sum_i \mathbb E\left(\mathbb E[H\mid\mathcal A_i]-
                         \mathbb E[H\mid\mathcal A_{i-1}]\right)^2 . \tag{15}
$$

Al comenzar con un bosque maximal de ambas paredes, todos sus incrementos son exactamente cero para una fuente invariante. Las transformaciones en vértices actúan transitivamente en sus asignaciones de enlaces. El primer coste posible corresponde a cerrar un ciclo. No se ha acotado cada influencia por su módulo antes de centrar la señal. Los términos conectados de una acción no abeliana pueden tener signos diferentes.

## 3. Truncación con un error explícito incluso para $\beta$ grande

Al revelar el siguiente enlace $U$ y dado el prefijo $\mathcal A$, escribir $h=H-\mathbb E[H\mid\mathcal A]$. Condicionar además en todos los demás enlaces, denotados por $R$. La fuente interior no depende de $U$. Respecto a Haar, la densidad $p_R(U)=e^{V_R(U)}/Z_R$ tiene $|V_R|\le b=6\beta$ con traza real normalizada. Definir
$$
 p(U)=\mathbb E[p_R(U)\mid\mathcal A],\qquad
 N(U)=\mathbb E[h\,p_R(U)\mid\mathcal A].
$$
El coste condicional es exactamente $\int |N|^2/p\,dU$. Se promedian todos los entornos **antes** de elevar al cuadrado. Reemplazar el exponencial del numerador de $p_R$ por el Taylor de grado $D$, manteniendo $Z_R$ exacto. Las cantidades resultantes llevan subíndice $D$. Para
$$
 \varepsilon=e^{2b} b^{D+1}/(D+1)!<1
$$
el error puntual relativo de $p_{R,D}$ es a lo sumo $\varepsilon$. En particular $p_D\le (1+\varepsilon)p$ y $p_D>0$. Por Cauchy–Schwarz ponderada,
$$
 \int \frac{|N-N_D|^2}{p}\,dU\le
         \varepsilon^2\mathbb E[h^2\mid\mathcal A].
$$
Luego si hay $N_b$ enlaces revelados y $Q_D=\sum_i\mathbb E\int |N_{i,D}|^2/p_{i,D}\,dU$, Minkowski da

$$
 \|\mathbb E[H\mid\mathcal B]\|
 \le\sqrt{(1+\varepsilon)Q_D}
       +\varepsilon\sqrt{N_b}\|H\|_2 . \tag{16}
$$

En SU(2) fundamental los numeradores y denominadores empleados sólo tienen espines hasta $D/2$ en el enlace que se revela, por la regla del producto tensorial. Su cociente no es necesariamente de espín acotado. Las integrales sobre el entorno siguen siendo del modelo completo. No se han truncado las representaciones en todo el volumen.

A volumen y separación físicos fijos, con $\beta=O(\log(1/a))$, se puede obtener error de cualquier orden polinómico prescrito tomando $D=O(\log(1/a))$. Basta usar $(D+1)!\ge((D+1)/e)^{D+1}$ y aumentar el coeficiente. Si la norma ordinaria de la fuente crece a lo sumo polinómicamente, los $J$ de los intervalos considerados están acotados superior e inferiormente y el número de enlaces es polinómico, esto permite hacer despreciable el error de (16) incluso al sumar (14). En detalle, se puede imponer error en norma $o(a^2)$ por término, pues la suma de pesos es $O(a^{-2})$ para tiempo final fijo y la derivada de $\log(1+x^2)$ tiene módulo a lo sumo uno. Se debe verificar la uniformidad en las posiciones de la banda. Alternativamente, para cada toro finito se puede elegir $D$ por (16) con los factores reales, sin afirmar una tasa logarítmica.

**Lo que queda.** Ni el bosque ni la cola de representaciones dan una cota para $Q_D$ en los ciclos restantes. La estimación dinámica pendiente es la suma ponderada (14) con esas cantidades, después de las cancelaciones de $N_{i,D}$. Que las representaciones necesarias por paso sean acotables no hace pequeño su peso. Tampoco la concentración de líneas desnudas de [REDES_WILSON](REDES_WILSON.md) acota la información que aparece al completar la pared.
