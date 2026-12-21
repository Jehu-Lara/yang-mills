# Una cancelación que sí da contracción fuera del momento cero

[Balance](BALANCE.md) · [Control numérico y algebraico](ensayo_diagonal.py)

**Resultado bajo una hipótesis adicional de reflexión.** Considerar un estado de red infinita, invariante por traslaciones, con positividad de reflexión en los planos coordenados de sitios y enlaces y en los planos diagonales de sitios $x_0+x_i=c$ para todo entero $c$. En su reconstrucción OS axial, sean $T\ge0$ la transferencia contractiva de un paso e $U_i$ las traslaciones unitarias espaciales. Para $T=e^{-E}$, $U_i=e^{ip_i}$ en el espectro conjunto y $E<\infty$, se tiene

$$
 \sinh(E/2)\ge|\sin(p_i/2)| \qquad(i=1,2,3). \tag{D}
$$

El método no suma los cuadrados sobre $i$. No se usa un límite continuo.

## Dos lecturas de una misma correlación

Escribir $A=e_0+e_i$, $B=e_0-e_i$. En la reconstrucción axial son $TU_i,TU_i^*$. En la reconstrucción diagonal relativa a $x_0+x_i=0$, el paso $A$ da una contracción positiva $S$, y $B$ una unitaria $V$ tangente. En efecto, $A$ es normal y el plano de coordenada $1$ prueba positividad porque reflejar en él equivale a componer la reflexión en cero y trasladar por $A$. Por simetría de la forma, la norma OS de una traslación por $A$ al cuadrado se acota por la norma del vector por la norma del trasladado por $2A$. Iterando Cauchy–Schwarz y usando la cota uniforme de las correlaciones de funciones locales acotadas por su norma suprema se obtiene contractividad. Ambas traslaciones conmutan.

Sea $F$ una función local acotada de soporte positivo axial y $\Theta_0$ la reflexión axial antilineal. Para $m$ grande fijo, un polinomio complejo $P$ y $k\ge1$ considerar

$$
 \omega\left((\Theta_0 F)\,\tau_{2m A+2m B}
      P(\tau_A)^k\overline P(\tau_B)^k F\right),
$$

donde la barra conjuga los coeficientes. En tiempo axial esta expresión es

$$
 \int t^{4m}|P(t e^{ip_i})|^{2k}\,d\mu_F(t,p_i).
$$

En lectura diagonal, por traslación, los dos vectores fijos son $\Theta_d\tau_{-m A}\Theta_0 F$ y $\tau_{m A+2m B}F$, ambos admisibles al elegir $m$ grande. Entre ellos actúa $P(S)^k\overline P(V)^k$. La cota de Cauchy–Schwarz da

$$
 \int t^{4m}|P(t e^{ip_i})|^{2k}\,d\mu_F
 \le C_F(\|P\|_{[0,1]}\|P\|_{|z|=1})^k .
$$

Tomar raíces y pasar al límite, usando que el factor $t^{4m}$ no elimina soporte para $t>0$. Por totalidad y aproximación de coeficientes racionales complejos, en el espectro conjunto se cumple

$$
 |P(z)|^2\le \|P\|_{[0,1]}\|P\|_{|z|=1},\qquad z=t e^{ip_i}.
$$

## Polinomios con cancelaciones

Para $0<r<1$ y $s>0$ aproximar en el disco cerrado por Taylor

$$
 f(z)=\cos\left(s\log\frac{1+\sqrt{rz}}{1-\sqrt{rz}}\right).
$$

Es holomorfa en $|rz|<1$ porque el coseno elimina el cambio de signo de la raíz. La fracción está en el semiplano derecho y el logaritmo es el principal. En el intervalo real positivo $|f|\le1$, y en el disco $|f|\le\cosh(s\pi/2)$. Si $\alpha$ es el argumento de la fracción en $z$, entonces $|f(z)|^2\ge\sinh^2(s\alpha)$. Al hacer $s\to\infty$ se obtiene $|\alpha|\le\pi/4$. Enviar $r\uparrow1$ da $2\sqrt t|\sin(p_i/2)|\le1-t$, que equivale a (D). El caso $t=1,p_i=0$ se admite por continuidad.

Por ejemplo en el subespacio con $\max_i |p_i|\ge aP_0$, $0<aP_0\le\pi$, el factor de contracción para un incremento físico $b$ con $b/a$ entero está acotado por

$$
 \exp[-2(b/a)\operatorname{arsinh}(\sin(aP_0/2))]\ \longrightarrow\ e^{-bP_0}.
$$

En una teoría de Wightman reconstruida, el propio cono espectral da $e^{-bP_0}$ para $|\mathbf P|\ge P_0$ sin necesitar esta prueba reticular. La dificultad permanece en los estados con impulso espacial pequeño.

## Intento de refutación

La igualdad se alcanza sobre un eje para el campo escalar libre sin masa con laplaciano de vecinos inmediatos, cuya relación es $\sinh^2(E/2)=\sum_i\sin^2(p_i/2)$. Un campo así en cuatro dimensiones tiene covarianza de Fourier inversa del laplaciano. Las reflexiones diagonales separan los enlaces vecinos por una capa de sitios, lo que da positividad por condicionamiento, y la reconstrucción axial se obtiene por integración de la frecuencia temporal. Por tanto los supuestos de simetría solos no dan un término de masa.

Para la acción de Wilson la reflexión en una diagonal puede cortar una cara en dos caminos. El peso correspondiente es de tipo positivo en el producto de un camino por el inverso del reflejo del otro. Este es el mecanismo de [positividad diagonal del bootstrap, §3](https://doi.org/10.1007/JHEP03(2025)099). Funciona en cajas libres simétricas respecto de **esa** pared. Un límite de cajas centradas no es automáticamente invariante por todas las traslaciones. Con unicidad de Gibbs sí se puede tomar esa misma ley para todas las paredes, por ejemplo en el régimen de Dobrushin.

En un toro cúbico de período par $L$, la reflexión $(x_0,x_i)\mapsto(-x_i,-x_0)$ envía un sitio de suma $L/2$ a otro desplazado por $(-L/2,-L/2)$ módulo $L$. No fija punto a punto esa pared. El problema está señalado en la [construcción de QED escalar 3D, observación 12.5 y §14](https://hexagonmath.org/pdf/2611.00321v2#page=64). Su solución usa hipótesis del modelo. No he justificado la positividad diagonal para todas las extracciones periódicas débiles de Wilson 4D. Esa omisión impide invocar (D) sin condiciones en dichos reguladores. No afecta a BLOQUES ni a ENERGIA.
