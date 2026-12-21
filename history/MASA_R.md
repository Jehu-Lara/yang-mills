# Una reducción de la cota física sin suponer que la masa inicial sea positiva

[Dictamen](CURVATURA.md) · [Contraejemplos y paso a varianza](OBJECIONES_R.md) · [Fuente y medida del tensor](CONTRACCION_T00.md)

A diferencia del cálculo de banda, este apartado supone la representación espectral de la teoría límite con un tensor conservado de Lorentz. Se permite que las masas invariantes positivas se acumulen en cero. Se trabaja con la respuesta de la inserción diferenciada de [CURL_T00](CURL_T00.md). El factor por la derivada temporal finita tiene un cero de orden dos en la medida. No se supone polo de partícula ni regularidad de la medida de masas.

## 1. Una desigualdad antes de suavizar

Sea $\sigma$ la imagen de la medida $\rho$ bajo $m=\sqrt{s}$, omitiendo el átomo de masa cero que desaparece por el laplaciano. Quitar por un momento las pruebas y sustituir el cuadrado de la diferencia temporal dividido por $h^2$ por $E^2$. La medida positiva inclinada, normalizada a probabilidad, es entonces

$$
 dP_t(m,E)\ \propto\
 e^{-tE}\,m^4 (E^2-m^2)^{5/2} E^2 \mathbf1_{E>m}\,dE\,\sigma(dm). \tag{24}
$$

Se asume el canal no nulo. Para $t>0$ hay momentos de todos los órdenes por temperancia y el factor exponencial. La ley se utiliza para una comparación de integrales, sin invocar productos de campos en un mismo punto. Sea $\pi_t$ su marginal de masa, distinta de la ley local del apartado 3 de OBJECIONES_R.

**Proposición.** Para todo $t>0$,

$$
             \operatorname{Var}_{P_t}(tE)
                 \le 8+\operatorname{Var}_{\pi_t}(tm). \tag{25}
$$

## 2. El coste del movimiento relativo no supera ocho

Fijar $x=tm$ y poner $v=t(E-m)$. La ley condicional de $v>0$ tiene densidad proporcional a
$$
        p(v)=e^{-v}v^{5/2}(v+2x)^{5/2}(v+x)^2.
$$
Escribir $a_0=5/2$, $a_1=5/2$, $a_2=2$, $b_0=0$, $b_1=2x$, $b_2=x$, $q_i=v/(v+b_i)$,
$S=\sum_i a_i q_i$, $D=7-S$. La derivada logarítmica es $p'/p=-1+S/v$. Integrando la derivada de $vpf$ se obtiene
$$
 \mathbb E[vf]=\mathbb E[(1+S)f+vf'] .
$$
Aplicar primero a $1$, luego a $v$ y a $S$. Con $v S'=D-\sum a_i(1-q_i)^2$ resulta
$$
 \operatorname{Var}v
 =\mathbb E v+\operatorname{Cov}(v,S)
 =8-\mathbb E\sum_i a_i(1-q_i)^2+\operatorname{Var}S. \tag{26}
$$

La desigualdad de Brascamp–Lieb en una dimensión da, con $V=-\log p$,
$$
 \operatorname{Var} S\le\mathbb E\frac{(S')^2}{V''}
 =\mathbb E\frac{(\sum_i a_i q_i(1-q_i))^2}{\sum_i a_i q_i^2}
 \le\mathbb E\sum_i a_i(1-q_i)^2.
$$
La última desigualdad es Cauchy–Schwarz. Para verificar directamente la primera, trabajar en $[\epsilon,R]$ con la densidad restringida y normalizada. Resolver $g'-V'g=S-\mathbb E S$ por integración de $(pg)'$, tomando $g$ nula en ambos extremos por centrado. Integrar por partes para obtener
$\operatorname{Var}S=-\mathbb E[S'g]$ y
$\mathbb E[(g'-V'g)^2]=\mathbb E[(g')^2+V''g^2]$.
Cauchy–Schwarz con peso $V''>0$ prueba la estimación. Al enviar los extremos a cero e infinito se usa que $S$ y la mayorante de la fracción están acotados. Así (26) da $\operatorname{Var}v\le8$. Para $x=0$ la ley es gamma de forma 8 y la constante es exacta.

## 3. El centro condicional no expande diferencias de masa

Sea $a(x)=\mathbb E[tE\mid tm=x]=x+\mathbb E_x v$. Para $x_2>x_1$ la razón de las densidades de $v$ es decreciente en $v$, pues los factores que varían son cocientes de la forma $(v+b_i(x_2))/(v+b_i(x_1))$ elevados a exponentes positivos. Por covarianza de funciones de sentidos opuestos, $\mathbb E_{x_2}v\le\mathbb E_{x_1}v$.

En la variable $y=tE$ la razón de densidades es cero hasta $x_2$ y después proporcional a $[(y^2-x_2^2)/(y^2-x_1^2)]^{5/2}$, creciente. Luego $a(x_2)\ge a(x_1)$. Ambas cuentas prueban
$0\le a(x_2)-a(x_1)\le x_2-x_1$.
Aplicando la identidad de varianza con dos copias independientes,
$\operatorname{Var}a(tm)\le\operatorname{Var}(tm)$.
La varianza total y el apartado 2 prueban (25).

## 4. Volver exactamente a la prueba del expediente

La ley inclinada de la respuesta original es $b\,dP_t/\mathbb E_{P_t} b$, con
$$
 b(m,E)=\mathcal U(E)^2
      \left(\frac{1-e^{-hE}}{hE}\right)^2 A(\sqrt{E^2-m^2}).
$$
Sea $M=\inf\operatorname{supp}\sigma$, posiblemente cero. Para las pruebas no negativas normalizadas $0\le b\le b(M,M)$, pues $A\le1$ y los otros dos factores decrecen. $b(M,M)>0$ por continuidad, usando el valor 1 del cociente en cero. Las leyes $P_t$ se concentran en $m,E\to M$ por comparación exponencial entre dos vecindades del borde. De ahí $\mathbb E b\to b(M,M)$. Evaluando la varianza bajo la prueba en el centro óptimo de la ley sin prueba se concluye

$$
 \limsup_{t\to\infty} t^2(\log J)''(t)
     \le 8+\limsup_{t\to\infty}\operatorname{Var}_{\pi_t}(tm). \tag{27}
$$

**Condición suficiente aún abierta en la teoría pura.** Sería suficiente probar $\limsup\operatorname{Var}_{\pi_t}(tm)<4$. A diferencia de una estimación que comienza postulando una partícula masiva, esta desigualdad se puede formular sin conocer $M$. El lado derecho de (25) incluso admite la mejora que se obtiene conservando el defecto de Cauchy–Schwarz en (26).

**Control de falsación.** Si el borde es cero, la sumabilidad del canal derivado y el argumento del [apartado 2 de OBJECIONES_R](OBJECIONES_R.md) implican que el límite superior de la varianza de masa reescalada debe ser al menos 4. En el caso de Maxwell $J(t)\asymp t^{-14}$ con el coeficiente de curvatura 14 por el cambio de escala de los momentos. Los efectos de masa no se pueden omitir. Tampoco se ha probado que el número 4 sea óptimo cuando se restringe a teorías con tensor de traslaciones genuino.

La ley $\pi_t$ exige información conjunta de energía e impulso. El argumento no reconstruye esa ley a partir de una pequeña lista de lazos. La contribución cinemática se controla por positividad y Lorentz. La que falta es dinámica.

## 5. Verificación por una vía distinta

Hay una prueba más corta de la cota cinemática. Para $m$ fijo llamar $L_m(t)$ a la integral de (24) en $E$ sin el factor $m^4$. El cambio $y=tE$ da

$$
 t^8 L_m(t)=\int_{y>tm} e^{-y} y^2 (y-tm)^{5/2}(y+tm)^{5/2}\,dy .
$$

Sobre el dominio convexo $t>0,y>tm$ el logaritmo del integrando es suma de una función afín y múltiplos positivos de logaritmos de funciones afines positivas. Extendiendo por cero, es logcóncavo. El teorema de Prékopa de conservación de la logconcavidad por marginales implica $(\log L_m)''\le 8/t^2$. La derivación bajo la integral da de nuevo la cota de varianza. Para el antecedente general véase [Saumard y Wellner, revisión de logconcavidad](https://arxiv.org/abs/1404.5886). Esta comprobación no deriva la logconcavidad de la mezcla sobre masas arbitrarias. Precisamente la varianza de las medias condicionales sobrevive al mezclar.

En [Check.lean](Check.lean), «kineticCS» usa las componentes no triviales $q_1,q_2$ con pesos duplicados. «eight» recibe las tres integraciones por partes de (26) y la estimación de varianza de $S$ como premisas explícitas. «unitSlope» comprueba el paso cuadrático de la contracción de medias y «twelve» combina los márgenes. Las integraciones, la ley de masa y Prékopa no se dan por formalizadas.

## 6. Revisión de Opus y corrección de su ejemplo para esta fuente

La consulta a Opus 5.5 con esfuerzo máximo versó sobre el núcleo condicional. Su vía por Prékopa y la comparación de razones coinciden con los apartados 3 y 5. Su objeción a usar Brascamp–Lieb directamente sobre la energía es válida. En el apartado 2 se aplica a $S$, por eso la objeción no afecta a (26). La aplicación directa en el caso gamma de forma 8 daría $72/7$, insuficiente.

Hay una mejora de (25). Escribir $h(x)=a(x)-x$. Para $x\le y$, como $a$ crece y $h$ decrece, $(a(y)-a(x))^2+(h(y)-h(x))^2\le(y-x)^2$. Dos copias dan una resta adicional de $\operatorname{Var}_{\pi_t}h(tm)$ a la derecha de (25). El núcleo algebraico se verifica en «Ciclos.slopeGain».

**Por qué no se puede normalizar la medida inicial y usarla en (25).** Opus sugirió dos masas, una de ellas cero. Esa masa se anula bajo $m^4$ en (24). La siguiente variante evita el problema. A $t=1$ llamar
$$
 F(a)=\int_a^\infty e^{-y} y^2(y^2-a^2)^{5/2}\,dy,\qquad
 d\mu=m^4\,d\sigma=F(32)\delta_1+F(1)\delta_{32}.
$$
Esta elección corresponde a una medida positiva finita $\sigma$ sobre masas estrictamente positivas. La marginal resultante $\pi_1$ tiene pesos iguales. Se tiene $a(1)\le9$ por (26) y su identidad para la media, mientras $a(32)\ge32$. Por tanto $\operatorname{Var}Y\ge23^2/4$ para $Y=E$. Pero $F(1)\ge e^{-1}F(0)$ por traslación y $F(32)\le e^{-16}2^8 F(0)$ extrayendo la mitad de la exponencial. Así $r=F(32)/F(1)\le256e^{-15}<1/128$. La varianza bajo $\mu$ normalizada es $961r/(1+r)^2<8$. Su suma con 8 es menor que 16. El último contraste se verifica en «Ciclos.wrongMass». Se refuta una sustitución de leyes en una clase espectral, sin atribuir esta distribución a la acción de Wilson.

La [mejora a 6,5](MARGEN_65.md) usa además la derivada de la media de masa y la integrabilidad en el borde.
