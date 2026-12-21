# Reducir la varianza física a tres separaciones euclídeas

[Dictamen](MARGEN_V.md) · [Definición de la ley de masas](MASA_R.md) · [Umbral anterior](MARGEN_65.md) · [Cálculo directo en la acción de Wilson](WILSON_V.md)

## 1. Qué componente tomar

Se supone la representación espectral covariante, positiva, conservada y temperada del [tensor del expediente](CONTRACCION_T00.md), en una fase fija. La medida $\sigma(dm)$ de (24) es localmente finita y de crecimiento polinómico. Se supone no nula su restricción a masas positivas. Eliminar contribuciones del vacío por diferencias. Sea $M$ el ínfimo del soporte de esa restricción. Por ahora se admite $M=0$.

La componente $T_{00}$ a momento espacial cero pierde el canal masivo por conservación. Tomar en cambio **una componente espacial diagonal completa**, por ejemplo $T_{11}$, incluidos tanto el escalar como la parte sin traza. Sea $h>0$ físico fijo. En cada mitad reflejada usar la diferencia temporal de segundo orden de paso $h$ con coeficientes $(1,-2,1)$. La correlación a separación adicional $t>0$ y momento cero, salvo normalización común, es

$$
 Q(t)=\int_{m>0}e^{-tm}m^3(1-e^{-hm})^4\,\sigma(dm). \tag{30}
$$

En efecto, en reposo la forma espectral de $T_{11}$ es $m^4\sigma(dm)$ según la definición de $\rho$ en (2). Un impulso en la dirección 1 produce $T_{00}$ con factor $k^2/m^2$ en amplitud. La medida de órbita aporta $1/(2m)$ por unidad de momento. A momento no nulo el factor en la amplitud de $T_{11}$ corresponde al vector espacial de la fila 1 del impulso, de longitud al cuadrado $1+k_1^2/m^2$. Por isotropía en reposo, el peso es $(m^2+k_1^2)^2/(2E)$ frente a $\sigma$, incluyendo las dos contribuciones de espín. Esta fórmula también da el límite para el término longitudinal sin masa, que en $k=0$ desaparece.

**Precisión de volumen.** En la teoría límite puede definirse la proyección por ventanas espaciales con $|\widehat f_R|^2$ de integral uno concentradas en cero, por ejemplo $f_R(x)=R^{-3/2}f(x/R)$ con prueba suave compacta y normalización de Plancherel. El factor anterior está acotado por $E^3/2$ y la exponencial domina todas las derivadas temporales a $t>0$. Esto justifica el límite por dominación. Las inserciones temporales se pueden regularizar primero dentro del semiespacio. Si se conserva un desplazamiento o prueba temporal positiva fija se añade un factor continuo, no nulo en el borde y regular en cero. Si el tiempo se cuenta desde un plano distinto se ajusta ese desplazamiento. No se intercambia automáticamente la suma sobre todo un toro regulado con la construcción local del continuo.

## 2. La misma condición de 6,5 en dos leyes

Sea $\eta_t$ la ley normalizada de (30) y $\pi_t$ la de (24). Para cualquier $c\in[0,13/2]$ vale

$$
\limsup_{t\to\infty}\operatorname{Var}_{\pi_t}(tm)\le c
\quad\Longleftrightarrow\quad
\limsup_{t\to\infty}\operatorname{Var}_{\eta_t}(tm)\le c . \tag{31}
$$

La implicación desde $\pi_t$ utiliza [MARGEN_65](MARGEN_65.md), que fuerza $M>0$. Para la dirección desde $\eta_t$, se tiene $t^2(\log Q)''=\operatorname{Var}_{\eta_t}(tm)$. Si $M=0$, $-(\log Q)'$ tiende a cero por concentración. Integrar dos veces la cota tardía $(\log Q)''\le(27/4)t^{-2}$ da $Q(t)\ge C t^{-27/4}$. Esto contradice

$$
                 \int_1^\infty t^6 Q(t)\,dt<\infty.
$$

La integrabilidad sigue en masa pequeña de $1-e^{-hm}\le hm$ y $\int_0^\infty t^6 e^{-tm}dt=6!/m^7$. En masa grande se usa el límite inferior 1 del tiempo y el crecimiento polinómico. Éste es el motivo para poner dos diferencias en cada mitad. El exponente 7 supera 6,5.

Con $M>0$ las dos varianzas tienen idéntico límite superior, incluso infinito. En efecto, quitando $e^{-tm}$, el peso de (24) integrado en $E$ es, con $v=t(E-m)$,

$$
 t^{-7/2}m^4\int_0^\infty e^{-v}v^{5/2}(2m+v/t)^{5/2}(m+v/t)^2\,dv .
$$

Multiplicado por $t^{7/2}$ converge localmente de manera uniforme a una constante positiva por $m^{17/2}$. El cociente con el peso de (30) es entonces casi constante en $[M,M+\delta]$, con error que tiende a cero al tomar primero $t$ grande y después $\delta$ pequeño. Fuera, los momentos hasta segundo orden de $tm$ son exponencialmente despreciables tras normalizar, comparando con $[M,M+\delta/2]$. El error al restringir las dos leyes es $o(1)$ absoluto en la varianza, pues las medias crecen a lo sumo linealmente. En la ventana se comparan las varianzas evitando restar momentos grandes, por el ínfimo sobre centros de las desviaciones cuadráticas. Esto demuestra (31) sin densidad de masas, polo ni independencia de subsucesión.

## 3. Un criterio que no requiere extraer autovalores

Basta el control tardío
$$
     D(t)=\frac{Q(t/2)Q(3t/2)}{Q(t)^2}\le2. \tag{32}
$$

Más generalmente basta $\limsup D(t)\le 1+13/8$ usando la desigualdad exacta de coseno hiperbólico que sigue. Para $Y=tm$ y $Y'$ independiente bajo $\eta_t$,

$$
 D(t)=\mathbb E\cosh((Y-Y')/2)
 \ \ge\ 1+\operatorname{Var}_{\eta_t}(Y)/4 .
$$
Aquí se usa $\cosh u\ge1+u^2/2$. También $\sqrt D=\min_a\mathbb E\cosh((Y-a)/2)\ge\cosh(\sqrt{\operatorname{Var}Y}/2)$ por Jensen aplicado a la serie en el cuadrado. El umbral de (32) es deliberadamente sencillo. La primera cota da varianza a lo sumo 4, la segunda permite aún menos. La versión formal usa sólo multiplicatividad y tangente de la exponencial, con el factor $3/16$ en lugar de $1/4$. Por eso **Lean da $16/3$** bajo (32). Las tres versiones dejan margen.

Para interpretar (32) con la transferencia positiva $T$, tomar $Q(n)=\langle F,T^nF\rangle$. Es la cota de coseno cuadrado al menos $1/2$ entre $T^{n/2}F$ y $T^{3n/2}F$ para $t=2n$. Puede usarse $n$ par. No requiere estimar la masa, conocer la energía de vacío antes de normalizar, ni dividir por el cuadrado del paso de malla. La desigualdad homogénea pasa por convergencia de los tres números a separaciones fijas si el límite es no nulo.

## 4. Una vía de transferencia más débil y un fallo lógico

Basta probar que el límite superior del cociente de las tres correlaciones reticulares es a lo sumo 2 **en el orden de límites que define (30)**. Se puede pasar primero a pruebas fijas, después a volumen infinito y fase, después a la ventana de momento cero y finalmente a tiempos largos, de acuerdo con la construcción utilizada. El criterio en momentos cero exactos de todos los toros no basta si esos momentos llevan peso concentrado que desaparece en las pruebas locales. Por ejemplo, añadir a una correlación traslacional en una caja de volumen $V$ el término espacialmente constante $V^{-1/2}e^{-t}$ produce una contribución que desaparece localmente pero crece como $\sqrt V$ en la suma espacial. Éste es un ejemplo de medidas positivas, sin atribuírselo a Wilson.

El criterio de tres separaciones es más exigente que el margen. Si $\sigma(dm)$ es proporcional a $(m-M)^4dm$ cerca de $M>0$, con corte superior, la varianza límite es 5 y $D(t)\to(4/3)^5>2$ por reescalado de la integral. Por eso el fracaso de (32) no refuta 6,5. La equivalencia (31) sí permite trabajar directamente con la varianza de reposo.
