# ¿Basta comparar dos posiciones de una banda?

[La prueba con fronteras](FRONTERAS.md) · [Criterios de partición](TOROS.md) · [Pruebas de control](verificar_fronteras.py)

**Sí, con un margen común y posiciones que se alejen de la frontera.** Esta formulación de la brecha usa sólo productos de dos palabras, tolera degeneración del vacío y no pide una cota uniforme de las constantes de renormalización. Es una equivalencia espectral. La parte difícil es establecer el margen a partir de la dinámica.

## 1. Un solo cociente por palabra y regulador

Fijar una palabra suavizada $W$, su banda de anchura $w$, el hueco inicial $t>0$ hasta la banda reflejada, un desplazamiento $h>0$ y un incremento $b>0$ comunes en unidades físicas. El hueco inicial puede depender de la palabra. Emplear los redondeos de [DISPERSION §2](DISPERSION.md). Sea $C_a(v)$ la autocorrelación periódica con hueco $t+v$ y

$$
 Y_a(v)=C_a(v)-2C_a(v+h_a)+C_a(v+2h_a).
$$

El volumen $L$ se deja implícito. En una malla con dos mitades iguales, si la banda se sitúa a distancia $(t+v)/2$ de la primera frontera y cabe en la mitad junto con su desplazamiento $h_a$, esta es la norma cuadrada de la media condicional de $W-\tau_{h_a}W$ dadas ambas fronteras. Elegir incrementos pares en sitios cuando se necesite para desplazar simultáneamente la palabra y su reflejo. En general se usa la traza. Exactamente,

$$
 Y_a(v)=\sum_{ij}w_{ij}(1-e^{-h_a\omega_{ij}})^2 e^{-v\omega_{ij}}\ge0.
$$

Por Hölder su logaritmo es convexo en todo el intervalo interior donde las separaciones son positivas. Vale también para diferencias de energía negativas. Si se anula en un punto interior, todos los pesos con $\omega\ne0$ se anulan y es idénticamente cero. De lo contrario el cociente adelantado $Y_a(v+b_a)/Y_a(v)$ **crece en sentido amplio** con $v$.

**Prueba suficiente a volumen finito.** Buscar un $q<1$ común, $q>0$, y para cada palabra posiciones $v$ arbitrariamente grandes con

$$
                 Y_a(v+b_a)\le q Y_a(v). \tag{R}
$$

Los volúmenes y cortes de esas posiciones deben aproximar la jerarquía elegida en todos los huecos fijos de una sucesión numerable, por ejemplo $v=kb$, $k\ge0$, con sus dos corrimientos. En particular basta encontrar, para cada palabra, una sucesión de volúmenes de la extracción, posiciones $v_L\to\infty$ y, para cada volumen, cortes arbitrariamente finos con (R) en las posiciones redondeadas. Todas las palabras deben tener la misma jerarquía límite. No se exige el mismo $v_L$ entre palabras.

En efecto, para cada $k$ fijo, eventualmente $kb_a\le v$ y por convexidad

$$
 Y_a((k+1)b_a)\le qY_a(kb_a).
$$

Pasar a los límites **sólo en estos argumentos fijos** da $Y(kb)\le q^k Y(0)$. En el continuo $Y(kb)$ integra $e^{-kbE}(1-e^{-hE})^2$ contra la medida espectral de la palabra. El factor es positivo para toda energía positiva. Por la prueba de Laplace se excluye $(0,-\log(q)/b)$. La totalidad y el paso a las fases se tratan en la [nota anterior](NOTA.md). No se ha intercambiado un límite de volumen y un cociente de números pequeños.

## 2. Recíproco y excepción que importa

Si hay brecha $m>0$, entonces $Y(v+b)\le e^{-mb}Y(v)$ para todo $v\ge0$ en el límite. Escoger cualquier $e^{-mb}<q<1$. Si $Y(0)>0$, a cada $v$ fijo la desigualdad con $q$ tiene margen estrictamente positivo. Para $v=jb$ elegir por diagonal volúmenes crecientes y después cortes suficientemente finos que la preserven. Se pueden imponer a la vez las primeras $j$ condiciones de convergencia a huecos fijos. Por tanto (R) es necesaria con margen relajado para palabras con peso positivo fuera de cero, en el sentido existencial de las posiciones explicado arriba. **No se deduce que las posiciones sean proporcionales al volumen.**

Si $Y(0)=0$ en el límite, la palabra no ve excitaciones positivas. Su cociente a corte finito puede tender a uno. Por ejemplo $C_d(v)=1+d^{-1}e^{-v/d}$ da $Y_d(v+b)/Y_d(v)=e^{-b/d}$ aunque $C_d\to1$. La condición equivalente es permitir la alternativa $Y(0)=0$ o (R). El primer caso se determina con tres autocorrelaciones a tiempos fijos. Para la implicación suficiente se puede imponer (R) a todas las palabras si se consigue.

Este criterio también corrige una posible lectura errónea de la masa efectiva. A un tiempo fijo la pendiente descendente discreta sólo acota por arriba el borde visible. Una cota inferior común a esas pendientes en posiciones **arbitrariamente tardías** termina acotando el borde por abajo, gracias a la monotonía y a la convergencia en los argumentos fijos.

## 3. Por qué conservar esta vía junto a las particiones

En el [modelo de anillos](CRUCE.md) tomar $\beta=(\log d)/2$, $a=1/d$, $d>1$. La energía física elemental es

$$
 E_d=d\log\frac{d+1}{d-1}>2,\qquad E_d\longrightarrow2 .
$$

En una sección espacial cúbica de lado físico entero $L$ hay $K=(Ld)^3$ anillos temporales independientes. La transferencia normalizada tiene $K$ factores binarios y un factor de rango uno. Su brecha es uniforme. Para cualquier ancho físico fijo $s_0$, $D_3(s_0d)$ crece como una constante positiva por $d^3$ puesto que $\tanh(\beta)^{s_0d}\to e^{-2s_0}>0$. Por otra parte con $r=e^{-LE_d}$ y $0<b<L$ compatible con la malla,

$$
 1+V_{a,L}=\left(1+\frac{2r(\cosh(bE_d)-1)}{(1+r)^2}\right)^K\longrightarrow\infty
$$

a cada $L$ fijo. Fallan tanto el criterio de dos toros como el de la dispersión térmica a pesar de la brecha uniforme.

En cambio, para el espín de un anillo temporal, a separación física $x$,

$$
 C_d(x)=\frac{e^{-E_dx}+e^{-E_d(L-x)}}{1+e^{-E_d L}}.
$$

En el orden de límites indicado se obtiene $e^{-2x}$. Para $v_L$ cercano a $L/4$, con $t,h,b$ fijos, el cociente de (R) tiende a $e^{-2b}$. La multitud de grados de libertad independientes que hacía divergir ambas pruebas globales ha desaparecido de esta observación. La afirmación de brecha de este ejemplo se sigue del espectro producto completo. El espín único es sólo un testigo. No se afirma que el modelo tenga la estructura relativista de Yang–Mills.

**Estado de la investigación.** Por (F) se controla el espectro en el régimen fuerte. A lo largo del ajuste físico no se obtuvo (R) para la familia total. Una cota del tipo (R) en la medida real evita el supremo sobre vecinos que falla en SU(2), el coste de toda la entropía del volumen y el cálculo del proyector del vacío. Todavía hace falta una estimación uniforme de la variación al mover las inserciones.
