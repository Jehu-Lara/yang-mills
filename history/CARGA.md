# De la identidad euclídea de flujo al conmutador de la carga

[Proposición espectral](ENERGIA.md) · [Balance](BALANCE.md)

## Qué proviene de la fuente y qué se añade

El [informe del 10 de noviembre, teorema 6.1](https://alexisdpc.github.io/yang-mills/references/assessment-1-2026-11-10.pdf#page=8) describe una reconstrucción de Wightman en cada carácter. En [§7.1, ecuación (13), pp. 9–10](https://alexisdpc.github.io/yang-mills/references/assessment-1-2026-11-10.pdf#page=10) figura una identidad de flujo euclídeo alrededor de una inserción. La [exposición de las identidades de Ward](https://mgubi.org/yang-mills-informalization/outline/units/VI-1.html) distingue la normalización local y la acción de simetrías. La ecuación (13) por sí sola no escribe literalmente (W) de ENERGIA en el dominio de operadores no acotados.

A continuación se da una derivación distribucional bajo las condiciones explícitas siguientes. Debe contrastarse con los enunciados completos de reconstrucción y sus convenciones en una auditoría formal. No se atribuye al código una verificación del argumento con discos analíticos.

1. Las funciones de Wightman son temperadas, locales, con espectro en el cono, holomorfas en los tiempos complejos ordenados con cotas polinómicas locales hacia la frontera distribucional. Para tiempos imaginarios estrictamente ordenados dan las funciones euclídeas de las mismas etiquetas con los factores de Wick fijos. La misma correspondencia vale en presencia de cualquier número finito de campos espectadores.
2. La fila de energía es una corriente conservada como campo de Wightman. La derivada euclídea de la etiqueta se continúa a la derivada correspondiente. La etiqueta $T_{00}$ corresponde, salvo constante no nula y término constante, a la densidad hermítica $J$. La conservación en Wightman también se obtiene por unicidad analítica si la divergencia se anula en el abierto de tiempos euclídeos distintos.
3. La identidad de flujo vale en cada fase para todo producto de campos en puntos distintos y para la componente de traslación temporal, con normalización no nula común. Se permite restar un múltiplo de la identidad a la densidad.

## 1. Aislar una inserción sin imponer campos a tiempo nítido

Fijar una de las inserciones $A$ en el origen por invariancia bajo traslaciones. Esto equivale a trabajar en variables de diferencias para distribuciones invariantes, no a restringir una distribución general a un punto. Dejar los demás campos, en su orden, a izquierda y derecha del par $J,A$. Dar a los tiempos espectadores partes imaginarias estrictamente ordenadas, separadas del tiempo cero, en el orden de Wightman. Con la convención $U(t)=e^{itH}$, se usa $t=-i\tau$, con $\tau$ decreciente de izquierda a derecha. Suavizar en las posiciones espaciales de los espectadores. 

Tomar $\rho(\mathbf x)$ compacta, igual a uno en una bola alrededor de cero. En los dos órdenes del par integrar la inserción $J(z,\mathbf x)$ contra $\rho$. Llamar $G_>(z)$ a la función cuando $J$ precede a $A$, holomorfa para $\Im z<0$ suficientemente pequeño en módulo, y $G_<(z)$ a la del orden inverso para $\Im z>0$. No se evalúan ambos campos en tiempo real coincidente.

Por conservación, $\partial_z G_\gtrless$ se expresa mediante las componentes espaciales de la corriente integradas contra $\nabla\rho$. Su soporte espacial está en una corona alejada del origen. En un intervalo real $|t|<r$ menor que el radio interior, los valores frontera de esas derivadas coinciden por localidad del par. Para justificarlo con espectadores complejos, emparejar primero en $t$ con una prueba de ese intervalo y en la corona con funciones espaciales. La diferencia es holomorfa en los tiempos espectadores de los dos lados, con frontera nula en tiempos reales por localidad. La unicidad por la arista de la cuña con la función cero da la igualdad también con los espectadores complejos. La existencia de esa frontera parcial se puede ver en variables de diferencias consecutivas por la representación de Fourier en los conos, tomando el valor frontera de la diferencia central como distribución y dejando las demás separadas del borde. Equivale a usar la cota polinómica de semiplano, uniforme sobre compactos de tiempos espectadores interiores, y después el valor frontera conjunto para las pruebas.

De aquí las dos derivadas se pegan a una sola función cerca del intervalo. Una primitiva local común muestra que $G_>$ y $G_<$ difieren en sus prolongaciones por una constante $K$ independiente de $t$ en él. En particular no se introdujo un término de contacto de tiempo cero. Una delta en ese salto tendría derivada no nula. En tiempos reales el salto es la distribución del conmutador espacialmente integrado.

## 2. Calcular la constante

Elegir de momento tiempos espectadores puramente imaginarios. Aplicar (13) con corte $\rho(\mathbf x)\eta_\epsilon(\tau)$ donde $\eta_\epsilon$ vale uno cerca de cero y tiende a la indicadora de una pequeña franja simétrica, con tapas en $\pm\epsilon$. Primero aproximar las tapas por funciones suaves, dejando $\epsilon>0$ fijo menor que todas las separaciones temporales de los espectadores con el cero. La contribución temporal es la integral espacial de $T_{00}$ en la tapa superior menos la de la inferior. El término lateral tiende a cero con $\epsilon$ porque sólo se integra sobre la corona, en un compacto de configuraciones sin colisiones. Al hacer $\epsilon\downarrow0$ las tapas dan, salvo el factor de Wick fijo, el salto $K$ de las primitivas.

El otro lado es la derivada temporal de la inserción $A$ con los demás puntos fijos. Se interpreta por traslación en diferencias antes de anclar el origen. El factor entre derivadas real e imaginaria es no nulo y universal. Por unicidad holomorfa desde el abierto totalmente real de tiempos imaginarios ordenados, la igualdad continúa en los tiempos espectadores complejos. Para evitar evaluar la constante como límite con parámetros se puede expresarla como el salto integrado contra una prueba temporal de integral uno en el intervalo de localidad. Así tiene directamente el valor frontera distribucional en los espectadores.

Volver a las coordenadas originales y tomar valores frontera. En cualquier producto con campos espectadores a ambos lados queda, en el sentido débil,

$$
 \int d^3x\,[J(t,\mathbf x),A(y)]=c_1\,\partial_{y^0} A(y),\qquad c_1\ne0.
$$

El corte se elige igual a uno en la región causal relevante. Para cualquier intervalo temporal compacto se puede aumentar su radio, y trasladar el centro espacial al de $A$. La elección del corte fuera de esa región no cambia el resultado por localidad. Toda la argumentación se refiere a emparejamientos de distribuciones de Wightman.

## 3. Palabras y filtrado

Para una palabra $B$ de soporte compacto, expandir el conmutador en la suma de inserciones individuales, con los otros campos como espectadores. Un mismo corte suficientemente grande funciona para la palabra en cada intervalo temporal compacto. La suma de las derivadas es la derivada de la traslación temporal conjunta, que equivale a $i[H,B]$ en los emparejamientos. La constante de (W) incorpora el signo y el factor de Wick. La conclusión espectral sólo usa que sea distinta de cero.

Finalmente trasladar la palabra $C$ del lado derecho y emparejar con una prueba de Schwartz de la traslación conjunta. El soporte causal requerido para la integral espacial depende de $B$, no de $C$. Por temperancia se obtiene la identidad con $\chi(H,\mathbf P)C\Omega$ usada en [ENERGIA §2](ENERGIA.md). Si se trabaja únicamente con el flujo euclídeo sin las propiedades de continuación y localidad enumeradas al principio, se mantiene (W) como hipótesis separada.

**Puntos que requieren revisión independiente.** En especial, verificar los valores frontera parciales con campos espectadores, la identificación de la componente temporal con la densidad hermítica, y que la clase de palabras de la construcción cubra los productos usados aquí. La deducción espectral de ENERGIA se puede revisar de manera independiente suponiendo directamente (W).
