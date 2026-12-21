# Auditoría adversarial del paso de la densidad de energía al sector del vacío

[Dictamen](DICTAMEN_T00.md) · [Argumento auditado](ENERGIA.md) · [Carga](CARGA.md)

## Veredicto y cuantificadores

No encontré una contradicción en la proposición abstracta $m_J/2\le m_H\le m_J$ con la hipótesis de carga (W). Hay una distinción entre el enunciado abstracto, la justificación de la carga a partir de datos euclídeos y una estimación positiva de $m_J$. Esta auditoría no demuestra la tercera afirmación. Ninguna de las tres ha sido compilada por mí en Lean.

Para el campo que realmente se pretende usar, la [exposición técnica de la construcción, VI.1.7–9](https://mgubi.org/yang-mills-informalization/outline/units/VI-1.html) especifica el tensor $J'$ promediado para la acción de rotaciones, su divergencia y la normalización de las traslaciones, además de la compatibilidad con los boosts. La cláusula de ensamblaje VI.1.9 es condicional en los datos de entrada. No basta escoger cualquier combinación diagonal de plaquetas. El [informe de evaluación, teorema 6.1 y §7.1](https://alexisdpc.github.io/yang-mills/references/assessment-1-2026-11-10.pdf#page=8) da la reconstrucción y el flujo euclídeo. El paso a (W) sigue siendo una deducción escrita.

## 1. Intento de introducir estados que el tensor no ve

En un producto de dos teorías, usar sólo el tensor de la primera da una medida espectral que puede tener brecha aunque la segunda tenga estados arbitrariamente ligeros. Al tomar $B$ de la segunda, el lado del conmutador es cero y el de la derivada temporal no tiene por qué serlo. Falla (W). En cambio la suma de ambos tensores tiene, una vez centrada, la suma de sus medidas de vacío. La positividad impide borrar la segunda contribución.

En un escalar libre masivo, $T_{00}$ cuadrático crea pares. El elemento de matriz de creación es proporcional, salvo convención de signo y factores no nulos, a $m^2-E_pE_q-\mathbf p\cdot\mathbf q$. Para $\mathbf q=-\mathbf p$ se anula. Para $\mathbf q=\mathbf p\ne0$ vale $-2|\mathbf p|^2$ y también es no nulo en un abierto cercano. El borde detectado es $2m$, aunque el campo elemental crea masa $m$. La constante $1/2$ es óptima bajo las hipótesis del enunciado. Integrar la densidad en todo el espacio antes de observarla destruiría el experimento.

El argumento sólo alcanza el espacio generado por las palabras del vacío. Añadir una representación disjunta con estados ligeros y sin vectores cíclicos del vacío rompe la hipótesis de totalidad. Si se trabaja con fases, se debe tomar una fase o demostrar positividad y desintegración como en [NOTA §2](NOTA.md). No se presupone que la teoría mixta tenga un solo vacío.

## 2. Revisión de los dos soportes y de la arista

Se fijan $B,C$ suavizados con soporte compacto. Para proyectar el estado entrante se integra la traslación conjunta de $C$ contra la inversa de Fourier de una función $\chi$ suave compacta en momento. Para calcular el soporte de cada ordenamiento no hay que atribuir a $B$ una norma de operador acotado.

* En el primero, emparejar $J$ con una prueba cuya transformada selecciona energías menores que $M$. Por positividad del dos puntos el vector que toca el vacío es cero. Cada traslación del producto que queda, antes del filtrado en $C$, tiene entonces emparejamiento cero.
* En el segundo, introducir las dos traslaciones a ambos lados de $J$ en las distribuciones de Wightman. Con $\widehat D(q)=\int e^{iqx}D(x)dx$ los momentos satisfacen $q=p-k$, con $p$ de la prueba del estado entrante y $k$ en el cono futuro. Para $p^0+|\mathbf p\cdot e|\le a$ se tiene $q^0+|\mathbf q\cdot e|\le a$. El signo opuesto de $k$ habría arruinado el argumento. Su origen es la fase $e^{i(k-p)x}$ en ese orden.

Filtrar $C$ no agranda la región donde $[J(x),B]$ puede ser no nulo. Filtrar $B$ en lugar de $C$ con una ventana compacta de momento sí podría agrandarla. La separación en pasado y futuro del conmutador se hace con una función de tiempo suave. Se permite que ambas partes tengan soporte en conos trasladados. La multiplicación de la transformada por una exponencial entera debida al traslado no afecta a la prolongación local en el borde. Los productos en los tubos no se identifican con valores puntuales de distribuciones sobre el eje real.

## 3. Segunda demostración del cociente de los discos

Es posible suprimir el parámetro $\lambda$ del argumento anterior. Para $\lambda=1$, los dos factores $(1\pm\sin\theta)^N$ sólo se anulan donde $\sin(2\theta)$ ya se anula. En cada arco abierto ambos tienen el mismo signo estricto que se necesitaba. El borde sigue en los tubos salvo los cuatro puntos reales, y la forma de acercarse a esos puntos no influye porque el pegado proporciona abiertos complejos. Elegir $\lambda<1$ también funciona.

Con $x=(1+\sin\theta)/2$, su ley es beta $(1/2,1/2)$. Dividir las fórmulas integrales de los valores $B,A$ del borde da

$$
 \frac BA=1-\frac12
 \frac{\int_0^1 x^{N-1/2}(1-x)^{1/2}\,dx}
      {\int_0^1 x^{N+1/2}(1-x)^{1/2}\,dx}
 =\frac{N-1}{2N+1}.
$$

Para cada $a<M/2$ basta $N>(M+a)/(M-2a)$. La condición de paso por cero se degrada justamente en el extremo que el caso libre masivo impide mejorar.

**Posible error de varias variables.** No basta con que el borde del disco esté en la región de holomorfía. En [ENERGIA §3](ENERGIA.md) la deformación lleva desde el disco constante al buscado sin perder el borde. Para cada desplazamiento complejo $h$ pequeño de parte imaginaria futura estricta, la función pegada en el centro y la integral de borde son holomorfas en un entorno del segmento real del parámetro de deformación. El entorno de la primera puede depender de $h$. Esto basta para el principio de identidad de una variable. La bola de $h$ para la integral de borde sí es común por compacidad. Repetir por el tubo pasado pega los dos valores en una bola de cuatro variables. No se extrapola una identidad sólo probada en una sección bidimensional. Es una adaptación del método de tubos, cuyo contexto puede consultarse en [Bros y Epstein](https://arxiv.org/pdf/hep-th/0204118). Este control no demuestra que la prolongación sea nueva.

## 4. Punto más delicado de la carga. Una forma de controlar los valores frontera parciales

Escribir las distribuciones de Wightman ordenadas en variables de diferencias consecutivas. Para cada orden, sus transformadas están soportadas en el producto de conos futuros de los momentos parciales. La variable central corresponde a la diferencia entre $J$ y el campo individual $A$. Dejar los demás intervalos imaginarios en un compacto interior de sus semirrectas de orden. La transformada en todos los momentos parciales queda multiplicada por los factores $e^{-\eta_j p_j^0}$ de esos intervalos. Si el intervalo central tiende a cero, emparejar su coordenada real con una prueba suave compacta, y suavizar las posiciones espaciales. El factor de la prueba central proporciona disminución rápida en la energía central. En las demás variables las exponenciales dominan cualquier crecimiento polinómico en la vecindad del cono. Si se mantiene el tiempo de $A$ fijo por traslación y varía el de $J$, la frecuencia conjugada de la prueba es una diferencia entre el momento central y un vecino. Se usa

$$
 1+|p_c^0|\le(1+|p_c^0-p_j^0|)(1+|p_j^0|)
$$

y el factor extra se absorbe con la exponencial del vecino. En el extremo de una palabra, el vecino ausente tiene momento cero. Esto da dominación para cualquier seminorma finita requerida por la distribución, uniformemente en compactos de tiempos espectadores interiores. Rigurosamente se extienden los multiplicadores desde una vecindad del cono con cortes suaves, por ejemplo igual a uno si $p^0\ge\sqrt{1+|\mathbf p|^2}-2$ y cero si $p^0\le\sqrt{1+|\mathbf p|^2}-3$. Se permite derivar un número fijo de veces en los tiempos espectadores.

Al llevar también los espectadores al borde, se empareja en todos los tiempos reales restantes. El cambio entre las diferencias consecutivas y las posiciones relativas a $A$ es lineal invertible. La transformada conjunta de las pruebas es de Schwartz. Los factores de amortiguación con los cortes anteriores convergen sobre las pruebas en los seminormas requeridos, y no se necesita mantener una separación mínima cuando se toma este segundo límite distribucional. Esto justifica identificar la frontera parcial con la conjunta para la diferencia de los dos órdenes después de probar en la variable central. El uso de localidad está restringido a la corona espacial de [CARGA §1](CARGA.md).

En los cortes euclídeos se contrae la tapa temporal manteniendo antes las inserciones espectadoras a tiempos imaginarios distintos. El salto integrado en una corona exterior tiene derivada cero cerca del tiempo de la inserción. No se descarta un contacto por una evaluación informal en tiempo cero. La constante del salto la fija la ecuación de flujo. La hipótesis que se debe cotejar en la aplicación es que la correspondencia de etiquetas y de derivadas valga para todas las palabras espectadoras y los órdenes empleados, incluidas las componentes de la corriente con sus factores de Wick.

## 5. Mejoras y límites

El cono espectral y la covariancia del tensor dan una mejora sobre la prueba espacial original. Con una prueba de integral espacial no nula, el borde que ve la densidad es el mismo que sin suavizar aunque la transformada espacial tenga ceros alejados del origen. La prueba usa órbitas completas y se encuentra en [CONTRACCION_T00 §5](CONTRACCION_T00.md). Si se retira esa hipótesis de tensor, sigue siendo segura la restricción espacial del expediente inicial.

No he encontrado una evasión de la conclusión abstracta que satisfaga a la vez (W), localidad, el soporte espectral, temperancia y totalidad. Lo anterior es una autoauditoría. El [ejemplo de mejora del tensor en la teoría sin masa](CONTRACCION_T00.md) refuta un paso distinto, el de deducir una brecha de la carga y la covariancia sin una desigualdad infrarroja adicional.
