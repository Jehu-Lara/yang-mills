# Yang–Mills 4D · Cancelaciones colectivas, fronteras y un canal local

**20 de diciembre de 2026, Ciudad de México.** Expediente de trabajo para revisión matemática. [Estudio previo](REVISION.md) · [Resultados de los programas](CONTROL_BLOQUES.txt)

**Conclusión.** No obtuve la contracción común a tiempos físicos arbitrariamente grandes. El trabajo reduce la pregunta bajo hipótesis explícitas y permite probar una contracción de alcance restringido en el régimen de acoplamiento débil. También da un mecanismo que destruye una extrapolación al variar la separación. Las deducciones de esta ronda son manuscritos. No han sido certificadas por Lean, por árbitros ni por terceros.

## La pregunta que queda

Con $W_a$ una inserción renormalizada de densidad de energía local, perturbar la medida de Wilson en una mitad temporal por la diferencia entre dos posiciones de $W_a$. Observar la respuesta cuadrática $\mathcal I(v)$ en las dos fronteras, separando la inserción de su reflejo un tiempo adicional $v$. La prueba que falta es

$$
 \mathcal I(v+b)\le q\,\mathcal I(v),\qquad 0<q<1
$$

para un incremento físico fijo $b$ y posiciones arbitrariamente tardías que aproximen la misma teoría. El [enunciado con sus cuantificadores](PRUEBA_WILSON.md) identifica la respuesta con una segunda diferencia de autocorrelaciones. No se puede usar la energía integrada sobre todo el espacio, porque aniquila al vacío después de centrar.

### Por qué esta observación podría bastar

[ENERGIA](ENERGIA.md) propone una reducción en una fase de Wightman. Si la densidad local genera las traslaciones por conmutadores y su medida de vacío tiene brecha $M$, entonces todo el sector del vacío tiene brecha al menos $M/2$. La prueba construye discos analíticos explícitos en dos componentes del momento y usa localidad para excluir transferencia cercana a cero. No presupone que una sola inserción sea cíclica. El ejemplo libre masivo explica el factor dos.

[CARGA](CARGA.md) desarrolla por separado la derivación del conmutador desde una identidad de flujo euclídeo. El [informe de evaluación, ecuación 13](https://alexisdpc.github.io/yang-mills/references/assessment-1-2026-11-10.pdf#page=10) aporta la normalización del flujo. La traducción al conmutador en presencia de productos de campos no figura literalmente en esa ecuación. He escrito el argumento con las condiciones analíticas necesarias. Para usarlo como resultado de la construcción concreta hace falta revisar el paso a valores frontera y los dominios. El teorema de ENERGIA admite revisión independiente suponiendo directamente la identidad de carga.

### Qué se consiguió directamente en Wilson

[BLOQUES](BLOQUES.md) combina la identidad de Bianchi, integración por partes en cada enlace, la proyección sobre formas exactas y caminos de transporte con una jerarquía de cubos. Para pruebas de curvatura con tres diferencias espaciales y bloques de lado $n$, la estimación propuesta del error respecto a una ley gaussiana es de orden

$$
 n^3(1+\log n)/\sqrt\beta+1/n.
$$

[ESCALAS](ESCALAS.md) da las consecuencias. Para cualquier colección finita fija de estos perfiles y un conjunto finito fijo de separaciones en unidades del bloque se obtiene una contracción común en la ventana donde el error tiende a cero. Al dejar crecer el conjunto de separaciones el cociente gaussiano tiende a uno. Para cualquier margen elegido se puede encontrar una separación y después reguladores de Wilson que lo rompan. El mismo análisis da como cota **superior** de la brecha reticular en secciones suficientemente grandes $C(1+\log\beta)^{1/3}\beta^{-1/6}$, con una segunda derivación más débil de orden $\beta^{-1/8}$ que evita las transferencias con dos índices externos.

La escala probada se contrae físicamente y las inserciones varían con el corte. El resultado no demuestra ausencia de brecha física ni prueba la estimación requerida para $T_{00}$. Los primeros puntos a revisar son el control de caminos compartidos bajo derivación, la cuenta de aristas que cruzan escalas y el paso de la ley característica al mismo par de palabras reflejadas al cambiar la distancia.

### Una ruta adicional

[DIAGONAL](DIAGONAL.md) obtiene $\sinh(E/2)\ge|\sin(p_i/2)|$ en unidades de red bajo positividad de reflexión axial y diagonal en la misma ley de volumen infinito. Da contracción uniforme fuera de una región de impulso pequeño. La pared opuesta en el toro periódico impide asumir directamente la segunda positividad. En el continuo relativista el cono espectral ya da una cota fuera del origen. El comportamiento a momento bajo permanece sin determinar.

## Qué intenté refutar

| Inferencia | Resultado |
|---|---|
| Un solo operador local basta por positividad | Falsa sin una propiedad adicional. Una teoría producto puede ocultar un sector sin brecha. ENERGIA exige que el operador implemente las traslaciones de todos los campos. |
| El borde de la densidad coincide con el de todo el espacio | El campo libre masivo permite un borde de dos partículas para el tensor y de una para el campo. |
| Conservación y Ward dan por sí solas la contracción estricta | Maxwell libre conserva esas propiedades. Incluso la segunda diferencia temporal de la inserción deja colas de potencia. |
| Basta observar una contracción fuerte en varios bloques cercanos | El caso de Maxwell y la aproximación en BLOQUES permiten cocientes que después se acercan a uno. |
| Se pueden usar ambas reflexiones en el toro cúbico sin hipótesis adicionales | La reflexión diagonal desplaza la segunda pared. No queda justificada por el argumento de la reflexión axial. |
| Una cota superior de la brecha en unidades de red que tiende a cero refuta Clay | Dividir por el paso temporal en el ajuste de octubre destruye esa conclusión. |

## Antecedentes contrastados de nuevo

El [Clay Mathematics Institute](https://www.claymath.org/millennium/yang-mills-the-maths-gap/) mantiene el problema abierto. Volví a consultar el [grupo de evaluación](https://github.com/yang-mills-group/YM), el [comité del KITP](https://www.kitp.ucsb.edu/statement-by-the-yangmills-working-group), [rStation](https://rstation.ai/problems/yang_mills/papers), [aiXiv para el continuo](https://aixiv.online/problems/yang-mills-existence-and-mass-gap) y [aiXiv más allá del acoplamiento fuerte](https://aixiv.online/problems/mass-gap-for-lattice-yang-mills-theory-beyond-strong-coupling). Las 19 fichas de rStation y las versiones históricas están en [REVISION](REVISION.md). No se afirma haber leído todas las páginas de todos los manuscritos.

| Fuente y localizador | Coincidencia y diferencia relevante |
|---|---|
| [Bros y Epstein, 2002, §§2–3](https://arxiv.org/pdf/hep-th/0204118) | Analiticidad en tubos y propagación de lagunas de soporte. El cálculo con la región asimétrica de ENERGIA se expone por separado. No se ha establecido si puede extraerse como corolario de resultados anteriores más generales. |
| [Anillo quiral, arXiv 2612.20720v2, 17 de diciembre, §7](https://arxiv.org/pdf/2612.20720v2#page=15) | Ya explota la acción local del tensor sobre traslaciones para controlar todo el sector del vacío. Usa estimaciones de energía baja de una combinación de derivadas, supercorrientes y supersimetría. No he transferido esas estimaciones a Yang–Mills puro. |
| [Mengara, PDF fechado el 14 de diciembre, teorema 219, p. 194](https://www.alphaxiv.org/abs/2610.yang-mills-mass-gap-problem.pdf#page=194) | Su criterio de una función suma medidas de una familia densa con pesos $2^{-k}$. La observación propuesta aquí es una única densidad espacialmente localizada. La [proposición 89, p. 68](https://www.alphaxiv.org/abs/2610.yang-mills-mass-gap-problem.pdf#page=68) deduce una cota superior suponiendo convergencia y supervivencia de una excitación. BLOQUES trabaja a corte finito. |
| [Criterio de un cubo v7, 4 de noviembre](https://hexagonmath.org/pdf/2610.00341v7#page=84) · [Preprints v4, 8 de diciembre](https://www.preprints.org/manuscript/202611.1282/v4) | Hay propuestas previas de control local promediado y un examen de la aproximación gaussiana de las interacciones efectivas. El portal devolvió v4 y no pude obtener allí la v5 para contrastarla. |
| [Bootstrap reticular, JHEP 2025, §3](https://doi.org/10.1007/JHEP03(2025)099) · [QED escalar 3D, Hexagon v2, observación 12.5 y §14](https://hexagonmath.org/pdf/2611.00321v2#page=64) | La positividad diagonal es anterior. La segunda fuente advierte sobre la geometría de la pared opuesta y desarrolla una solución en otro modelo. |
| [Chatterjee, energía libre](https://arxiv.org/abs/1602.01222) · [Límites gaussianos con Higgs](https://arxiv.org/abs/2603.24555) | El control de la energía libre y la aparición de leyes gaussianas tienen antecedentes. Aquí se controla una clase de pruebas de curvatura de Wilson sin Higgs. |
| [Exposición de la construcción, parte VI](https://mgubi.org/yang-mills-informalization/outline/units/VI-1.html) · [Notas técnicas](https://alexisdpc.github.io/yang-mills/technical.html) | Permiten contrastar la normalización de la traslación y la separación entre reconstrucción, fases y estimaciones espectrales. |

Las búsquedas por autor, dominio y términos técnicos no encontraron una certificación pública de la contracción física ni una referencia idéntica a las dos deducciones principales. Esto no demuestra prioridad. No hay evaluación externa nueva de estos manuscritos.

## Qué verifican los programas

* [ensayo_discos.py](ensayo_discos.py) verifica exactamente con racionales los cuatro puntos de cruce y los coeficientes para los discos de ENERGIA, incluyendo $a/M=0.499$. No verifica el teorema de prolongación.
* [ensayo_bloques.py](ensayo_bloques.py) contrasta las variaciones de productos SU(2) cerca de identidad, la descomposición en Fourier, los recuentos diádicos, los rectángulos en un ejemplo binario y un perfil de Maxwell reescalado. Son controles de signos y potencias, sin estimación de masas físicas de Wilson.
* [ensayo_diagonal.py](ensayo_diagonal.py) comprueba el borde de la dispersión libre en mil momentos y el desplazamiento de la pared en cinco toros pares.

Los resultados, junto con la repetición de los seis controles previos, figuran en [CONTROL_BLOQUES.txt](CONTROL_BLOQUES.txt). Se trabajó con fuentes públicas y programas locales.
