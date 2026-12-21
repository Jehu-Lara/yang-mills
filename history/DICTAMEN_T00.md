# Yang–Mills puro 4D · ¿Basta la respuesta de la densidad de energía?

20 de diciembre de 2026, México · Cuaderno de revisión matemática · [Etapa anterior](BALANCE.md) · [Fuentes anteriores](FUENTES.md)

**Dictamen.** La reducción a una fuente sobrevive a los intentos de refutación bajo hipótesis explícitas. Se demuestra una contracción al duplicar el tiempo en una teoría límite con el tensor indicado. Queda abierta la contracción con margen fijo al sumar un tiempo físico fijo en el ajuste de Wilson. Los argumentos son manuscritos para contraste independiente. No constituyen una solución de Clay ni una afirmación de prioridad.

## 1. Qué se pudo deducir

| Afirmación | Alcance y documento |
| --- | --- |
| Si la densidad tiene borde positivo $M$, el sector del vacío tiene borde al menos $M/2$. | [Autoauditoría](AUDITORIA_T00.md) de la [prueba con discos analíticos](ENERGIA.md). Requiere localidad, espectro, totalidad e identidad de carga (W). Un escalar libre masivo satura el factor. Sin la identidad de carga se puede ocultar un segundo sector. |
| Para la respuesta no nula de la densidad, $\limsup \mathcal I(2t)/\mathcal I(t)\le 1/256$. | [Prueba y saturación](CONTRACCION_T00.md). Requiere covariancia de Lorentz y conservación del tensor en el límite. A paso fijo la cota tiende a uno. Esta prueba también funciona en teorías sin brecha. |
| En Wilson a malla finita la pérdida neta al mover las dos paredes es $L-R$. | [Prueba por condicionamiento y transporte adjunto](PERDIDA_T00.md). La estimación inferior de $L$ es explícita. La pared opuesta recupera información. El ejemplo binario permite $L=R>0$. |
| Un hueco en el canal $\Box T_{00}$ implica también el hueco del sector con el factor $1/2$. | [Prueba mediante el rotacional, §§1–3](CURL_T00.md). El laplaciano en la prueba suprime la órbita de masa cero. La continuidad espacial y la simetría del tensor recuperan la información sobre las traslaciones. |
| Una cota inferior polinómica de un solo solapamiento con pérdida logarítmica sería suficiente. | [Criterio (P+) y obstrucción, §§4–7](CURL_T00.md). Se prueba la sumabilidad que inicia la iteración. La desigualdad de solapamiento queda sin demostrar. |

El sector aquí es el de una fase de vacío cíclico. Para utilizar los resultados del grupo hace falta cotejar (W) con la identidad de flujo para todas las palabras de campos y las convenciones de Wick como en [CARGA](CARGA.md). Se necesita también la correspondencia del tensor renormalizado con sus representantes reticulares, el paso de las correlaciones a separaciones fijas y la selección de fase. Si se parte de una mezcla, un hueco demostrado en la medida positiva promedio pasa a casi toda componente por desintegración. Para afirmar algo sobre cada componente hacen falta hipótesis adicionales como las de [NOTA](NOTA.md). No se reconstruyó ni ejecutó Lean.

## 2. Cómo se intentó usar la interacción a grandes distancias

En el cálculo de Wilson se transportó el gradiente de la respuesta por una sucesión de enlaces temporales conservando las conjugaciones no abelianas. Se cancelan exactamente las variaciones temporales con coeficientes consecutivos iguales. En la mayorante quedan las diferencias de coeficientes y las caras espaciales. Al optimizar esta mayorante, el coeficiente de $\beta B$ baja de $14$ al límite $7+4\sqrt3\simeq13.9282$ para una tira creciente. El cálculo no permite deducir un margen en unidades físicas. Se dejaron en (7) de [PERDIDA_T00](PERDIDA_T00.md) las correlaciones de Hessianos con su signo para identificar exactamente qué se pierde en la mayorante.

El fallo concreto es que faltan controles relacionados entre el tamaño del gradiente, el de la segunda derivada y la variación procedente de la pared lejana. La mejora de una constante local no establece ninguno de esos tres controles. La [trayectoria adversaria](TRAYECTORIA_ADVERSARIA.md) usa una acción de Wilson no abeliana con $\beta=n^{10}$ en vez del ajuste logarítmico. Bajo la estimación previa de [BLOQUES](BLOQUES.md) y con las aproximaciones y los límites allí indicados da correlaciones de tipo Maxwell para observables construidos. Pone a prueba una deducción universal desde la acción local. No identifica esos observables con el tensor de la construcción de octubre.

## 3. La estimación abierta en un formato que se puede refutar

Mantener fijas las paredes de un toro par y una sola inserción renormalizada con prueba diferenciada. Sea $f_t$ la media condicional en las paredes de la diferencia de dos copias de esa inserción separadas por $h$, trasladadas juntas por $t$. Tomar los límites de los tres momentos a separación fija como en [CURL_T00 §6](CURL_T00.md). Con $t_n=2^nt_0$, bastaría para algún $A>0$ independiente de $n$ que, para todo $n$ tardío,

$$
 \lim\frac{|\mathbb E f_0 f_{t_n}|^2}
            {\mathbb E f_0^2\,\mathbb E f_{t_n}^2}
       \ge \frac{A\,2^{-12n}}{n+1}.
$$

El límite se entiende en la extracción de correlaciones y con denominadores positivos. Para una cota finita basta controlar el límite inferior en ese orden. Es otra elección de prueba para la misma densidad, no una conclusión sobre la señal sin derivar a escala finita. La suma $\sum_n t_n^{12}J(t_n)$ es finita. De ahí arranca la iteración cuadrática si se obtiene la desigualdad. Cambiar el denominador $n+1$ por $(n+1)^{1+\epsilon}$ ya admite una familia de medidas espectrales sin brecha. Maxwell libre viola la desigualdad y ciertas medidas abstractas con brecha también la violan. Su fracaso en Wilson descartaría este criterio suficiente, sin refutar la brecha.

## 4. Contraste público y versiones

* [Clay](https://www.claymath.org/millennium/yang-mills-the-maths-gap/) mantiene abierto el problema. El [índice del grupo](https://github.com/yang-mills-group/YM), el [informe de evaluación del 10 de noviembre, p. 10](https://alexisdpc.github.io/yang-mills/references/assessment-1-2026-11-10.pdf#page=10) y el [repositorio de la segunda entrega, 4 de noviembre](https://github.com/yang-mills-group/OpenAI-YM-20261104) delimitan existencia y brecha. El último indica expresamente que ninguno de los dos comparadores certifica la brecha. La [exposición VI.1](https://mgubi.org/yang-mills-informalization/outline/units/VI-1.html) ayuda a localizar la normalización. No se atribuye (W) en nuestra formulación a esos verificadores.
* [Bros y Epstein](https://arxiv.org/pdf/hep-th/0204118) y [Karateev, §3](https://arxiv.org/pdf/2012.08538#page=20) son antecedentes para la continuación analítica y las medidas del tensor. El antecedente más próximo que localicé para recuperar traslaciones de una derivada es [el anillo quiral, v2 del 17 de diciembre, §7 y apéndice E](https://arxiv.org/pdf/2612.20720v2#page=15). Incluye una corriente adicional y usa supersimetría para controlar elementos de matriz a baja energía. La teoría pura carece de ese argumento. La [ficha de versiones](https://arxiv.org/abs/2612.20720) señala que la v2 amplió la discusión del espectro frente a la v1 del 13.
* [rStation 2, v1 del 1 de diciembre, teorema 4.1](https://rstation.ai/problems/yang_mills/papers/2) es el antecedente de la estimación de esquinas. El umbral de acoplamiento fuerte que anuncia para SU(2) no alcanza el ajuste débil. [rStation 17, v1 del 20 de diciembre](https://rstation.ai/problems/yang_mills/papers/17) propone un contraejemplo a una conjetura sobre cajas libres de lados $d,2,2$ con dos cargas estáticas y Hamiltoniano de Kogut–Susskind. Cambia la valoración de una extrapolación desde una trayectoria corta única en ese problema de frontera. El sector y las paredes difieren de los de la respuesta del vacío.
* La [reducción de SU(2) con dos toros, v4 del 8 de diciembre](https://www.preprints.org/manuscript/202611.1282) pide una desigualdad de funciones de partición a una escala. Es una vía distinta y condicional. [Suzuki v1 del 17](https://arxiv.org/abs/2612.28122v1) y [v2 del 18 de diciembre](https://arxiv.org/abs/2612.28122v2) mantienen en sus resúmenes la hipótesis de singularidades de Dirac y la explicación por corrientes de monopolos. No se identificó allí la estimación de esta respuesta. Se compararon metadatos y resúmenes, sin cotejo línea por línea del cuerpo.
* Se revisaron también declaraciones de solución. El [preprint v2 del 9 de abril](https://www.preprints.org/manuscript/202604.0332) afirma una vía de Epstein–Glaser con postulados propios. En la [serie de Odusanya](https://yangmills.dev/papers/IV), el [primer artículo, pp. 15–16](https://yangmills.dev/papers/yang_mills_mass_gap.pdf#page=16) distingue positividad a volumen finito y un intervalo calculado en una truncación de lazos. Esos enunciados por sí solos no controlan la extracción considerada. No se ha auditado toda la serie ni se concluye que todos sus resultados sean falsos.

Búsqueda selectiva en fuentes oficiales, repositorios, arXiv, preprints y plataformas de propuestas por términos de densidad de energía, brecha, espectro, rotacional, fronteras y transferencia. No localicé una demostración pública verificada de la contracción requerida en la trayectoria física ni una coincidencia documentada de todos estos pasos. Los índices y la disponibilidad de las versiones limitan esa conclusión.

## 5. Reproducción local

[Salida de cinco programas](CONTROL_T00.txt) · [Mezclas espectrales](control_t00.py) · [Anillo y transporte SU(2)](control_paredes.py) · [Rotacional, Gram e iteración](control_curl.py) · [Discos](ensayo_discos.py) · [Bloques](ensayo_bloques.py).

Ejecutar cada archivo con Python 3.12 y NumPy desde esta carpeta. Son controles de álgebra, cuadratura y ejemplos. No simulan el continuo de Wilson ni validan las cotas de análisis funcional. No se ha publicado el expediente.
