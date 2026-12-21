# Yang–Mills 4D · Revisión de la desigualdad uniforme

**20 de diciembre de 2026, Ciudad de México** · Documentación local, sin publicación.  
[Influencia en Wilson a acoplamiento débil](INFLUENCIA.md) · [Cota directa a acoplamiento fuerte](FRONTERAS.md) · [Dos posiciones de una banda](COCIENTE.md) · [Primer fallo posible](CRUCE.md) · [Prueba en toros finitos](TOROS.md) · [Transferencia al continuo](DISPERSION.md) · [Nota anterior](NOTA.md) · [Expediente anterior](FUENTES.md) · [Registro de ejecución](COMPROBACION.txt)

## Dictamen y orden de lectura

El [Clay Mathematics Institute](https://www.claymath.org/millennium/yang-mills-the-maths-gap/) sigue clasificando el problema como abierto. El [enunciado, p. 6](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) se refiere a la teoría cuántica no trivial de cada grupo compacto simple. **No obtuve la estimación uniforme al retirar el corte.** El avance de esta revisión es identificar una condición cuantitativa más localizada y demostrar sus consecuencias. Se conserva la distinción entre cálculo propio, documentación pública y certificación independiente.

### Los tres resultados que más cambian el trabajo

* [INFLUENCIA](INFLUENCIA.md) calcula el límite de una influencia media de un enlace remuestreado en equilibrio para la propia medida de Wilson cuando $\beta\to\infty$. La suma sobre los vecinos supera uno en toda dimensión positiva del grupo y tiende a $2.67625$ en SU(2). Queda descartada una forma concreta de contracción local incluso después de promediar. El cálculo sólo requiere controlar un entorno de once caras. No decide el espectro.
* [FRONTERAS](FRONTERAS.md) demuestra una cota directa de la norma de transferencia para $18\tanh\beta<1$, y también para $\beta<1/9$ en SU(2) fundamental. Se aplica a todos los lados espaciales de al menos cuatro sitios. Con $\beta\le0.05$ en general o $\beta\le0.10$ en SU(2) fundamental, la tasa por paso es al menos $\operatorname{arcosh}(22/13)>1.1176$. El acoplamiento fuerte tiene precedentes y existen intervalos más amplios en la literatura. En la construcción de octubre $\beta$ crece sin límite.
* [COCIENTE](COCIENTE.md) demuestra que basta comparar dos posiciones de una banda a distancias que crecen. Admite selección de subsucesiones y trata aparte las palabras que sólo ven energía cero. Sería mi primera opción de investigación. Un modelo con brecha física uniforme rompe **ambas** pruebas basadas en particiones, debido a la cantidad de estados que suman. El cociente de una observación local evita ese coste. La estimación común para Wilson sigue pendiente.

### Otras rutas y verificación de la construcción

1. [TOROS §3](TOROS.md) da una cota incondicional del defecto de Wilson en los intervalos fuertes anteriores mediante comparación local e integración en el acoplamiento.
2. **Resultado condicional de tamaño finito.** Se derivan dos criterios en 4D. Por ejemplo, si el logaritmo $D_3=3\log Z(s,3s,3s,3s)-\log Z(3s,3s,3s,3s)$ no supera $0.11$ en una caja con $s\ge128$, se obtiene una tasa de más de $0.03/s$ en unidades de red para todas las secciones con lados al menos $3s$. Si se mantiene $as\le \ell$ uniformemente, hay una tasa física común. Los argumentos por pureza y alargamiento de cajas tienen antecedentes. Las constantes de la variante se verifican de forma separada.
3. **Punto preciso de refutación.** [CRUCE](CRUCE.md) convierte un primer fallo en la coincidencia de un defecto próximo a $0.0593998819$ y una diferencia de plaquetas de signo y magnitud determinados. Si se la excluye en todas las trayectorias indicadas se obtiene la tasa física $0.69/s_0$. No se probó esa exclusión. Las identidades abstractas son compatibles con un fallo y se da un modelo que lo realiza.
4. **Ruta independiente de la unicidad del vacío.** [DISPERSION](DISPERSION.md) emplea la razón de tres particiones para concentrar la energía térmica. Prueba una cota de las transiciones peligrosas entre excitados mediante correlaciones de palabras separadas. Esta vía puede tratar una mezcla y evita imponer un único estado de energía cero. Su condición exponencial sigue abierta en el régimen físico.
5. **Qué cambió respecto a la nota anterior.** Se localizaron en el código de octubre los generadores OS, la densidad de su span, su traslación y las transformaciones de las inserciones reticulares. La prueba usa estos enunciados, la convergencia a prueba fija y momentos de orden superior. El razonamiento sobre bandas y límites es una prueba escrita sujeta a revisión, sin una compilación Lean de esta cadena.

## Búsqueda de trabajos previos

Se buscaron resultados sobre la construcción, el espectro completo, la medida de Wilson, las matrices de momentos, las razones de particiones, la dispersión térmica, la propagación entre escalas, las desigualdades de correlación y los criterios locales. Se contrastaron fichas de arXiv con los repositorios de autores, el comité, Preprints, Hexagon, aiXiv y rStation. Las coincidencias de título, manuscrito y código no se cuentan como confirmaciones independientes. La revisión es selectiva. No es posible garantizar que se hayan localizado todas las páginas o versiones ni atribuir prioridad a estas derivaciones.

### Fuentes que cambian la comparación

| Fuente | Qué cambia |
|---|---|
| [Comité del KITP](https://www.kitp.ucsb.edu/statement-by-the-yangmills-working-group) y [evaluación de octubre](https://alexisdpc.github.io/yang-mills/references/assessment-1-2026-11-10.pdf) | Existencia según el criterio del grupo, estado mixto y reconstrucciones. La entrega de noviembre expone controles perturbativos adicionales. Ninguno de esos dictámenes acredita la brecha. |
| [Una fase o varias, 29 de noviembre](https://aixiv.online/abs/2611.03404) | Los autores comunican equivalencias en Lean entre unicidad de fase y agrupamiento de la mezcla. La pregunta sigue abierta. La exclusión de un intervalo positivo no elimina por sí sola otros vacíos. |
| [Grover, 5 de noviembre](https://arxiv.org/abs/2611.07400v1), [rStation 4, 2 de diciembre](https://rstation.ai/problems/yang_mills/papers/4), [Hexagon 2612.03348v1, 17 de diciembre](https://hexagonmath.org/pdf/2612.03348v1#page=7) | Los cocientes de particiones, la mejora al elevar potencias, las secciones rectangulares y el alargamiento por pasos pequeños tienen precedentes. Se revisaron en particular la recurrencia de pureza total y los lemas 3.1 a 3.5 del argumento tridimensional. El documento TOROS explica el cálculo de cuatro dimensiones y la comparación de condiciones. |
| [Hexagon del cubo, 4 de noviembre](https://hexagonmath.org/pdf/2610.00341v7), [Preprints v4, 8 de diciembre](https://www.preprints.org/manuscript/202611.1282/v4), [4Y-M, documentación v5](https://github.com/anaxia-research/4Y-M/blob/42c4c49c88bb668e69090d92db3cae737062948e/README.md) | La conexión a toros simétricos y los presupuestos de incremento entre escalas ya están planteados. Preprints mostraba v4. El README v5 se actualizó el 21 a las 01:27 UTC, todavía 20 en Ciudad de México. No se obtuvo el manuscrito v5 de Preprints. No se comparan umbrales de defectos con geometrías o normalizaciones distintas como si fueran la misma cantidad. |
| [Da Silva Junior, 16 de diciembre, aiXiv 2612.06467](https://aixiv.online/abs/2612.06467) | La ficha informa una cota del defecto de duplicación para SU(2) hasta $\beta=0.6246$ en su convención y en tamaños grandes. Supera el intervalo de la prueba elemental aquí ofrecida. El [original en Zenodo](https://zenodo.org/records/25303933) no fue accesible desde la consulta y no reproduje el certificado. No es una cota al continuo. |
| [SU(3), 15 de diciembre](https://aixiv.online/abs/2612.05090) y [formalización a corte fijo del 8](https://aixiv.online/abs/2612.03135) | La primera ficha informa una extensión pequeña del intervalo con estimaciones analíticas previas. La segunda documenta una formalización reticular. Revisar la normalización de cada acoplamiento. |
| [Obstrucción de Griffiths en SU(3)](https://hexagonmath.org/pdf/2612.04204v1#page=1) | El manuscrito comunica signos negativos de ciertos lazos y derivadas a volumen finito. Desaconseja postular monotonicidad general. No decide el signo de la diferencia concreta entre dos medias de plaqueta. |
| [Singularidades y espectro, 10 de diciembre](https://aixiv.online/abs/2612.03475) | Alternativa por función generatriz de sondas densas que tampoco proporciona por sí sola el radio necesario para Wilson 4D. |
| [Odusanya, teorema de volumen finito](https://yangmills.dev/papers/yang_mills_mass_gap.pdf#page=1) | Positividad y compacidad de la transferencia finita dan separación a parámetros fijos. Se necesitan constantes simultáneas. |
| [Frasca, 14 de diciembre](https://arxiv.org/abs/2612.22572v1) y [revisión del 19](https://rstation.ai/problems/yang_mills/papers/16) | Una expansión en polos del propagador en una clase de soluciones no identifica el espectro completo de los observables físicos. |
| [Registro de AIRR, v2](https://airr.science/papers/ARR-2026-46C3FRWKDN91YBNR/) | El autor registra una retractación del argumento anterior y separa identidades algebraicas de la coercividad ausente. Se excluyó v1 como prueba. |

También se comprobaron los índices de [aiXiv para el continuo](https://aixiv.online/problems/yang-mills-existence-and-mass-gap), [más allá del acoplamiento fuerte](https://aixiv.online/problems/mass-gap-for-lattice-yang-mills-theory-beyond-strong-coupling), [acoplamiento fuerte](https://aixiv.online/problems/mass-gap-of-lattice-yang-mills-theory-at-strong-coupling), [math.observer](https://math.observer/problems/yang-mills-existence-and-mass-gap/) y [Cairn](https://cairn-commons.com/problems/yang-mills-mass-gap). Pueden estar retrasados respecto a las fichas individuales. aiXiv y arXiv son servicios diferentes. El acceso a [Preprints 202604.0332](https://www.preprints.org/manuscript/202604.0332) falló, por lo que no se valoró su prueba.

### Seis repositorios contrastados por revisión de Git

| Repositorio | Fecha UTC y revisión | Alcance de la lectura |
|---|---|---|
| [anaxia-research/4Y-M](https://github.com/anaxia-research/4Y-M/tree/42c4c49c88bb668e69090d92db3cae737062948e) | 2026-12-21 · 42c4c49c8 | Anuncia v5. El README y su sección de alcance delimitan las pruebas formales. |
| [yang-mills-group/YM](https://github.com/yang-mills-group/YM/tree/319ecd5274241200b27bb5b143a59133fd670ea6) | 2026-11-25 · 319ecd527 | Mantiene el dictamen de existencia de octubre y la brecha abierta. |
| [yang-mills-group/submissions](https://github.com/yang-mills-group/submissions/tree/923ac56b962c3981c9068f0b47ef47eb6ae3e9d7) | 2026-11-25 · 923ac56b9 | Recepción y resúmenes de revisión. |
| [yang-mills-group/OpenAI-YM-20261104](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317) | 2026-11-24 · c1bb5a556 | El propio README excluye que los dos controles demuestren la brecha. |
| [ethanwsussman/Yang--Mills-LLM-experiment](https://github.com/ethanwsussman/Yang--Mills-LLM-experiment/tree/3932084a9b82fc79466b4a2faad9ec032b637445) | 2026-11-21 · 3932084a9 | Trabajo en curso de Alpöge y Sussman, con reservas explícitas de los autores. |
| [scottnarmstrong/yang-mills-informalization](https://github.com/scottnarmstrong/yang-mills-informalization/tree/86d5be312abafa24eef6d92c90ed0e7599a17c0c) | 2026-11-17 · 86d5be312 | Exposición de la construcción de octubre. |

Se examinaron declaraciones concretas del primer repositorio de evaluación YM y sus fuentes de octubre, documentadas en [DISPERSION §4](DISPERSION.md) y [FUENTES §1](FUENTES.md). Los demás repositorios se consultaron por estado y documentación. El [resumen de noviembre](https://github.com/yang-mills-group/submissions/blob/923ac56b962c3981c9068f0b47ef47eb6ae3e9d7/docs/assessments/november-4-assessment.pdf) ya se leyó en la revisión anterior.

### Comprobación de versiones en arXiv

La fecha se toma del historial de envío de la versión, que puede preceder al mes del identificador. Se contrastaron fichas y resúmenes. La auditoría de ecuaciones de SU(N) y de los criterios de transferencia se conserva en [FUENTES](FUENTES.md).

| Referencia | Fecha de versión | Relevancia |
|---|---|---|
| [2007.06422v2](https://arxiv.org/abs/2007.06422v2) | 20 Oct 2020 | Espectro numérico de glueballs SU(3). Selección finita de canales. |
| [1602.01222v6](https://arxiv.org/abs/1602.01222v6) | 29 Apr 2016 | Energía libre de U(N). El término de volumen se cancela en los cocientes estudiados. |
| [2006.16229v5](https://arxiv.org/abs/2006.16229v5) | 26 Mar 2021 | Simetría de centro y confinamiento bajo hipótesis. Mantener la dirección de la implicación. |
| [2406.16881v2](https://arxiv.org/abs/2406.16881v2) | 30 Jun 2024 | La brecha figura en la ruta hacia el confinamiento. Véase también la crítica de rStation 1. |
| [2201.03487v2](https://arxiv.org/abs/2201.03487v2) | 15 Apr 2024 | Dinámica estocástica en tres dimensiones con Higgs. |
| [2608.10133v2](https://arxiv.org/abs/2608.10133v2) | 22 Aug 2026 | Laplaciano de configuraciones en tres dimensiones. |
| [2606.19362v1](https://arxiv.org/abs/2606.19362v1) | 9 Jun 2026 | Afirmación de SU(N). Se mantienen las objeciones localizadas en FUENTES.md, §3. |
| [2611.11534v1](https://arxiv.org/abs/2611.11534v1) | 8 Nov 2026 | Transferencia física, supervivencia y truncación. §51 sigue siendo condicional. |
| [2611.39042v1](https://arxiv.org/abs/2611.39042v1) | 28 Nov 2026 | Cotas anisótropas. No autorizan llevar todos los acoplamientos a infinito. |
| [2612.00849v1](https://arxiv.org/abs/2612.00849v1) | 1 Dec 2026 | Flujo torcido, número de sitios compactos fijo. No hay límite de descompactificación uniforme aquí. |
| [2612.06189v1](https://arxiv.org/abs/2612.06189v1) | 3 Dec 2026 | Propuesta de renormalización tensorial. Quedan por controlar errores de truncación. |
| [2612.28122v1](https://arxiv.org/abs/2612.28122v1) | 17 Dec 2026 | Revisión de corrientes de monopolos y singularidades. No establece la estimación sobre todas las palabras. |
| [2612.20720v2](https://arxiv.org/abs/2612.20720v2) | 17 Dec 2026 | Teoría supersimétrica, versión 2. Diferente contenido de campos. |
| [2612.00046v1](https://arxiv.org/abs/2612.00046v1) | 27 Nov 2026 | Criterios para formular la pregunta de Clay. |
| [2611.07400v1](https://arxiv.org/abs/2611.07400v1) | 5 Nov 2026 | Antecedente directo de las razones de pureza en dimensión superior. |
| [2204.12737v1](https://arxiv.org/abs/2204.12737v1) | 27 Apr 2022 | Régimen fuerte y dinámica estocástica. Comparar normalizaciones de β. |
| [2605.02156v3](https://arxiv.org/abs/2605.02156v3) | 2 Jul 2026 | Retirado por la administración de arXiv. Excluido de la prueba. |
| [2603.15770v1](https://arxiv.org/abs/2603.15770v1) | 16 Mar 2026 | Formalización del campo bosónico libre. |

### Los 19 trabajos visibles del índice de rStation

[Índice consultado](https://rstation.ai/problems/yang_mills/papers). Se abrieron las 19 fichas individuales para clasificar lo anunciado. No se reprodujeron sus cálculos ni se les atribuye revisión humana. La etiqueta «todo acoplamiento» del número 19 se limita a un sitio espacial.

| Ficha | Fecha UTC y versión | Tema y alcance |
|---|---|---|
| [1](https://rstation.ai/problems/yang_mills/papers/1) | 30 Nov 2026, v1 | Estrategia con brecha como hipótesis para confinamiento. |
| [2](https://rstation.ai/problems/yang_mills/papers/2) | 01 Dec 2026, v1 | Curvatura de Bakry–Émery y pureza en acoplamiento fuerte. |
| [3](https://rstation.ai/problems/yang_mills/papers/3) | 01 Dec 2026, v1 | Hamiltoniano de Kogut–Susskind a acoplamiento fuerte. |
| [4](https://rstation.ai/problems/yang_mills/papers/4) | 02 Dec 2026, v1 | Recurrencia de pureza total, secciones rectangulares y condiciones para el recíproco. Se examinaron en detalle los lemas 4.1–4.5. |
| [5](https://rstation.ai/problems/yang_mills/papers/5) | 02 Dec 2026, v1 | Tubos planos como obstáculo a la extensión anisótropa sin restricciones. |
| [6](https://rstation.ai/problems/yang_mills/papers/6) | 03 Dec 2026, v1 | Flujo torcido SU(2) para números finitos de sitios compactos. |
| [7](https://rstation.ai/problems/yang_mills/papers/7) | 03 Dec 2026, v1 | Hamiltoniano de modos cero y enlace condicional al continuo. |
| [8](https://rstation.ai/problems/yang_mills/papers/8) | 04 Dec 2026, v1 | SU(3) torcido, umbral perturbativo. |
| [9](https://rstation.ai/problems/yang_mills/papers/9) | 04 Dec 2026, v1 | Anchura de un tubo abierto y tasa de decaimiento. |
| [10](https://rstation.ai/problems/yang_mills/papers/10) | 04 Dec 2026, v1 | Estimación de Dobrushin para acciones modificadas. |
| [11](https://rstation.ai/problems/yang_mills/papers/11) | 05 Dec 2026, v1 | Hessiano y mejora del rango fuerte en SU(2). |
| [12](https://rstation.ai/problems/yang_mills/papers/12) | 05 Dec 2026, v1 | Cargas estáticas y bandas del Hamiltoniano. |
| [13](https://rstation.ai/problems/yang_mills/papers/13) | 15 Dec 2026, v1 | Efectos de borde en tubos abiertos SU(2). |
| [14](https://rstation.ai/problems/yang_mills/papers/14) | 16 Dec 2026, v1 | Añadir una plaqueta puede cambiar la brecha en un tubo. |
| [15](https://rstation.ai/problems/yang_mills/papers/15) | 17 Dec 2026, v1 | Medida térmica de Krylov y obstrucción en frecuencia cero. |
| [16](https://rstation.ai/problems/yang_mills/papers/16) | 19 Dec 2026, v1 | Revisión de polos de gluones. Comparar con Frasca. |
| [17](https://rstation.ai/problems/yang_mills/papers/17) | 20 Dec 2026, v1 | Pared libre y cuerda entre cargas estáticas. |
| [18](https://rstation.ai/problems/yang_mills/papers/18) | 20 Dec 2026, v1 | Cuerda estática en toros pares. El sector importa. |
| [19](https://rstation.ai/problems/yang_mills/papers/19) | 20 Dec 2026, v1 | Todo acoplamiento en un toro de un sitio. Falta uniformidad en el número de sitios. |

## Pruebas propias y posibilidad de error

* [verificar_toros.py](verificar_toros.py) usa racionales y cotas de restos para verificar las constantes del criterio, el margen de duplicación, el primer cruce y la cota de acoplamiento fuerte. No prueba las desigualdades funcionales.
* [pruebas_termicas.py](pruebas_termicas.py) ensaya 2,400 espectros y 400 matrices complejas, además de contraejemplos. Son pruebas numéricas reproducibles con NumPy. No son muestras de la teoría de Wilson.
* [contraejemplo_anillos.py](contraejemplo_anillos.py) usa el modelo separable de CRUCE y localiza tres primeros fallos. Su dinámica no es de calibre.
* [controles.py](controles.py) conserva los ensayos de la primera nota.
* [verificar_fronteras.py](verificar_fronteras.py) enumera los vecinos en un toro 4D, comprueba el exponente con racionales y contrasta nueve identidades de frontera en una medida auxiliar de grupo binario en 2D. El ensayo inicial con doble precisión sufrió cancelación. La versión final usa sumas de enteros y fracciones exactas en esa comprobación. También prueba cocientes y un ejemplo con brecha donde las dos condiciones globales fallan.
* [verificar_influencia.py](verificar_influencia.py) verifica una cota racional y contrasta el límite gaussiano con 100 000 muestras para cada uno de tres acoplamientos en un entorno plano fijo de SU(2). Se muestrean las condicionales locales y se evalúan normalizadores por cuadratura. No se simula la medida completa. La justificación para exteriores aleatorios depende de la demostración en INFLUENCIA.

**Refutaciones que sí prosperaron.** Un vacío separado no evita diferencias de energía pequeñas entre excitados a temperatura finita. Una varianza térmica que sólo decrece como una potencia tampoco impone una tasa común. En el ejemplo binario de energías $1/j$ para $j\le L$, los términos con $L/2\le j\le L$ aportan orden $1/L$ a la suma de varianzas. La cota superior es del mismo orden porque $(L/j)^2 e^{-L/j}$ está acotado. La razón de tres particiones tiene el mismo orden por el producto explícito del programa. Cada sonda de índice fijo sigue viendo $1/j$ y el ínfimo es cero. Finalmente el modelo de anillos impide sustituir (O) por mera positividad y simetría.

**Control pendiente decisivo.** Obtener un margen común en (R) de COCIENTE para una familia total de inserciones renormalizadas con peso fuera de cero. Otras condiciones suficientes son descartar (O) en la franja de CRUCE o demostrar (V) de DISPERSION para la extracción de Wilson. Una refutación de estas últimas condiciones en una familia no descarta la brecha de la teoría. Se requiere revisión independiente de las nuevas derivaciones antes de citarlas como resultados establecidos.
