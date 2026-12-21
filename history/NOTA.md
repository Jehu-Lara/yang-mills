# Yang–Mills 4D · Criterio de brecha mediante traslaciones en tiempo acotado

**Nota de contraste · 20 de diciembre de 2026, México**  
[Fuentes, versiones y auditoría de SU(N)](FUENTES.md) · [Controles reproducibles](controles.py)

**Resultado de la revisión.** La primera estimación infrarroja que propongo buscar es la positividad de las matrices (1) para la jerarquía mixta de Wilson. Puede formularse antes de elegir fase y sin calcular la proyección sobre el vacío. Pruebo la implicación matemática bajo las hipótesis indicadas y localizo dónde se encuentran varias de ellas. **La positividad de (1) para Yang–Mills queda abierta.** La reformulación es espectral y no se reivindica prioridad.

## 1. El dato que falta

Fijemos un grupo, una escala física, una extracción de volumen y su jerarquía mixta. Sea $W$ una palabra finita de campos físicos con puntos distintos en tiempo euclídeo estrictamente positivo. La reflexión $\theta$ incluye el adjunto, la conjugación y la transformación de los índices. Escribamos

$$
C_W(t)=S_{\rm mix}((\theta W)\,\tau_t W)
       =\langle w,e^{-tH_{\rm mix}}w\rangle .
$$

Aquí $\tau_t$ traslada **toda** la palabra en dirección temporal. La segunda igualdad es la identificación de Osterwalder–Schrader (OS) que se requiere. No hay que identificar $w$ con una inserción puntual a tiempo real. También se admiten representantes suavizados si se justifican las mismas hipótesis.

Fijemos $h>0$, $U>0$ y un candidato $m>0$ común para todas las palabras. Sea $q=e^{-mh}$. Para toda lista finita $u_i\in(0,U)$ pedimos

$$
\boxed{\quad M_{ij}=q C_W(u_i+u_j)
 -(1+q)C_W(u_i+u_j+h)+C_W(u_i+u_j+2h),
 \qquad M\succeq0 .\quad} \tag{1}
$$

Se puede restringir $u_i$ a racionales en la unidad elegida. El signo significa que $c^*Mc\ge0$ para **todo** vector complejo $c$. Se pueden usar tiempos menores que $2U+2h$ para las traslaciones adicionales, sin imponer un máximo a la extensión interna de $W$. No se reducen el número de palabras ni el tamaño de las matrices. El precio de acotar el tiempo es exigir control de combinaciones que pueden tener cancelaciones muy precisas.

### Prueba de la equivalencia por palabra

Sea $\mu_W$ la medida espectral positiva y finita de $w$. Con $x=e^{-hE}$ se obtiene

$$
c^*Mc=\int_{[0,\infty)}
\left|\sum_i c_i e^{-u_i E}\right|^2
(1-x)(q-x)\,d\mu_W(E). \tag{2}
$$

El factor se anula en $E=0,m$, es negativo en $(0,m)$ y positivo en $(m,\infty)$. La ausencia de peso en el intervalo abierto implica (1). Toda constante añadida a $C_W$ desaparece, incluso si procede de distintos valores medios en distintas fases.

Para la vuelta, el span de $E\mapsto e^{-uE}$ con $u$ racional en $(0,U)$ es denso en $L^2(\mu_W)$. Si $f$ es ortogonal a esas funciones, la medida $\overline f\,d\mu_W$ es finita por Cauchy–Schwarz. Su transformada de Laplace es holomorfa en $\Re z>0$ por dominación en compactos y se anula en un conjunto con punto de acumulación interior. Es idénticamente cero. Al tomar $z\downarrow0$ se obtiene también el momento constante. La imagen de esa medida bajo $E\mapsto e^{-hE}$ anula todos los monomios en $[0,1]$ y por aproximación polinómica es cero. La aplicación es inyectiva con inversa medible en su imagen, luego $f=0$ casi en todas partes.

El multiplicador de (2) es acotado. La positividad se extiende por densidad y se aplica a la indicadora de $(0,m)$. Su integral sería estrictamente negativa si el intervalo tuviera masa. Por tanto $\mu_W((0,m))=0$. Si los $w$ generan un subespacio denso, la proyección espectral correspondiente es cero por continuidad. Basta también que lo generen junto con el núcleo. La prueba no exige que el borde sea un autovalor.

**Qué se gana.** Para un solo vector arbitrario la desigualdad de tres tiempos puede ocultar un modo ligero. Permitir todas las combinaciones de traslaciones de esa misma palabra lo impide. Basta tratar las palabras generadoras por separado. La dificultad de una cota uniforme sigue presente y no hay garantía de estabilidad a ruido.

## 2. De la mezcla a cada fase, sin identificar sus vacíos

Supóngase que para cada palabra admisible y $t\ge0$ se cumplen las siguientes condiciones.

1. En la mezcla y en cada fase $\xi$ hay una representación OS con Hamiltoniano no negativo y $C_{\xi,W}(t)=\langle w_\xi,e^{-tH_\xi}w_\xi\rangle$.
2. Las correlaciones son continuas en $\xi$ para cada configuración separada y $C_W(t)=\int C_{\xi,W}(t)\,d\nu(\xi)$, con $\nu$ de soporte pleno en el espacio compacto de fases.
3. Los vectores de estas palabras son totales en cada espacio OS que se quiere cubrir, o generan junto con el núcleo un espacio que contiene el sector físico relevante. Para pasar al espacio de Wightman basta una isometría hacia OS que entrelace las traslaciones temporales unitarias, y por tanto el cálculo espectral.

**Conclusión.** Si se demuestra (1) en la mezcla para todas las palabras con un mismo $m$, cada fase cubierta, incluida la seleccionada, excluye $(0,m)$.

**Demostración.** Para una palabra fija, sea $\rho_\xi$ la imagen de su medida espectral por $x=e^{-hE}$ y $\rho$ la de la mezcla. Los momentos de orden $k\ge0$ son $C_{\xi,W}(kh)$ y $C_W(kh)$. Por tanto para cada polinomio $p$, la función $\xi\mapsto\int p\,d\rho_\xi$ es continua y su media vale $\int p\,d\rho$. La masa total $C_{\xi,W}(0)$ está uniformemente acotada por continuidad y compacidad. La aproximación uniforme extiende ambas propiedades a cualquier función continua de $x$.

Elijamos $f(x)=(x-q)_+(1-x)$. Es no negativa y estrictamente positiva precisamente en $(q,1)$. Por la primera parte, $\int f\,d\rho=0$. La función continua no negativa $\xi\mapsto\int f\,d\rho_\xi$ tiene media cero. Si fuera positiva en algún punto lo sería en un abierto de medida positiva. Se anula en **cada** fase. Así se excluye $(0,m)$ para cada palabra y luego por totalidad para el sector indicado. No se pasó el signo de una matriz promediada directamente a sus componentes. Tampoco hizo falta desintegrar los espacios de Hilbert ni intersectar conjuntos de medida uno.

El argumento sólo usa momentos a tiempos grandes para la deducción abstracta desde el soporte ya obtenido. El dato cuantitativo de (1) se pide en una ventana acotada. Las conclusiones permiten vacíos degenerados y fases distintas. Si falta continuidad, una fase de medida cero podría tener otro espectro. Si sólo se usa la traza, la conclusión se restringe a su subespacio generado.

**Localización.** El [enunciado público de la jerarquía](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/ChallengeSpec.lean#L117-L139) y [su demostración en el puente](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/HierarchyBridge.lean#L79-L112) incluyen soporte pleno, continuidad por carácter y promedio para puntos separados. El [informe, pp. 7–9, 26–27 y 33–34](https://alexisdpc.github.io/yang-mills/references/assessment-1-2026-11-10.pdf#page=33) describe el espacio OS y la isometría. La densidad de palabras de Wightman por sí sola no identifica una familia particular de aproximantes OS. No he formalizado esa correspondencia para (1).

## 3. De las inserciones reticulares a una prueba concreta

Para fijar las posiciones de una palabra puntual, aproximar cada correlación de (1) por pruebas suaves de masa uno con soporte compacto fuera de las diagonales. Para cada matriz basta un número finito de pruebas. En cada entrada se usan los mismos campos y la reflexión correcta. La [construcción de representantes](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/docs/examples/OctoberChain.lean#L170-L188) elige los representantes a partir de las etiquetas, antes de evaluar las pruebas.

Para una combinación $c$ fija, sea $Q_{N,p,\eta}$ la parte real de la combinación de momentos reticulares correspondiente a $c^*Mc$, con radio de suavizado $\eta$, resolución $N$ y volumen etiquetado por $p$. Una condición suficiente, con $p_k$ de la extracción aceptada, es

$$
\liminf_{\eta\downarrow0}\liminf_{k\to\infty}
\liminf_{N\to\infty} Q_{N,p_k,\eta}\ \ge 0. \tag{3}
$$

Primero se eligen volúmenes aptos para todos los soportes. El límite interior es el continuo a volumen fijo. El siguiente da momentos de la mezcla. La suavidad fuera de las diagonales permite retirar $\eta$ al final. Esto evita postular convergencia puntual de inserciones desnudas o confundir una traza térmica en un toro finito con un elemento de matriz del vacío. No se afirma positividad de $Q$ a resolución finita. Se admitirían errores inferiores que desaparecieran en este mismo orden para cada prueba fija.

### Qué error de estimación se puede tolerar

Definir $D_W(s)=C_W(s)-C_W(s+h)$ y las matrices $A_{ij}=D_W(u_i+u_j)$, $B_{ij}=D_W(u_i+u_j+h)$. La representación OS da $0\preceq B\preceq A$ porque los respectivos pesos son $x(1-x)$ y $1-x$. En esta notación (1) pide $B\preceq qA$.

Si un argumento multiescala sólo da $c^*Mc\ge-\varepsilon\,c^*Ac$ para todas las pruebas, con **un mismo** $0\le\varepsilon<1-q$, todavía se concluye una brecha de al menos $-h^{-1}\log(q+\varepsilon)>0$. Basta sustituir $q$ por $q+\varepsilon$ en (2). Pueden sumarse defectos relativos si todos se comparan con esta misma forma final y su suma es menor que $1-q$. La comparación con formas de otras escalas requiere su propia justificación.

Un error absoluto fijo por dirección normalizada no ofrece esa garantía. Por ejemplo, para una única energía positiva $E$ arbitrariamente pequeña, $A=1-e^{-hE}$ y $B=e^{-hE}A$ sobre el vector unitario. El defecto $B-qA$ tiende a cero mientras $B/A$ tiende a uno. En una prueba finita se puede calcular el supremo de $c^*Bc/c^*Ac$ sobre $c^*Ac>0$. Un cociente mayor que $q$ descarta la tasa propuesta. Una cota estricta común menor que uno para todas las pruebas sí bastaría.

### Un vector de norma positiva

En la fase elegida, $\Theta$ es la traza del tensor de energía e impulso centrada con la media de esa fase. La [ley aceptada de corta distancia](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/checks/AcceptanceSpec.lean#L129-L136) y la [identificación de la traza](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/docs/examples/LeadingTrace-20261028.lean#L58-L99) dan, con $A=3\dim(\mathfrak g)/\pi^4>0$,

$$
K_2(r e_0)\sim A\,r^{-8}\log^{-2}(1/r).
$$

Para la inserción en tiempo $r/2$ la norma OS al cuadrado es $K_2(r e_0)>0$ para $r$ suficientemente pequeño. Más aún, $K_2(2r e_0)/K_2(r e_0)\to 1/256$. La diferencia entre la norma y la autocorrelación trasladada en $r$ es estrictamente positiva. Es la integral de $1-e^{-rE}$, de modo que sobrevive peso a energía positiva. Por continuidad fuera de coincidencias, persiste al sustituir el punto por una función suave real no negativa de masa uno en una bola suficientemente pequeña del semiespacio positivo. La media de la inserción se anula en esa fase.

Para la misma palabra puntual la diferencia es no negativa en todas las fases por el semigrupo y positiva en la elegida. Continuidad y soporte pleno hacen que sea positiva también en la mezcla. La [convergencia reticular de la traza](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/docs/examples/LeadingTrace-20261028.lean#L102-L159) accede a esta última diferencia por pruebas separadas. Es un nexo entre momentos reticulares y visibilidad de un sector. No prueba convergencia de vectores entre espacios distintos ni que la traza genere todos los estados.

### Por qué el ultravioleta puede dar un falso positivo

Para la misma palabra, manteniendo $h>0$ y una lista finita de **distintos** $\lambda_i>0$, tomar $u_i=\lambda_i r$. En la fase elegida, multiplicar (1) por $r^8\log^2(1/r)$ y tomar $r\downarrow0$. Los términos desplazados en $h$ y $2h$ desaparecen por suavidad. Queda

$$
q A\,[(1+\lambda_i+\lambda_j)^{-8}]_{ij}.
$$

Es definida positiva para cualquier $m$ finito. Es la matriz de Gram de las exponenciales $e^{-\lambda_i s}$ independientes con peso $q A\,s^7 e^{-s}/7!$ en $s>0$. En consecuencia, **cada lista finita fija de este tipo aprueba cualquier masa candidata si se toma $r$ suficientemente pequeño**. El umbral puede depender de la lista y de la masa. Es una consecuencia de la ley ultravioleta de la traza seleccionada, sin información de brecha. Justifica buscar una estimación para todas las matrices.

## 4. Cómo intentar refutar una tasa

Con $q=1/2$ y $z=e^{-hE/4}$, tómense dos átomos en $z=1/2$ y $15/16$ con pesos $1-10^{-12}$ y $10^{-12}$. Para $u=h/4,3h/4$ ambas diagonales de (1) son positivas. La combinación $z^3-z/4$ cancela el modo pesado y deja el ligero con signo negativo. El determinante es negativo incluso si se añade una masa arbitraria en energía cero.

[El programa](controles.py) verifica este ejemplo con fracciones exactas, el caso positivo y las objeciones algebraicas del [contraste de fuentes](FUENTES.md). Se ejecuta con `python controles.py` y la biblioteca estándar. Con datos reales haría falta encerrar los errores de cada momento y del paso al límite. Una forma estrictamente negativa así certificada descartaría **esa tasa para esa jerarquía mixta**. Por sí sola no descartaría una tasa menor ni identificaría la fase responsable.

**Balance.** El obstáculo cuantitativo es (3) para todas las palabras y combinaciones con el mismo $m>0$. Antes de presentar una prueba formal habría que enlazar los vectores OS generadores con la reconstrucción concreta y sus traslaciones. No se obtuvo una nueva cota infrarroja para la medida de Wilson.
