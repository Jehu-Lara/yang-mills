# Auditoría puntual de un transporte publicado como preprint

[Dictamen](MARGEN_V.md) · [Pruebas algebraicas](Reposo.lean)

Se cotejó [Faizal y Shabir, arXiv:2606.19362v1, 9 de junio de 2026](https://arxiv.org/abs/2606.19362), PDF de 593 páginas, SHA-256 0648f30f67719a6c83976f1da53131fc6f9a9ddc9ba1c406345f5ed959b32939. El PDF contiene numeraciones repetidas. Los localizadores siguientes son páginas del archivo, contando desde uno. Se revisó visualmente la 131 y se contrastó la extracción del apéndice. Esto no constituye un dictamen integral sobre el artículo.

## 1. Qué falla en el cuerpo de la prueba

En [pp. 130–131, teorema 11.1](https://arxiv.org/pdf/2606.19362#page=130), (11.1) y (11.3) dan $T_{k+1}\ge\Pi T_k\Pi-R$ con $0\le R$, $\|R\|\le\epsilon$. En (11.5) se emplea, en el complemento del vacío, la desigualdad superior con $+\epsilon$. No se deduce de la inferior. Comprobé los signos en la página impresa 129. La objeción es al paso tal como está escrito. El apéndice añade una premisa más fuerte que se examina abajo.

**Ejemplo dentro de operadores de Wilson.** En la familia anisótropa de SU(2), poner el acoplamiento espacial inverso $s=0$, sección finita como en [WILSON_SOLAPAMIENTO](WILSON_SOLAPAMIENTO.md) y $B>0$ temporal. El vacío es la constante y las transferencias con distintos $B$ se diagonalizan sobre la misma base de redes de espines. El multiplicador de espín $j$ es $I_{2j+1}(B)/I_1(B)$. Es creciente para $j>0$ al ser producto de cocientes consecutivos crecientes, como en [R10 §2](R10.md). Todos los multiplicadores son no negativos. Por tanto $B'>B$ implica $T_{B'}\ge T_B$ en forma cuadrática, incluso restringiendo a estados invariantes.

En una plaqueta el autovalor es $r(B)^4$, $r=I_2/I_1$. El cociente $r$ recorre $(0,1)$ por su representación como media inclinada del coseno. Elegir $B_k$ con $r(B_k)^4=\exp(-4^{-k})$ y $a_k=2^{-k}$. Se tiene (11.3) con $\Pi=I$, $R=0$. En la plaqueta, (11.5) exigiría $u\le u^4$ con $u=\exp(-4^{-(k+1)})\in(0,1)$. Es falso. Más aún, la energía de esa plaqueta es $2^{-k}$. El ejemplo prueba la insuficiencia de la dirección incluso con vacío común y defecto nulo. No es la trayectoria isotrópica ni se atribuye a este ejemplo la transformación de renormalización específica del artículo.

## 2. Cómo cambia la lectura al incluir el apéndice

En [D.2, p. 195](https://arxiv.org/pdf/2606.19362#page=195) y [D.33–39, pp. 199–200](https://arxiv.org/pdf/2606.19362#page=199), se usa la **igualdad** $T_{k+1}=\Pi T_k\Pi^*+E_k$, con control de la norma del defecto y transporte del vacío. Esa igualdad sí permite el paso de cota superior. Para aplicar el argumento habría que justificarla con ese control para la medida ajustada. No bastaría cambiar un signo.

* En [D.20–29, pp. 197–199](https://arxiv.org/pdf/2606.19362#page=197) se piden positividad puntual del núcleo del defecto y cotas de sumas de filas y columnas. Si el núcleo es no negativo en una representación cuyo vacío es estrictamente positivo y el defecto anula ese vacío, necesariamente es cero casi en todas partes. Integrar cada fila contra el vacío lo prueba. En otra base el vacío puede tener ceros y este argumento ya no se aplica. Ser positivo en forma cuadrática y serlo entrada a entrada son propiedades distintas. La diferencia de las dos transferencias de Wilson anteriores es positiva como forma, anula la constante y es no nula, así que no tiene núcleo no negativo en la representación de configuraciones. Esto exige precisar la base y la estimación independiente de D.24–26.
* En D.5, la mera convergencia de $\sum\epsilon_k$ del enunciado no asegura que la suma sea menor que la brecha inicial. Tras (D.45), [p. 201](https://arxiv.org/pdf/2606.19362#page=201), los autores **sí mencionan** la condición estricta y la atribuyen a bloques grandes. Haría falta controlar la dependencia simultánea de la brecha inicial y de los defectos en ese tamaño. Ejemplo abstracto a tiempo fijo, $T_k$ con autovalores $1,1-2^{-k-1}$ en la base constante y signo de un espacio de dos puntos. Son transferencias de Markov positivas. El defecto tiene norma $2^{-k-2}$ y la suma consume exactamente la brecha inicial.
* En (D.49) se usa implícitamente $x+\epsilon\le x e^\epsilon$ para $x=1-\Delta$. Tomar $x=1/2$ y $\epsilon=1/4$. Por la tangente en el exponente negativo $e^{1/4}\le4/3$. El lado izquierdo vale $3/4$ y el derecho a lo sumo $2/3$. La corrección elemental usa $e^{\epsilon/x}$. Si (D.47) ya está asegurada a tiempo fijo, la monotonía de $-\log(1-\Delta)$ basta sin (D.49).

## 3. Unidades y reparación suficiente

En (11.7) el coeficiente $c_k=e^{a_k\Delta_k}/a_{k+1}$ es al menos $1/a_{k+1}$ para brechas no negativas. No puede permanecer acotado si $a_{k+1}\to0$. Con una energía física fija $m>0$, la brecha de un paso $1-e^{-a_k m}$ también tiende a cero. El argumento de D.5 a tiempo **físico fijo** $\tau$ es diferente y exige comparar transferencias a ese mismo tiempo.

A tiempo físico común una condición suficiente sería que las brechas de esos operadores satisfagan $\delta_{k+1}\ge(1-\eta_k)\delta_k$, con $0\le\eta_k<1$ y $\sum\eta_k<\infty$. El producto es positivo por sumabilidad de los logaritmos en la cola. Esta forma permite presupuestar errores relativos. Aún haría falta probarla para el flujo físico y transferir el límite. Además una brecha positiva por sí sola no acota la varianza de la distribución de masas en todos los tiempos.

Lean comprueba los pasos escalares de dirección, coeficiente, pérdida y transporte, la desigualdad falsa de D.49 mediante su contraejemplo y el lema de fila finita. No comprueba la representación por redes de espines ni la aplicabilidad de un flujo particular.
