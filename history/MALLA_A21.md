# Yang–Mills 4D · Retirada de la malla espacial

**21 de diciembre de 2026 · Manuscrito para revisión.** [Punto de partida Z](TRANSPORTE_Z.md) · [Bibliografía y versiones](FUENTES_A21.md) · [Verificación](VERIFICACION_A21.md)

**Resultado principal.** Se puede retirar la malla en cada suma finita del criterio para una prueba local, tomando como insumo los límites de correlaciones de la construcción evaluada y usando sus inserciones renormalizadas. La estimación uniforme en el número de escalas sigue abierta. En el régimen donde ya controlábamos la transferencia, el intento directo de retirar la malla pierde la señal relativista.

## La desigualdad que merece intentar en la medida de Wilson

Tomar la componente espacial $T_{11}$ renormalizada y una prueba compacta en tiempo positivo. Restar de su promedio de traslaciones sobre una esfera euclídea la prueba central. Sea $Q$ la autocorrelación reflejada a separación adicional. Fijar tiempos físicos $S,T>0$, $t_j=2^jT$ y definir
$$
 r_j=\log\frac{Q(S)\,Q(S+2t_j)}{Q(S+t_j)^2}.
$$
Para esta fuente elegir $q=10$. Con dos diferencias temporales adicionales en cada mitad elegir $q=14$. Bastaría probar para toda longitud $n$ con una sola $C$
$$
 \boxed{\displaystyle
 \sum_{j=1}^n\frac{[r_j-qj\log 2-\log(j+1)]_+}{j+2}
 \le C\log(n+2).}
$$
El lado izquierdo agrega sólo lo que excede la referencia en cada escala. La [ecuación (15)](FASES_A21.md) escribe esta condición antes de los límites, sin presuponer una brecha en el regulador. Cada término necesita tres correlaciones. Se puede usar el mismo valor de $Q(S)$ en todas las escalas.

| Resultado | Alcance y prueba |
|---|---|
| Retirar la malla para cada lista finita | [FASES, §§1–3](FASES_A21.md). Se usan los teoremas 4.1 y 5.1 y la descomposición del informe de noviembre. La estimación del momento inverso de la mezcla se reduce a dos correlaciones locales. |
| Cancelación antes de tomar el límite | [ESFERA, (4) y (5)](ESFERA_A21.md). La distribución de salida elimina funciones discretas armónicas. En el continuo el filtro anula la órbita de masa cero y conserva cada masa positiva. |
| Permitir excesos entre escalas | [ANGULO, (8)–(13)](ANGULO_A21.md). Dos ventanas equivalen al presupuesto y conducen a una condición más flexible que imponer un máximo a cada exceso. |
| Borde cuantitativo y prueba adversaria | [PROMEDIO, (1)–(3)](PROMEDIO_A21.md). Una medida gamma trasladada más un átomo pasa el examen de última ventana y falla en el continuo. Otra familia pierde estados ligeros exactamente por escape de la integral hacia tiempos infinitos. |
| Continuación directa de Z descartada en su intervalo | [OBSTRUCCION, (6) y (7)](OBSTRUCCION_A21.md). Para SU(2) a $\kappa\le2^{-45}$ con el reloj acelerado se pierde la señal. Con reloj acotado, las estimaciones perturbativas en papel implican una señal plana en momento físico, incompatible con el cono salvo señal nula. |
| Contraste con una propuesta pública | [CONTRASTE](CONTRASTE_A21.md). La integral de cuatro enlaces impresa en la proposición 4.5(ii) de Odusanya vale cero. El problema no se resuelve por el coeficiente de un solo enlace. |

**Qué queda abierto.** Falta probar la desigualdad encuadrada para las inserciones renormalizadas en la trayectoria física. Una familia de órbitas con masas que se acumulan en cero muestra que ni la cancelación geométrica ni la positividad pueden justificarla solas. Un resultado positivo separaría de cero las masas estrictamente positivas detectadas por el tensor, bajo las hipótesis de representación descritas. Habría que justificar por separado el control de todo el espacio de estados físicos, en particular de lo que el filtro elimina. No hay aquí una prueba de la brecha de Clay ni una refutación de la teoría.
