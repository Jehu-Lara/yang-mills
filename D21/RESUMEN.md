# Yang–Mills en cuatro dimensiones · D21

**Estado al 21 de diciembre de 2026.** La desigualdad (15) sigue abierta para las inserciones renormalizadas de Wilson. Las notas son propuestas para revisión. No acreditan la solución del problema del milenio.

## Qué cambió desde C21

**1. Coeficientes de renormalización.** Encontramos en la [construcción evaluada](sources.md) una estimación que permite descontar las coordenadas de peso inferior al aplicar el transporte. Para SU(2) en peso cuatro esas coordenadas se reducen a la constante. Retirarla antes de usar la estimación evita que esconda el tamaño de la parte que importa. La [deducción D1–D2](renormalization.md) da, para cada $\epsilon>0$, una cota inferior proporcional a $a^\epsilon$ sobre la norma no constante de una etiqueta fija, bajo las hipótesis documentadas sobre la misma familia. Esta es una cota de tamaño, sin calcular entradas numéricas de la inversa.

Si la diferencia diagonal es no nula y el argumento de torsiones sin traza de C21 es correcto, la cota descarta la familia trasladada de controles polinómicos con alcance y grado fijos para mantener acotada la varianza ordinaria. Esta vía evita el cálculo más delicado de modos constantes del sector periódico. Hay que revisar la identificación de la etiqueta y el paso del desarrollo clásico al símbolo de Fourier. Sigue abierta la posibilidad de controles que crezcan al retirar la malla.

**2. Certificados colectivos.** La [cota D3](boundary.md) indica cuánto se pierde al dejar una franja junto al corte sin enlaces sobre los que actúe la divergencia. Las relaciones D4 y D5 dan un criterio suficiente en términos de tres tiempos consecutivos. El paso sin resolver es verificar ese criterio u otro presupuesto suficiente con las correlaciones físicas.

**3. Revisión de Stephanie Alexander.** Su [reducción](https://github.com/stalex444/yang-mills-collar-reduction) utiliza observaciones futuras y una condición de pérdida de varianza del predictor. Sus hipótesis permiten inferir una brecha en el contexto especificado. La estimación E permanece abierta para la ley bloqueada que estudia. Verificamos por separado la meseta racional del ejemplo de tres modos. La [sección 4 de D21](boundary.md) construye dos cadenas reversibles con la misma brecha y contracción uniforme que coinciden en cualquier horizonte finito prescrito, pero una cumple (15) y la otra falla. Por tanto, la contracción en abstracto no garantiza la distribución de energía necesaria para (15). El ejemplo no contradice los teoremas de Alexander.

## Qué está verificado

El [programa de reproducción](../verify.py) compila los nueve archivos Lean locales con Lean 4.27.0 y ejecuta los controles de Python. D21 agrega trece lemas, incluidos la suma triangular para toda longitud natural y el paso algebraico de la cota de franja. Los modelos racionales prueban coincidencias hasta horizontes 2, 4, 8, 16 y 32. No se recompilaron las bibliotecas externas de Alexander ni el desarrollo completo de Yang–Mills. No se ha demostrado el paso del canal del tensor al espectro entero.

[Volver al índice histórico](../history/INDEX.md) · [Formulación de (15)](../history/FASES_A21.md) · [Preguntas de revisión](../README.md)
