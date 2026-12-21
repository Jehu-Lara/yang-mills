# Yang–Mills 4D · Prueba de la cota de curvatura y límites de la reducción

**Corte del 20 de diciembre de 2026, México.** Documento para revisión. La cota de la trayectoria física de Wilson sigue abierta en este expediente. Clay [mantiene el problema abierto](https://www.claymath.org/millennium/yang-mills-the-maths-gap/). Las dos rutas siguientes se refieren a señales y regímenes distintos.

## 1. Respuesta sobre la constante 12

Para la señal $K_l=J(2l)>0$ se estudia $R'_l=K_{l-1}K_{l+1}/K_l^2-1$. El primo forma parte del nombre.

| Resultado | Hipótesis y alcance | Prueba |
|---|---|---|
| $0\le R'_l\le10/l^2$ para tiempos suficientemente grandes | SU(2) de Wilson a acoplamiento fuerte, inversos espacial y temporal pequeños, lados espaciales pares desde 8, vacío temporal primero. Fuente específica de seis plaquetas diferenciada. Los umbrales son existenciales y dependen del control de banda previo. | [Manuscrito R10](R10.md), [banda](WILSON_SOLAPAMIENTO.md), [anexo de uniformidad](BANDA_UNIFORME.md) |
| La cota uniforme en todas las posiciones de un toro temporal es falsa | Ya falla para una plaqueta diferenciada de Wilson cerca de la mitad del período. Las contribuciones de ida y vuelta producen curvatura positiva incluso con ambas paredes lejanas. | [Contraejemplo §1](OBJECIONES_R.md) |
| En el continuo basta $\limsup\operatorname{Var}_{\pi_t}(tm)\le6{,}5$ para obtener $p_*\le10$ y usar $p=11$ eventualmente | Se supone la representación espectral de la densidad conservada, su medida localmente finita y el canal derivado no nulo. Queda por probar esa hipótesis de varianza en la teoría pura. | [Reducción principal](MARGEN_65.md), [ley de masas](MASA_R.md) |
| Cinco cantidades de una sola correlación bastarían para ensayar el criterio | Los momentos son de la masa al cuadrado en la ley inclinada. No se han estimado uniformemente al retirar el corte. | [Cálculo explícito](CINCO_MOMENTOS.md) |

La conclusión $p_*\le10$ en la señal límite permite elegir cualquier $10<p<12$. Por sí sola no da una desigualdad con 10 sin resto. En malla fija el argumento de banda sí apunta directamente a 10. Ninguna conclusión acredita una solución de Clay.

## 2. Qué aporta el cálculo de los ciclos

Para la banda de plaquetas aparecen dos efectos del mismo orden en el caso isotrópico. El enlace compartido separa los canales de color singlete y triplete. El cierre de las caras de un cubo aporta una segunda matriz. Al sumar con las fases de las tres orientaciones y promediar signos de los momentos se cancelan los términos impares. Eso permite comparar la señal con dos núcleos de calor de círculo discreto. La cota de razón decisiva es $8^{15/8}<99/2$. Las subsecuencias de tiempos mucho mayores que la escala de la banda requieren una comparación gaussiana aparte. Véanse (19)–(21) de [R10](R10.md).

El cálculo depende de la expansión en inversos de acoplamiento pequeños. El régimen físico isotrópico de interés requiere control al crecer esos inversos. Además, una densidad conservada puede perder amplitud a momento espacial cero. Para un umbral masivo con polo, el cociente auxiliar de calor del continuo puede tender a 128 aunque $p_*=7/2$. También se construye una torre espectral con borde positivo y picos de curvatura sin cota. Ambos ejemplos están en [OBJECIONES_R §§3–4](OBJECIONES_R.md). Sería incorrecto exigir la razón auxiliar a toda teoría con brecha.

## 3. Dónde queda el problema de interacción a gran distancia

La medida $\pi_t$ se obtiene al normalizar conjuntamente $m^4 e^{-tE}E^2(E^2-m^2)^{5/2}\mathbf1_{E>m}\,dE\,\sigma(dm)$ y luego integrar en $E$. El coste de la energía a masa fija es como máximo 8 en varianza reescalada. Las medias condicionales son crecientes y de pendiente a lo sumo uno. Esto deja un primer margen suficiente estricto de 4.

El argumento adicional de [MARGEN_65](MARGEN_65.md) usa $-(\mathbb E m)'=\operatorname{Cov}(tm,tE)/t^2$. Si el borde fuese cero, un control de 6,5 de la varianza reescalada también limitaría la media de $tm$. Dos tangentes racionales darían una media de $tE$ finalmente inferior a $239/20$. Su integral contradice la sumabilidad con peso $t^{11}$. Descartado ese borde, la contribución cinemática tiende a $7/2$.

El blanco que queda para esta ruta es demostrar directamente a partir de Wilson, para la medida límite del tensor, una cota como

$$
       \limsup_{t\to\infty} t^2 \min\{B_2(t), B_4(t)\}\le 13/2 .
$$

Los $B_i$ se construyen en [CINCO_MOMENTOS](CINCO_MOMENTOS.md) a partir de $\partial_t^2\Delta_E^{j+2}G(t,0)$, $0\le j\le4$. El criterio es suficiente y puede perder información. Incluso si se cumple, la identificación del tensor y el paso desde su canal al sector físico requieren revisar las premisas de [CONTRACCION_T00](CONTRACCION_T00.md) y [CURL_T00](CURL_T00.md). No se ha convertido el análisis de SU(2) en una prueba para todos los grupos compactos simples.

## 4. Qué se ejecutó y qué no está formalizado

* [Guía de Lean y comparación de métodos](LEAN_R.md) · [pruebas](Check.lean) · [enunciados](Revision.lean) · [registro](LEAN_R.txt). Lean 4.27.0 aceptó los dos archivos. Se revisaron 36 listados de dependencias. El enunciado de razón de calor recibe (H) como premisa. El segundo objetivo recibe desigualdades de momentos y cinemática. La barrera de 6,5 tiene certificados algebraicos separados. No se ha verificado integralmente la construcción de banda, la teoría de medidas, la reconstrucción física ni la hipótesis dinámica. No se ejecutó Comparator.
* [Controles numéricos](pruebas_R.py) y [salida](PRUEBAS_R.txt). Incluyen 122 leyes condicionales y 1.000 comparaciones de momentos. Son controles de fórmulas.

## 5. Antecedentes contrastados

* El [índice del grupo de evaluación](https://github.com/yang-mills-group/YM), la [entrega del 4 de noviembre](https://github.com/yang-mills-group/OpenAI-YM-20261104) y las [notas técnicas del 12 de noviembre](https://alexisdpc.github.io/yang-mills/technical.html) permiten separar existencia y brecha. No se reprodujeron sus compilaciones.
* La [expansión de Münster de 1985](https://www-library.desy.de/preparch/desy/postpr/1985/desy85-007.pdf#page=6) ya estudia dispersión a acoplamiento fuerte. La [revisión de Saumard y Wellner](https://arxiv.org/abs/1404.5886) recoge la herramienta de logconcavidad usada aquí. No se reclama novedad para esas técnicas.
* La [reducción a volumen finito, v4 del 8 de diciembre](https://www.preprints.org/manuscript/202611.1282) tiene como premisa una comparación de funciones de partición en toros para SU(2). No encontré allí una verificación de la varianza del tensor para la medida ajustada.
* En rStation revisé las afirmaciones sobre [tubos abiertos, v1 del 15 de diciembre](https://rstation.ai/problems/yang_mills/papers/13), [cadenas de Krylov térmicas, v1 del 17](https://rstation.ai/problems/yang_mills/papers/15) y [fuentes estáticas, v1 del 20](https://rstation.ai/problems/yang_mills/papers/18). Cambian la geometría, el estado o el sector. Se registran como comunicaciones de sus autores.
* La comparación con [OpenAI sobre Navier–Stokes](https://openai.com/index/navier-stokes-solution/) y [Anthropic sobre la función zeta](https://www.anthropic.com/research/riemann-zeta) se detalla en [LEAN_R](LEAN_R.md). Anthropic obtuvo una mejora parcial para ceros, sin resolver la hipótesis de Riemann.

No localicé una prueba verificada del mismo criterio en la trayectoria física. La revisión fue selectiva. No certifica prioridad ni excluye versiones recientes sin indexar.
