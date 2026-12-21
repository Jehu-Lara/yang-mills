# Yang–Mills 4D · Cancelaciones colectivas y desigualdad (15)

**21 de diciembre de 2026 · Para revisión matemática** · [Punto de partida](FASES_A21.md) · [Fuentes](FUENTES_B21.md) · [Controles](VERIFICACION_B21.md)

**Veredicto.** La desigualdad (15) sigue abierta para el representante renormalizado de Wilson. La ronda produce una formulación variacional, una obstrucción a controles locales de complejidad fija y un contraejemplo a deducirla solamente de la brecha y las cargas. Son resultados de manuscrito. La formalización cubre diecisiete lemas.

## El objetivo físico y la mejor reducción

Tomar el tensor espacial $T_{11}$ con la combinación de inserciones renormalizadas de la construcción evaluada, la prueba de esfera y su reflejo. Fijar $S,T>0$, $t_j=T2^j$. En cada toro caben las primeras $n$ bandas para volumen físico suficientemente grande. Para cada $j$ colocar las fuentes $F,G$ en la misma mitad a desplazamientos $S/2$ y $S/2+t_j$ y condicionar en ambas fronteras. El cociente
$$
 \alpha_j^2=\frac{Q(S+t_j)^2}{Q(S)Q(S+2t_j)}
$$
es el cuadrado del coseno entre las dos respuestas. Se quiere
$$
 \sum_{j=1}^n\frac{[-\log\alpha_j^2-q j\log2-\log(j+1)]_+}{j+2}
   \le C\log(n+2),
$$
en el orden de límites de [A21, ecuación (15)](FASES_A21.md), con $q=10$ o $14$ según el filtro.

[FRONTERA, B6–B7](FRONTERA_B21.md) demuestra a regulador finito cómo convertir la desigualdad estricta $\alpha_j^2>\eta_j$ en la existencia de controles por integración por partes sobre **todos** los enlaces interiores. Con $W$ polinomio de la frontera, $X$ campo polinómico en la mitad y $\lambda$ real, el certificado buscado es
$$
 \mathbb E[(G-\lambda F+\mathcal D_\beta X)^2]
 <(1-\eta_j)\mathbb E[2WG-W^2].
$$
La derivada del peso en $\mathcal D_\beta$ incluye todas las plaquetas incidentes. No se toman valores absolutos antes de sumar. El paso ausente es exhibir controles que alcancen $\eta_j=2^{-qj}e^{-d_j}/(j+1)$ con $\sum_{j\le n}d_j/(j+2)=O(\log(n+2))$, $d_j\ge0$, al retirar los reguladores. La existencia de una solución de Poisson a malla fija no da ese margen.

## Qué intentos fallan y por qué

| Hallazgo | Alcance |
|---|---|
| [Torcer el centro revela un obstáculo, B1–B5](TORCION_B21.md) | Para la diferencia diagonal elemental SU(2), el residuo ordinario después de cualquier control polinómico trasladado de alcance y grado fijos tiene varianza al menos $c a^{-4}(1+\beta)^{-K}$ en la normalización descrita. Para las combinaciones renormalizadas queda una distancia explícita a una imagen de dimensión finita. No se ha calculado esa distancia para los coeficientes de la jerarquía. |
| [La condición tiene contenido adicional, B8–B9](UMBRAL_B21.md) | Con las hipótesis espectrales de A21, (15) equivale a borde positivo y una condición sobre la masa acumulada junto al borde. Para una ley de potencia y $q=10$, el exponente máximo es $17/2$. Una mejora local del tensor de un escalar masivo da las mismas traslaciones y viola (15), pero cambia el grado ultravioleta. |
| [Log-Sobolev en toros fijos, B10–B13](HOLONOMIAS_B21.md) | Para Wilson SU(2) en 4D, a lado fijo y $\beta\to\infty$, la línea de Polyakov impide una constante de Poincaré uniforme. Una función neutra bajo el centro impide también una constante log-Sobolev uniforme. Quedan fuera el límite conjunto de lado y acoplamiento y la brecha del tiempo físico. |
| [Convexidad en enlaces, §4](FRONTERA_B21.md) | Una cota condicional descarta exigir buena curvatura simultánea en todos los enlaces de un cubo típico si $\limsup\beta/\log(1/a)<2/3$ en la convención indicada. No afirma percolación. |

**Cómo continuar.** La vía que sobrevive a estas pruebas debe conservar la información de la frontera a distancia física. Para decidir si sirven los controles de alcance fijo en la fuente exacta, el primer dato que falta son las proyecciones de los coeficientes $a^4 I_{N,p}$ de la ecuación (5) del [informe](https://alexisdpc.github.io/yang-mills/references/assessment-1-2026-11-10.pdf#page=5) sobre el complemento de la imagen de $A(\beta)$ de B5. Un límite no pequeño cerraría esa clase de estimadores. Seguiría abierta la aproximación por controles colectivos que crecen con la malla. Ni siquiera una prueba de (15) sustituiría las hipótesis que conectan este canal con todo el espectro físico.
