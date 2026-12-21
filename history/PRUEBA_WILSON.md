# La desigualdad restante sobre dos fronteras

[Balance](BALANCE.md) · [Cociente espectral](COCIENTE.md) · [Densidad de energía](ENERGIA.md)

## 1. Una perturbación fija, dos posiciones

Fijar la representación y la unidad física. Usar el representante reticular **renormalizado** de $T_{00}$ de la construcción, con una prueba real lisa $u(t)v(\mathbf x)$ de soporte compacto, temporalmente positiva y separada del plano de reflexión. Se elige $u,v\ge0$ no nulas. Para la claridad del cálculo normalizar ambas integrales a uno y tomar $v$ soportada en $|\mathbf x|<r$. Llamar $W_a$ a la inserción. No se identifica con una sola plaqueta. Se requieren las simetrías, localización y convergencia de [DISPERSION §4](DISPERSION.md). Si se usa una mezcla, hacen falta la continuidad y el soporte pleno descritos en [NOTA](NOTA.md).

En un toro de período temporal par, fijar las dos secciones espaciales opuestas y llamar $\mathcal B$ al par de configuraciones de enlace de esas secciones. Sea $v_0$ un incremento del hueco entre la inserción y su reflejo. Mover la inserción $v_0/2$ dentro de la mitad positiva. Definir $F_{v_0}=\tau_{v_0/2}W_a-\tau_{v_0/2+h_a}W_a$, con redondeos compatibles y ambas bandas estrictamente interiores. Perturbar el peso de Wilson por el factor $\exp(\epsilon F_{v_0})$ y renormalizar a probabilidad. Para $\nu_{\epsilon,v_0}$ la ley inducida en las dos fronteras, definir la información de Fisher en cero

$$
 \mathcal I_{a,L}(v_0)=
 \int \left|\left.\frac{d}{d\epsilon}
 \log \frac{d\nu_{\epsilon,v_0}}{d\nu_0}
 \right|_{\epsilon=0}\right|^2d\nu_0 .
$$

A corte fijo la inserción real es acotada y el cociente de densidades es la esperanza condicional del peso dividida por su esperanza. Por traslación $\mathbb E F_{v_0}=0$, así que el integrando es $|\mathbb E[F_{v_0}\mid\mathcal B]|^2$. La simetría de reflexión y la independencia de las mitades condicionadas dan exactamente

$$
 \mathcal I_{a,L}(v_0)=C_{a,L}(v_0)-2C_{a,L}(v_0+h_a)+C_{a,L}(v_0+2h_a).
$$

Se trata de una derivada en el parámetro auxiliar de la fuente, no de un cambio del acoplamiento físico. La geometría se puede realizar con mallas pares y desplazamientos pares. Para un período impar se mantiene la segunda diferencia de trazas como en FRONTERAS, sin atribuirle la misma interpretación exacta de información de dos paredes.

**Objetivo cuantitativo aún abierto.** Con $b,h>0$ físicos y $q<1$ comunes, encontrar posiciones $v_L\to\infty$ en la extracción de volumen y cortes arbitrariamente finos por volumen que cumplan

$$
 \boxed{\mathcal I_{a,L}(v_L+b_a)\le q\,\mathcal I_{a,L}(v_L).} \tag{F}
$$

Basta que se cumpla en la jerarquía límite a posiciones arbitrariamente tardías. La lectura con cociente finito necesita compatibilidad de la extracción como en COCIENTE. Para $q>0$, bajo las hipótesis de ENERGIA y CARGA, resultaría una tasa física para todo el sector de al menos

$$
 \frac12\min\{-\log(q)/b,\ \pi/(3r)\}.
$$

Por la elección espacial, la transformada no pierde el intervalo bajo el segundo techo. La prueba temporal tampoco lo pierde. Para $\mathcal I(0)=0$ en el límite, se aplica la rama nula de COCIENTE y se usa directamente ese segundo techo. La reducción requiere la densidad que genera realmente las traslaciones. La traza del tensor, una plaqueta bruta o un campo masivo elegido sin verificar la carga no tienen esta garantía.

## 2. Intento con cancelaciones por conservación

La diferencia temporal elimina energías exactamente cero. Hay otra cancelación posible. Para un correlador reflejado a separaciones fijas del continuo, sustituir la inserción por la segunda diferencia temporal $D_h^2 W=(1-\tau_h)^2 W$. La misma prueba por el cociente sigue siendo válida porque el multiplicador espectral pasa de $(1-e^{-hE})^2$ a $(1-e^{-hE})^4$. Conservación en los dos índices y simetría del tensor implican en configuraciones separadas

$$
 \partial_0^2 T_{00}=\sum_{i,j=1}^3\partial_i\partial_j T_{ij}.
$$

Integrar dos veces la diferencia finita y trasladar las derivadas espaciales a la prueba da

$$
 D_h^2 W=\sum_{i,j}\int_0^h\!\!\int_0^h
      T_{ij}\big((\tau_{s+t}u)\,\partial_i\partial_j v\big)\,ds\,dt .
$$

Se ha fijado la convención de que trasladar el campo suavizado hacia el futuro traslada su prueba hacia el futuro. Si $v$ es constante dentro de una bola y se anula fuera de una mayor, quedan sólo inserciones en la corona. La igualdad se usa dentro de correlaciones sin colisiones del continuo. No se supuso una ley de conservación puntual idéntica para las plaquetas de una red finita.

La cancelación elimina términos interiores, pero acotar los valores absolutos en la corona pierde la correlación entre puntos de la propia corona. Agrandar la bola a la vez que el tiempo tampoco preserva automáticamente un límite inferior de la transformada espacial en una banda fija. El experimento con espacio completamente integrado es degenerado porque la energía total aniquila el vacío centrado.

## 3. Un adversario con exactamente esas cancelaciones

En Maxwell libre 4D la densidad de energía normal ordenada tiene a separación temporal $t$ una autocorrelación euclídea proporcional a $t^{-8}$. Esto se obtiene por Wick a partir de la curvatura, con dos propagadores de orden $t^{-4}$, o por la forma conforme del correlador de tensor conservado, véase [Osborn y Petkos](https://arxiv.org/abs/hep-th/9307010). En el eje temporal el coeficiente es positivo. El suavizado fijo de integral uno conserva el término principal y permite diferenciar su expansión a gran distancia. Así para la primera diferencia el resultado es $72 c h^2 t^{-10}(1+O(t^{-1}))$, y para la segunda es $8\cdot9\cdot10\cdot11\,c h^4 t^{-12}(1+O(t^{-1}))$. Ambos cocientes con incremento fijo $b$ tienden a uno.

La conservación, la carga, la positividad y la cancelación sobre la corona son compatibles con dicho adversario. Maxwell no es un contraejemplo a Yang–Mills puro de grupo simple. Exige que cualquier cierre de (F) utilice información adicional sobre la dinámica no abeliana a largas distancias. La comparación de BLOQUES da justamente un régimen donde la aproximación de Maxwell es buena y los errores ya no se controlan al escalar a la distancia física requerida.
