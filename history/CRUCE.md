# Una condición local para el primer fallo de la propagación

[Demostración de la propagación](TOROS.md) · [Paso a las fases](DISPERSION.md) · [Contraejemplo reproducible](contraejemplo_anillos.py)

La pregunta que queda para la dinámica de Wilson se puede reducir a la diferencia de **dos esperanzas de una plaqueta** en una franja estrecha. Aquí «local» describe el observable y la franja del parámetro. Las esperanzas siguen siendo las de dos sistemas completos. Se obtiene una condición suficiente, sin equivalencia con la brecha.

## 1. Fijar el regulador al que se quiere llegar

Para una representación fija y la normalización de [TOROS.md](TOROS.md), poner $D(n,\beta)=D_3(n;\beta)$ y

$$
 D_* = 3\log(1+1/50)-\log(1+1/50^3)=0.0593998819\ldots
$$

En la familia de octubre el inverso del paso $d=1/a$ es entero. [WilsonRegularity.running](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/ChallengeSpec.lean#L12-L16) asegura una pendiente positiva $\sigma$ para $\beta/\log d$, uniforme en la etiqueta de volumen. Elegir $A>\sigma$. Basta estudiar $d$ suficientemente grande, con $0\le\beta\le A\log d$.

Fijar un entero $s_0\ge128$ común. Para cada regulador objetivo $(d,\beta)$ construir una sucesión auxiliar, con el mismo grupo, representación y acción,

$$
s_0\le n\le M=s_0d,\qquad b_n=\max\{0,\beta-A\log(M/n)\}.
$$

Se cumple $b_{s_0}=0$, $b_M=\beta$ y $0\le b_{n+1}-b_n\le A\log(1+1/n)<A/n$. Estas comparaciones sólo necesitan toros finitos. No afirman que la trayectoria de renormalización sea esa sucesión. Usar $A\log(n/s_0)$ en toda la trayectoria exigiría innecesariamente un acoplamiento final superior al real.

## 2. Si se pierde el techo, se debe ver esta señal

Suponer $D(M,\beta)>D_*$. Dado que a acoplamiento cero el defecto es cero, existe un primer $N=n+1$ con $D(N,b_N)>D_*$ y $D(n,b_n)\le D_*$.

**A acoplamiento fijo.** La inducción de TOROS §2.4, iniciada en $n$ y terminada en $n+1$, da $u_N\ge\log 50+0.69/n$. De ahí

$$
D(N,b_n)\le 3d_3(e^{-0.69/n}/50)\le D_*-0.039/n.
$$

Para la última desigualdad integrar $3z d_3'(z)$ en $\log z$ en el intervalo de longitud $0.69/n$. Con $r=1/50$, el coeficiente inferior es $3(0.69)r(1-0.69/128)[(1+r)^{-1}-r^2]>0.04035$. Los márgenes constan en [verificar_toros.py](verificar_toros.py).

**Al variar el acoplamiento.** $D(N,b)$ es analítica en $b$ real por compacidad y positividad de las funciones de partición. Tomar el primer contacto con $D_*$ dentro de $[b_n,b_N]$ y el último contacto previo con $D_*-0.039/n$. Entre ambos, el teorema del valor medio produce un $\xi$ tal que

$$
D_*-\frac{0.039}{N-1}<D(N,\xi)<D_*,
\qquad \partial_\beta D(N,\xi)>\frac{0.039}{A}.
$$

No hace falta monotonicidad. Hay $6$ plaquetas por sitio. Usando la identidad de derivada exacta se obtiene la obstrucción necesaria

$$
\boxed{\quad N^4\left[
 \bar P_{N,3N,3N,3N}(\xi)-
 \bar P_{3N,3N,3N,3N}(\xi)\right]>\frac{13}{162000 A} .\quad} \tag{O}
$$

La barra promedia orientaciones, incluidos los planos temporales, y sitios. Las dos esperanzas utilizan **el mismo** $\xi$. Un fallo de este protocolo no demuestra que la brecha sea cero.

## 3. Qué bastaría demostrar y qué se ha descartado

Si para algún $s_0$ común se excluye (O) **sólo cuando** el defecto está en esa franja y $\xi\in[b_{N-1},b_N]$, para todo regulador objetivo suficientemente fino de los volúmenes grandes de una extracción, entonces $D(M,\beta)\le D_*$. En particular $aM=s_0$ es fijo. La sección espacial tiene lado suficiente en cuanto su período físico alcanza $3s_0$. Los resultados de TOROS y DISPERSION darían una brecha física de al menos $0.69/s_0$ en la unidad de referencia, con los enlaces de reconstrucción allí explicitados.

Basta también excluir sucesiones de esos cruces con $s_0\to\infty$ y $d$ arbitrariamente grande, manteniendo la familia objetivo. Si para cada $s_0$ la cota final falla a cortes arbitrariamente finos, se puede escoger una sucesión con $d,s_0\to\infty$ y $N\ge s_0$. Por tanto, si la estrategia falla de esa forma, los defectos de los cruces convergen a $D_*$ y las diferencias multiplicadas por $N^4$ conservan una cota positiva.

**Lo probado para Wilson.** La comparación (W) descarta los cruces para $\xi\le0.05$ y $N\ge1024$. La mayorante decrece desde ese tamaño al comparar $N$ y $N+2$ en cada paridad y ambas paridades tienen holgura. Para cada intervalo cerrado con $18\tanh\xi<1$ los descarta a tamaños suficientemente grandes. En el resto, acotar $|\bar P|\le1$ o demostrar sólo que las medias convergen al mismo límite no sirve. Se necesita la cancelación a escala $N^{-4}$ con signo y constante, o alguna estimación que evite la franja. No está demostrada en el régimen débil.

## 4. Intento de refutación mediante un modelo local con las mismas simetrías de las trazas

En cada sitio de un toro de cuatro dimensiones colocar cuatro espines binarios independientes. Cada componente interactúa con sus dos vecinos sólo a lo largo de su propio eje, con peso de Ising $\exp(\beta\,s_xs_{x+e_i})$. Se obtienen anillos independientes. El modelo es local, periódico y simétrico por permutaciones simultáneas de ejes y componentes. Tiene transferencia positiva en cualquier eje porque el anillo tiene autovalores $2\cosh\beta,2\sinh\beta$ y las componentes restantes aportan un factor de rango uno. Su partición es

$$
 Z(l_1,\ldots,l_4)=\prod_i
 \big[(2\cosh\beta)^{l_i}(1+\tanh(\beta)^{l_i})\big]^{\prod_{j\ne i}l_j}.
$$

Sustituyendo, $D(N,\beta)=(3N)^3\,3d_3(\tanh(\beta)^N)$. Para todo $\beta$ finito positivo el logaritmo del cociente espectral da $-\log\tanh\beta>0$ uniforme en el volumen. En cambio, tomando $\beta=\log d$, $a=1/d$, la tasa física es $d\log((d^2+1)/(d^2-1))\sim2/d$ y en $M=s_0d$ el defecto crece sin límite. El límite del borde reticular no determina por sí solo el espectro final.

El [programa](contraejemplo_anillos.py) encuentra, con $A=1.1$, $s_0=128$ y $d=1024$, un primer cruce en $N=2390$. En la franja da $D\approx0.05939172$ y $\partial_\beta D\approx3.63$, frente al umbral $0.039/1.1$. La normalización de la derivada por plaquetas de (O) es específica de Wilson. El ejemplo refuta que la positividad, la simetría, el crecimiento logarítmico del acoplamiento y la brecha a cada corte basten para impedir el cruce. No refuta una restricción adicional propia de la integración de enlaces no abelianos.
