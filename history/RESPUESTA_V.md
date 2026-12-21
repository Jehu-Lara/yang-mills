# Una condición necesaria y suficiente y un cálculo de acción de Wilson

[Dictamen](MARGEN_V.md) · [Correlación en reposo](REPOSO_V.md)

## 1. Qué prueba sirve también para refutar

Para $0<r<1$ definir
$$
   D_r(t)=Q((1-r)t)Q((1+r)t)/Q(t)^2 .
$$
Con las hipótesis de (31), el margen físico de 6,5 es equivalente a que para una sucesión $r_j\downarrow0$ se tenga, para cada $j$,

$$
           \limsup_{t\to\infty} D_{r_j}(t)\ \le\ (1-r_j^2)^{-13/2}. \tag{34}
$$

En efecto, si vale el margen, $g=\log Q$ satisface finalmente $g''(s)\le (13/2+\epsilon)/s^2$ por (31). Integrando con el núcleo triangular de centro $t$ y semiancho $rt$ se obtiene la cota de (34) con $\epsilon$ adicional en el exponente. El integral se evalúa usando $(-\log s)''=1/s^2$. Se pasa al límite superior y luego se elimina $\epsilon$. De hecho vale para **todo** $r$ fijo. En sentido inverso, la ley de dos copias da $D_r(t)\ge1+r^2\operatorname{Var}_{\eta_t}(tm)$. Tras el límite superior, hacer $r_j\to0$ y usar (31).

Por tanto, si se demuestra $\limsup D_{1/2}>(4/3)^{13/2}$ en la señal física, se refuta el margen. Un valor mayor que 2 por sí solo no lo refuta. Un valor tardío a lo sumo $21/8$ basta para probarlo por la cota cuadrática. El intervalo entre ambos diagnósticos se puede estudiar reduciendo $r$. También basta para probar el margen $\limsup D_{1/2}\le\cosh^2(\sqrt{13/2}/2)$ por la versión de Jensen de [REPOSO_V §3](REPOSO_V.md).

## 2. Cómo intervienen todas las plaquetas al modificar el acoplamiento

Fijar regulador finito, sección, pruebas, pasos temporales y posiciones permitidas de dos inserciones reflejadas. Variar un parámetro $b$ en un intervalo finito. Sea $W_b$ el logaritmo del peso de Wilson respecto de Haar producto. En la diagonal SU(2), $\partial_b W_b=S=\frac12\sum_p\operatorname{Tr}U_p$ cuando $b$ es el inverso de acoplamiento. Denotar por $O_j$ el producto de las dos inserciones que corresponde al hueco $jn$, $j=1,2,3$. Se permiten coeficientes diferenciables en $b$. Sea $C_j=\langle O_j\rangle_b>0$. Definir
$$
    H_j=\frac{\langle O_j\,\partial_b W_b\rangle_b+
                \langle\partial_b O_j\rangle_b}{C_j}.
$$
No se interpreta $O_j$ como una nueva densidad positiva. Por diferenciación del cociente de integrales sobre el grupo compacto,
$$
 \log\frac{D_{\rm fin}(b_1)}{D_{\rm fin}(b_0)}
   = \int_{b_0}^{b_1} (H_1-2H_2+H_3)\,db,\qquad
 D_{\rm fin}=\frac{C_1 C_3}{C_2^2}. \tag{35}
$$
Se cancela la energía media de todas las plaquetas. También se cancela cualquier parte afín en $j$ de la respuesta, incluida una renormalización multiplicativa común y un desplazamiento común de energía. El efecto de mezclar operadores distintos sí debe incluirse en $\partial_b O_j$. Es la suma firmada completa lo que hay que estimar. Las normas por plaqueta antes de combinar dan en general un coste de volumen.

**Objetivo explícito que queda sin demostrar.** Si el valor de partida tiene límite superior a lo sumo 2 y el incremento firmado integrado tiene límite superior a lo sumo $\log(21/16)$, el resultado final tiene límite superior a lo sumo $21/8$. Esto basta para 6,5. Si se desea emplear exclusivamente la constante de la comparación algebraica más débil de Lean, el incremento correspondiente es $\log(71/64)$ y da $D\le71/32$, pues $(16/3)(71/32-1)=13/2$.

La fórmula (35) es exacta a regulador fijo. Para aplicarla al continuo, en cada regulador debe usarse la misma geometría a los dos extremos de la integral o añadirse explícitamente el cambio de geometría y pruebas. El punto de partida de [WILSON_V](WILSON_V.md) requiere vacío temporal y momento cero. Sólo sirve si se aproxima en el orden de límites elegido, con el control relativo de las tres señales. No se ha probado aquí que se pueda sustituirlo por una caja simétrica a cualquier distancia, ni tomar límites intercambiados, ni que el coste de la integral quede dentro de ese presupuesto.

## 3. Por qué una cota local puede perder el control

Una perturbación del logaritmo de la correlación de la forma $\alpha+\lambda t$ desaparece exactamente en (35), aunque sus coeficientes diverjan con el corte. Una perturbación $-\gamma\log t$ produce $\gamma\log(4/3)$ en el logaritmo de $D_{1/2}$, incluso si su derivada temporal tiende a cero. Y una mezcla de dos exponenciales con pesos que cambian de jerarquía produce un pico. La estimación requiere resolver las transiciones entre canales, no sólo aislar una tasa aparente en una ventana.
