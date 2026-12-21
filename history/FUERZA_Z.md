# Una cancelación de plaquetas exacta para cualquier inverso positivo

[Dictamen](TRANSPORTE_Z.md) · [Cociente y fuentes](CANALES_Z.md) · [Primera fórmula del expediente](RESPUESTA_V.md)

Tomar un toro finito de Wilson SU(2) sin fijación de calibre, con peso $e^{\beta S}$ respecto de Haar producto, $S=\sum_p x_p$, $x_p=\operatorname{Tr}(U_p)/2$. Los pasos y la geometría se mantienen fijos al derivar. Tomar $O_j$ como el producto de dos inserciones reflejadas de $X$ o $Y$ con segunda diferencia temporal y hueco adicional $jn$, $j=1,2,3$. Se exige que las mitades no compartan enlaces, tampoco al rodear el toro. Escribir $C_j=\langle O_j\rangle_\beta>0$ y
$$
       D=\frac{C_1 C_3}{C_2^2},\qquad
       W=\frac{O_1}{C_1}-2\frac{O_2}{C_2}+\frac{O_3}{C_3}.
$$
No se reemplaza el producto por la respuesta condicionada al derivar. Las segundas diferencias eliminan la constante de centrado en cada configuración. La normalización multiplicativa común se puede suprimir. Los coeficientes relativos se suponen fijos.

## 1. El término de contacto desaparece antes de usar valores absolutos

En las variables de enlace usar el laplaciano $\Delta$ de producto de esferas unitarias $S^3$. Cada plaqueta es lineal en las cuatro coordenadas reales de cada enlace que utiliza, también para las inversas. Por tanto $\Delta S=-12S$ y $\Delta O_j=-24O_j$. Es esencial que las dos plaquetas de cada término no compartan enlace. Para $\beta$ fijo $W$ tiene el mismo autovalor y $\langle W\rangle=0$. La derivada del logaritmo del cociente es $\langle SW\rangle$ porque la derivada de la partición se cancela.

Integrando por partes primero contra $\Delta W$ y después contra $\Delta S$,
$$
 \beta\langle\nabla S\cdot\nabla W\rangle=24\langle W\rangle=0,\qquad
 12\langle SW\rangle=\langle\nabla S\cdot\nabla W\rangle+
                           \beta\langle W|\nabla S|^2\rangle.
$$
De aquí, para todo $\beta>0$,
$$
          \frac{d}{d\beta}\log D=\frac{\beta}{12}
                           \langle W|\nabla S|^2\rangle . \tag{Z2}
$$
Para una sola correlación sin la resta el término de contacto aportaría $2/\beta$ al logaritmo, además de la normalización de la partición. Su cancelación es exacta, incluso con esquinas, segundas diferencias y pared de retorno.

## 2. Qué ciclos sobreviven

En cada enlace $e$ orientar las seis plaquetas incidentes para escribir $x_p=\frac12\operatorname{Tr}V_p$, $V_p=U_e B_p$ con una grapa $B_p$ independiente de $U_e$. La inversión de la orientación no cambia la traza de SU(2). Definir
$$
       x_{p\bar q}=\tfrac12\operatorname{Tr}(V_p V_q^{-1}),
       \qquad x_{pq}=\tfrac12\operatorname{Tr}(V_p V_q).
$$
En coordenadas de cuaterniones la proyección tangente da
$\nabla_e x_p\cdot\nabla_e x_q=x_{p\bar q}-x_px_q$.
La identidad de Cayley–Hamilton de SU(2) da $2x_px_q=x_{p\bar q}+x_{pq}$. La parte diagonal es $1-x_p^2=(3-\chi_{\rm adj}(U_p))/4$. Sumando sobre todos los enlaces cada plaqueta aparece cuatro veces. Desaparece el término constante en la media contra $W$. Por tanto
$$
  \mathcal R=\sum_e\sum_{p<q:\ e\in p,q}
       (x_{p\bar q}-x_{pq})-\sum_p\chi_{\rm adj}(U_p),
  \qquad
  \log\frac{D(\beta_1)}{D(\beta_0)}
       =\frac1{12}\int_{\beta_0}^{\beta_1}
                         \beta\,\langle W\mathcal R\rangle_\beta\,d\beta . \tag{Z3}
$$

El primer lazo de un par cancela el enlace común por ciclicidad, el segundo lo recorre dos veces. Se conservan las caras coplanares y las dobladas. Así se reemplaza la inserción extensiva de plaquetas fundamentales por diferencias locales de ciclos y el carácter adjunto. Sólo se usaron Haar, la geometría de SU(2) y la clase de los observables. No se ha supuesto que cada término sea pequeño ni que cada diferencia tenga signo.

## 3. Límite de la cancelación

El objetivo literal equivale en esta geometría a una integral firmada a lo sumo $12\log(21/16)$ en (Z3). Un control de $\langle|\nabla S|^2\rangle$ aislado no basta. $W$ tiene media cero, cambia de signo y contiene cocientes de correlaciones que pueden ser muy pequeñas. En el ejemplo de cruce de [CANALES_Z §4](CANALES_Z.md) esta misma integral excede el presupuesto para $X$, incluso en toros suficientemente largos. Por tanto una mejora uniforme tiene que usar más que la descomposición local. La vía de tiempo continuo de [HAMILTON_Z](HAMILTON_Z.md) estima los extremos del cociente. No utiliza (Z3) fuera de la diagonal isotrópica.

Si se varían $\kappa_p$ por separado, la derivada inserta $S'=\sum_p\kappa'_p x_p$. Sigue valiendo $\Delta S'=-12S'$, pero $\langle\nabla S'\cdot\nabla W\rangle$ ya no se anula por el razonamiento anterior. Asimismo, variar las proporciones de las inserciones añade las derivadas explícitas de [RESPUESTA_V](RESPUESTA_V.md). En particular no se mezcla sin corrección una integral diagonal con el límite anisótropo.
