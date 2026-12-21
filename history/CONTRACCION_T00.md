# Una contracción demostrable de la respuesta de energía

[Índice](DICTAMEN_T00.md) · [Reducción anterior](ENERGIA.md) · [Verificación](control_t00.py)

## 1. Dos nociones de contracción

Aquí se toma primero el límite continuo y de volumen de [PRUEBA_WILSON](PRUEBA_WILSON.md). En una fase de Wightman sea $T_{\mu\nu}$ un tensor local simétrico de Lorentz, conservado, con componente de energía hermítica. Se usa su ley de dos puntos positiva y temperada, con el cono espectral usual y el vacío sustraído. Se puede promediar el resultado sobre fases con las mismas convenciones. Se necesita la ley de transformación de **este tensor**, no basta una etiqueta aislada sin la covariancia indicada.

Tomar una prueba temporal $u\ge0$ suave de integral uno apoyada en $(0,U)$ y una espacial $v\ge0$ suave de integral uno en la bola de radio $r>0$. El tiempo adicional de separación de la inserción y su reflejo es $t$. Para $h>0$ fijo, poner

$$
 \mathcal I(t)=C(t)-2C(t+h)+C(t+2h).
$$

A corte fijo en un toro par es la información de Fisher que llega a las dos paredes al perturbar dos inserciones con signos contrarios. Aquí $C$ y $\mathcal I$ son los límites a separaciones físicas fijas. No se necesita una medida de probabilidad clásica en el continuo.

**Resultado.** Para $P=1/(2r)$, $d_0=2U+2h+2r$, $G_8(T,P)=\int_0^P E^7e^{-TE}\,dE$ y para todo $b>0$,

$$
 \boxed{\mathcal I(t+b)\le
 \frac{G_8(t+d_0+b,P)}{G_8(t+d_0,P)}\,\mathcal I(t).} \tag{1}
$$

En particular, si la respuesta no es idénticamente cero,

$$
 \limsup_{t\to\infty}\frac{\mathcal I(2t)}{\mathcal I(t)}\le2^{-8}=\frac1{256}.
$$

Para todo $q>1/256$ hay un umbral común, calculable a partir de $u,v,h,q$, a partir del cual $\mathcal I(2t)\le q\mathcal I(t)$. También se obtiene $\mathcal I(t)=O(t^{-8})$. A incremento físico **fijo** el lado multiplicativo de (1) es $1-8b/t+O(t^{-2})$. Es la distinción fundamental para la brecha. Duplicar la separación indefinidamente produce una potencia.

## 2. La medida de $T_{00}$

Con $E=p^0$, $k=|\mathbf p|$, $s=E^2-k^2$, la medida espectral positiva del canal adopta la forma

$$
 d\mu_{00,00}=\int_{[0,\infty)} \rho(ds)\,
      k^4\,\frac{d^3\mathbf p}{2\sqrt{k^2+s}},
 \qquad E=\sqrt{k^2+s} . \tag{2}
$$

La igualdad se entiende al integrar funciones de $E,\mathbf p$ y absorbe las constantes de Fourier en $\rho$. Puede haber átomos. El término en el vértice $p=0$ desaparece al tomar la diferencia temporal. Como antecedente, véase la [descomposición de las densidades espectrales del tensor, Karateev, §3](https://arxiv.org/pdf/2012.08538#page=20).

Para $s>0$ se desintegra la medida matricial positiva por las órbitas de Lorentz. Una forma de justificar esta operación es usar la traza de la matriz multiplicada por un peso integrable estrictamente positivo, desintegrar por $p^2$ y deshacer el peso. En cada órbita no trivial, covariancia y transitividad dan una densidad con respecto a la medida invariante, transportada desde una forma positiva en un punto y fija por su estabilizador. En efecto, promediar las transformadas de la medida con una función suave compacta de integral uno en el grupo, incluyendo la acción inversa en los índices, la deja fija y regulariza en la órbita. Se puede imponer covariancia primero para un subgrupo numerable denso y luego por continuidad en las pruebas. En reposo la conservación anula toda componente temporal. Tras un impulso la componente $00$ viene de la contracción espacial doble en la dirección del movimiento con factor $k^2/s$. Su norma cuadrada es una constante no negativa sobre esa esfera por rotaciones, por $k^4/s^2$. Se incorpora $s^{-2}$ en $\rho$.

**Control de la órbita nula.** En un momento nulo no cero, la matriz positiva es invariante por el grupo pequeño. Sobre su imagen la acción es unitaria para alguna métrica positiva, pues $M=RMR^*$ implica que $M^{-1/2}R M^{1/2}$ es unitaria sobre la imagen. Las rotaciones nulas son unipotentes en los tensores finitos. Por tanto actúan trivialmente allí. Por conservación los dos índices están en $p^\perp$. En la base $p,e_1,e_2$ de ese espacio las rotaciones nulas actúan como $e_i\mapsto e_i+a_i p$. La invariancia para todo $a$ de un tensor simétrico elimina las componentes $e_i e_j$ y $p e_i$. Queda sólo $p p$, cuyo cuadrado en $00$ da $E^4=k^4$. Esta posibilidad se incluye con un átomo en $s=0$. El [preprint de diciembre sobre el anillo quiral, §7](https://arxiv.org/pdf/2612.20720v2#page=15) también distingue la forma longitudinal del tensor sobre el cono nulo.

La finitud local de $\rho$ cerca de cero se obtiene probando (2) en un anillo $1<k<2$ y con $E$ en un compacto algo mayor. La positividad impide compensar masa infinita de diferentes órbitas. No se presupone una brecha ni una densidad suave en $s$.

## 3. Desigualdad monótona

Escribir $\mathcal U(E)=\int u(\tau)e^{-\tau E}d\tau$ y

$$
 A(k)=\int_{S^2}|\widehat v(k\omega)|^2\,\frac{d\omega}{4\pi}.
$$

Con $k^2 dk/(2E)=k\,dE/2$, (2) da, salvo una constante positiva,

$$
 \mathcal I(t)=\int_0^\infty e^{-tE}
 \mathcal U(E)^2(1-e^{-hE})^2
 \int_{[0,E^2]} (E^2-s)^{5/2} A(\sqrt{E^2-s})\,\rho(ds)\,dE .
 \tag{3}
$$

A continuación se conservan los signos y la orientación del cociente.

* $e^{2UE}\mathcal U(E)^2$ es creciente en sentido amplio. También lo es $e^{2hE}(1-e^{-hE})^2/E^2$ porque $(1-e^{-hE})/E=\int_0^h e^{-zE}dz$.
* Para dos puntos independientes $X,Y$ de densidad $v$, $A(k)$ es el promedio de $\cos(k\omega\cdot(X-Y))$. Si $k\le P$, entonces $A(k)\ge\cos 1>1/2$. Por $|\sin z|\le|z|$ y el promedio angular $\mathbb E_\omega(\omega\cdot z)^2=|z|^2/3$, se tiene $|A'(k)|\le 4 r^2 k/3$. Para $s$ fijo y $\sqrt s\le E\le P$ resulta $|\partial_E\log A(\sqrt{E^2-s})|\le(8/3)r^2 E\le4r/3$. Se puede usar $2r$ como cota. El límite en $k=0$ se entiende por continuidad.
* $(1-s/E^2)_+^{5/2}$ es no decreciente en $E$ para todo $s\ge0$.

Así, en $(0,P)$ el integrando completo de (3) se escribe $E^7 e^{-(t+d_0)E} L(E)$ con $L\ge0$ no decreciente. Para la ley de probabilidad proporcional a $E^7 e^{-(t+d_0)E}$ en ese intervalo, la covarianza de $L$ con $e^{-bE}$ es no positiva. Se demuestra tomando dos copias independientes y multiplicando las diferencias de ambas funciones. Esto da (1) para la parte baja. Toda la parte de energías $E\ge P$ tiene cociente a lo sumo $e^{-bP}$, inferior al de referencia, por lo que añadirla sólo mejora la desigualdad. Si la parte baja es cero se aplica directamente esta última observación.

Finalmente $G_8(T,P)=7!T^{-8}[1-e^{-TP}\sum_{j=0}^7(TP)^j/j!]$. Con $b=t$ se obtiene la cota de duplicación. La cota absoluta en potencia se sigue de (1) comparando con un tiempo inicial fijo. Con una segunda diferencia en la **inserción**, el mismo argumento usa $G_{10}$ y $d_0=2U+4h+2r$. Aumentar el orden de la diferencia cambia el observable y no prueba tasa exponencial para una prueba fija.

## 4. Intento de refutación y saturación exacta del exponente

Tomar un escalar libre sin masa $\phi$ en cuatro dimensiones y su tensor normal ordenado. Añadir el término local de mejora

$$
 \ell(\partial_\mu\partial_\nu-\eta_{\mu\nu}\Box)\phi,\qquad \ell\ne0 .
$$

El término es simétrico, hermítico e idénticamente conservado. Su componente $00$ es un laplaciano espacial, así que su contribución a la carga integrada contra el conmutador de una palabra local es cero por localidad. El término lineal y el tensor cuadrático no interfieren en la función de dos puntos, por anulación de momentos impares del vacío gaussiano. El término lineal da exactamente una contribución de órbita nula en (2), es decir $c E^5 dE$ antes del suavizado y las diferencias. Para $u,v$ normalizadas la respuesta resulta asintótica a $c h^2 7! t^{-8}$. La parte cuadrática decrece como $t^{-10}$ tras la diferencia. Por tanto se alcanza $1/256$ en la duplicación sin brecha, aun conservando la acción de la carga.

Este ejemplo tiene otro contenido de campos y permite un término de mejora que puede estar excluido por la normalización de Yang–Mills. Establece la optimalidad bajo las hipótesis generales usadas en (1). Incluso sin agregarlo, Maxwell libre da cociente de duplicación $2^{-10}$ y carece de brecha.

## 5. Corrección a la prueba espacial del expediente anterior

En una fase donde se ha identificado la representación tensorial completa, (2) permite retirar el techo artificial $\pi/(3r)$ de la estimación de masa. Para cualquier $s$ fijo y todo $\eta>0$, una bola pequeña de momentos $k>0$ satisface $\sqrt{k^2+s}<\sqrt{s}+\eta$ y $A(k)>0$. El factor $k^4$ es pequeño pero estrictamente positivo fuera del origen. Integrar primero en un intervalo de $s$ con masa positiva demuestra que el borde visible por esta **misma** prueba vale $\inf\{\sqrt{s}:s\in\operatorname{supp}\rho\}$. La afirmación sigue siendo cierta en la órbita nula. El factor temporal de diferencia elimina sólo energía exactamente cero. Si sólo se sabe que la etiqueta es una densidad sin la ley tensorial de Lorentz, se conserva la versión anterior con el techo espacial.

En particular, una contracción a incremento fijo $b$ con margen común $q<1$ en tiempos arbitrariamente tardíos daría $m_H\ge-\log q/(2b)$ bajo la identidad de carga. En cambio (1) sólo da una contracción a incremento proporcional a la distancia. El orden de límites y el paso de una mezcla a cada fase son los de [NOTA](NOTA.md) y [COCIENTE](COCIENTE.md).
