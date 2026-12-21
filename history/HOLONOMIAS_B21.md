# Wilson SU(2) en 4D · Obstrucción a constantes uniformes en acoplamiento

[Dictamen](WILSON_B21.md) · [Versiones y antecedentes](FUENTES_B21.md)

**Resultado de manuscrito para revisión.** En un toro periódico de lado entero fijo $L\ge3$ sin seleccionar sector de centro, tomar
$$
 d\mu_\beta=Z_\beta^{-1}e^{-\beta V}\,dU,\quad
 V=\sum_p(1-\tfrac12\operatorname{Tr}U_p).
$$
Haar producto normalizada y métrica producto fija de esferas unitarias por enlace. Un cambio constante de métrica sólo cambia constantes. Si $N=L^4$, $P$ es la media traza de una holonomía fundamental recta no contráctil y $g=1-P^2$, al crecer $\beta$,
$$
 Z_\beta\asymp_L \beta^{-3(3N-3)/2-3}\log\beta,\qquad
 \mathbb E_\beta g\asymp_L\mathbb E_\beta g^2\asymp_L\frac1{\log\beta}. \tag{B10}
$$
Consecuencias para las mejores constantes con el gradiente riemanniano de enlaces:
$$
 \operatorname{Var} f\le C_P\,\mathbb E|\nabla f|^2
      \ \Rightarrow\ C_P\gtrsim_L\log\beta
       \quad\text{en funciones de calibre invariantes},
$$
$$
 \operatorname{Ent}(f^2)\le C_{\rm LS}\,\mathbb E|\nabla f|^2
      \ \Rightarrow\ C_{\rm LS}\gtrsim_L\log\log\beta
       \quad\text{incluso restringiendo a invariancia adicional bajo el centro}. \tag{B11}
$$
Son cotas sobre una difusión en el espacio de configuraciones. No son cotas sobre el hamiltoniano de transferencia física. Todas las constantes de comparación pueden depender de $L$.

## 1. Reducción directa a cuatro holonomías

Fijar el árbol generador contenido en el cubo de enlaces que no cruzan los cortes periódicos. Elegir el árbol de modo que contenga los cuatro segmentos axiales de longitud $L-1$ desde el origen. No forman ciclo y pueden completarse. Por cambios de variables de Haar fijar a la identidad los enlaces del árbol, dejando $4N-(N-1)=3N+1$ variables Haar independientes antes de pesar por la acción. No se fija la conjugación en el origen.

Cuatro variables $G_i$ son los enlaces de cierre de los segmentos, o equivalentemente holonomías axiales basadas. Denotar las otras $d=3N-3$ por $U_e$. Sea $U_e^*(G)$ la configuración de referencia que pone identidad en todos los enlaces interiores y $G_i$ en cada enlace positivo que cruza el corte $i$. Con distancia cordal de cuaterniones unitarios poner
$$
 R=\sum_{e=1}^d |U_e-U_e^*(G)|^2,\qquad
 W=\sum_{i<j}|G_iG_j-G_jG_i|^2 .
$$
Existen $c_L,C_L>0$ con
$$
 c_L(R+W)\le V\le C_L(R+W). \tag{B12}
$$
Para la cota derecha, en la referencia las plaquetas son identidad o conmutadores. Cambiar los enlaces cuesta como máximo la suma de sus distancias por invariancia bilateral. Usar $|U_p-1|^2=2(1-\tfrac12\operatorname{Tr}U_p)$ y elevar al cuadrado.

Para la otra cota, leer cada enlace fuera del árbol como un lazo basado siguiendo el árbol hasta sus extremos. Si no atraviesa corte es contráctil. Si atraviesa el corte $i$, concatenar el inverso del lazo axial $i$ da un lazo contráctil. También lo es el conmutador de dos lazos axiales. El 2-esqueleto del toro celular tiene grupo fundamental $\mathbb Z^4$, pues adjuntar las celdas de dimensión superior no lo cambia. Cada uno de esos lazos fijos es por tanto producto finito de conjugados de bordes de plaquetas y sus inversos, como identidad de palabras en el grafo. La distancia a uno del producto está acotada por la suma de las distancias de esas plaquetas. Cauchy–Schwarz y finitud de la lista para $L$ fijo prueban (B12). No hace falta aproximar por una teoría de matrices pequeña.

Para observables no negativos de $G$, integrar las restantes variables da cotas arriba y abajo por constantes por $\beta^{-3d/2}$ veces las integrales con peso $e^{-c_L\beta W}$ y $e^{-C_L\beta W}$ respectivamente. Cada factor gaussiano cordal integrado en $S^3$ vale entre dos múltiplos de $\beta^{-3/2}$, uniformemente en el centro. Es importante comparar por separado numerador y partición.

## 2. La potencia crítica y el logaritmo

Escribir $G_i=(s_i,v_i)$, $s_i^2+|v_i|^2=1$, de modo que $W=4\sum_{i<j}|v_i\times v_j|^2$. Para Haar el vector $v_i$ tiene densidad proporcional a $(1-|v_i|^2)^{-1/2}$ en la bola unidad y las direcciones son uniformes. Tomar $R_0=\max_i |v_i|$. Para todo $b>0$ fijo se demostrará
$$
 \int e^{-b\beta W}dG\asymp_b\beta^{-3}\log\beta,\qquad
 \int R_0^2 e^{-b\beta W}dG\lesssim_b\beta^{-3},\qquad
 \int |v_1|^4 e^{-b\beta W}dG\gtrsim_b\beta^{-3}. \tag{B13}
$$

**Cota superior.** En $R_0\le\beta^{-1/4}$ el volumen de cuatro bolas tridimensionales es $O(\beta^{-3})$. En el resto elegir el índice máximo, de radio $r$. Retener sólo sus tres productos vectoriales con los demás. Para otra variable de radio $u\le r$, la integración angular cuesta a lo sumo $C_b\min(1,1/(\beta r^2 u^2))$, integrando $e^{-4b\beta r^2 u^2(1-z^2)}$ con $z$ uniforme en $[-1,1]$ y usando $1-z^2\ge 1-|z|$. Por tanto cada una de las tres variables cuesta a lo sumo
$$
 \frac{C_b}{\beta r^2}\int_0^r\frac{du}{\sqrt{1-u^2}}
   \le\frac{C_b'}{\beta r}.
$$
El máximo aporta $C r^2 dr/\sqrt{1-r^2}$. Queda a lo sumo $C_b''\beta^{-3}\int_{\beta^{-1/4}}^1 dr/(r\sqrt{1-r^2})$. Con el factor $R_0^2$ desaparece la divergencia logarítmica.

**Cota inferior.** Tomar $|v_1|=r$ entre $2\beta^{-1/4}$ y $1/4$. En las otras tres bolas usar la dirección de $v_1$. Restringir cada componente paralela a $[r/4,r/2]$ y cada radio perpendicular a $c/(\sqrt{\beta}r)$ como máximo, con $c>0$ pequeño fijo. Los tres productos cruzados con $v_1$ son $O(\beta^{-1/2})$ y los demás también, pues el producto de dos radios perpendiculares es $O(1/(\beta r^2))=O(\beta^{-1/2})$. El peso está acotado inferiormente por una constante y cada cilindro tiene volumen comparable a $1/(\beta r)$. Multiplicando por $r^2dr$ queda $c_b\beta^{-3}dr/r$. Esto prueba la primera cota inferior. Restringiendo $r$ a $[1/8,1/4]$ se obtiene la tercera, incluso con el peso $|v_1|^4$. De (B12) y (B13) sale (B10) porque $g=|v_1|^2$.

## 3. Dos pruebas contra la uniformidad

La transformación central que invierte los enlaces que atraviesan el primer corte conserva la acción y cambia $P$ por $-P$. Luego $\mathbb EP=0$ y $\operatorname{Var}P=1-\mathbb E g\to1$. Cada uno de los $L$ enlaces del lazo actúa sobre la holonomía por una isometría con los demás fijos. Por la fórmula para una coordenada en la esfera,
$$
 |\nabla P|^2=L(1-P^2)=L g .
$$
Esto prueba la primera parte de (B11). Una desigualdad log-Sobolev uniforme para todas las funciones invariantes de calibre también implicaría Poincaré por expansión alrededor de la constante.

Para descartar que baste exigir neutralidad bajo el centro, usar directamente $g=1-P^2$, invariante bajo todos los cambios globales de centro. Su energía es a lo sumo $4L\mathbb E g$. Si $m=\mathbb E g^2$, por $0\le g\le1$ y $-g^2\log(g^2)\le(2/e)g$,
$$
 \operatorname{Ent}(g^2)
 \ge m\log(1/m)-(2/e)\mathbb E g
 \gtrsim_L\frac{\log\log\beta}{\log\beta}.
$$
Esto prueba la segunda parte. La neutralidad no convierte al lazo en un observable de soporte contráctil.

## 4. Límites y antecedentes

[Asano y Nishimura, JHEP 2023](https://arxiv.org/abs/2303.01008) ya estudian el comportamiento logarítmico de los modos cero y las líneas de Polyakov en SU(2) mediante el modelo efectivo y cálculos numéricos. No se atribuye novedad al mecanismo. La prueba de comparación presentada aquí debe revisarse independientemente.

Las cotas contradicen una lectura uniforme a la vez en todo $\beta$ suficientemente grande y todos los toros de la antigua [v2 de Eriksson, teorema 1.1(i)](https://ai.vixra.org/pdf/2602.0041v2.pdf#page=3) con métrica fija. Su [ficha de v4 del 31 de julio de 2026](https://ai.vixra.org/abs/2602.0041) ya limita la propuesta a una reducción condicional. No se imputa a esa versión una prueba incondicional. (B11) no excluye constantes dependientes de $\beta$, selección de sector, otra geometría, restricciones a funciones locales, ni una desigualdad sólo a lo largo de $L=L(\beta)\to\infty$. No se usa como refutación de (15).
