# Cambiar la fuente sin cambiar el objetivo a momento cero

[Dictamen](TRANSPORTE_Z.md) · [Límite temporal](HAMILTON_Z.md) · [Cancelación de acción](FUERZA_Z.md)

En todos los cocientes tomar $Q$ como la señal reflejada con segunda diferencia en cada mitad, $D(t)=Q(t/2)Q(3t/2)/Q(t)^2$. En malla usamos $t=2n$. Se supondrá valor positivo de la señal central. La variación estudiada es $\log(D_{\rm fin}/D_{\rm inicio})$. Por positividad de las medidas de transferencia, $D\ge1$. El presupuesto solicitado es $\log(21/16)\simeq0,271934$.

## 1. Dos fuentes

Tomar el candidato anterior $X=-P_1+P_2+P_3+U_1-U_2-U_3$ en el momento espacial cero. $P_i$ es la traza de la plaqueta espacial normal a $i$, $U_i$ la de la plaqueta temporal en dirección $i$. Sobre una celda 4D usar ahora la diferencia de las contribuciones en planos $12,13$ y $02,03$. En cada plano promediar las cuatro caras paralelas de la celda. Tras la suma sobre el espacio y la división por $L^{3/2}$ la expresión es
$$
 Y=\tfrac12[(P_2+P_3)(0)+(P_2+P_3)(1)]-(U_2+U_3)(0).
$$
Los símbolos de la derecha representan sumas espaciales normalizadas. Centrar con el vacío y reflejar la banda entera. Así se conservan las simetrías del centro de celda. Esta combinación transforma como una diferencia de componentes diagonales. La parte común a todas las diagonales se cancela.

En la teoría límite la conservación implica que $T_{00}$ tiene valor nulo sobre el vacío a momento espacial cero y masa positiva. El vértice se elimina por diferencias y la contribución de la órbita nula se anula como en [REPOSO_V](REPOSO_V.md). Por ello $T_{11}$ y $T_{11}-T_{00}$, con el signo que corresponda al continuar la coordenada temporal, dan la misma señal de reposo. Una constante multiplicativa común desaparece en $D$. **La discreción no tiene por sí sola esa identidad.** Para identificar la señal límite de $Y$ hace falta demostrar la correspondencia de la inserción con el tensor normalizado, incluidos posibles términos de mezcla, contacto, ventana y divergencia. No se infiere de la simetría sola.

## 2. Cota válida para cualquier medida de transferencia con suficiente peso en el borde

Sacar de cada momento la potencia del autovalor de borde $x_*$ y escribir $z=(x/x_*)^n\in[0,1]$. En tiempo continuo es $z=e^{-t(E-M)/2}$. Sean $w>0$ el peso en $z=1$ y $r$ el peso restante. Escribir $A,B,C$ para los momentos de órdenes 1, 2, 3 de esta medida, incluido $w$. Entonces
$$
  D-1=\frac{C(A-2B+C)-(B-C)^2}{B^2}
      \le\frac{4r}{27w}.
$$
Se usó $C\le B$, $B\ge w$ y $4-27z(1-z)^2=(1-3z)^2(4-3z)\ge0$. Es válida también para una cola continua. Por tanto

* Si $r\le w$, $D\le31/27$.
* Si $13r\le27w$, $D\le17/13<21/16$. Basta que la fracción de peso inicial de borde sea al menos $13/40$.

Las dos cotas se verifican para funcionales positivos truncados en [Presupuesto.lean](Presupuesto.lean). La hipótesis cuantitativa es suficiente y puede ser excesiva en el continuo. Si la masa total en tiempo cero diverge, se necesita un desplazamiento positivo antes de definir esos pesos.

## 3. Aplicación al rectángulo de acoplamiento fuerte

Usar el análisis uniforme de [WILSON_V](WILSON_V.md) y [el anexo](BANDA_UNIFORME.md). Tomar lados pares $L\ge8$ y vacío temporal primero. La respuesta centrada de la mitad nueva es $\frac12(I+T)(P_2+P_3)$ menos la respuesta condicional de $U_2+U_3$. Esta última tiene norma $o(1)$ uniforme al tender los inversos espacial y temporal a cero. En el subespacio centrado $\|T\|=o(1)$. La amplitud espacial se reduce por tanto al vector $(0,1,1)/2$ en la base libre. El peso escalar es $1/3+o(1)$ y el total $1/2+o(1)$. La fracción escalar tiende a $2/3$. Para la fuente anterior era $1/9$.

El intercambio no abeliano en el enlace común y el cubo cerrado sitúan el escalar en el borde inferior de energía. Con los umbrales de acoplamiento suficientemente pequeños el resto pesa menos que el escalar. El filtro $x^{2d}(1-x^h)^4$ es creciente para $0\le x\le1/3$ y $d,h\ge1$ por [WILSON_V §2](WILSON_V.md). Se concluye $D_Y\le31/27$ y por tanto el presupuesto para **cualquier par de extremos** en ese régimen, sin variar la fuente de un extremo al otro. Esta es una deducción de manuscrito que usa el resultado previo de banda. El argumento de [HAMILTON_Z](HAMILTON_Z.md) no requiere el signo de la separación.

## 4. Contraejemplo a exigir el presupuesto en todos los intervalos para X

Mantener fija la combinación $X$, $d,h\ge1$ fijos, una sección par $L\ge8$ y vacío temporal. En la diagonal isotrópica $s=B=\beta\downarrow0$, la separación escalar–doblete en energías de malla es
$$
 \delta(\beta)=12(\beta^2r_B^2/16+\beta^4/256)+o(\beta^4)
             =3\beta^4/32+o(\beta^4),\quad r_B=I_2(B)/I_1(B).
$$
Es el desarrollo de [WILSON_SOLAPAMIENTO §§2–4](WILSON_SOLAPAMIENTO.md), usando $r_B\sim B/4$. El coeficiente $24r_B^4$ ya aparece por diferencia de (2.14) y (2.15) de [Langelage y colaboradores](https://arxiv.org/pdf/0710.0512#page=4). Las series publicadas corroboran el coeficiente. La justificación del resto a volumen fijo viene de la perturbación aislada del expediente.

En el momento cero sólo quedan las tres orientaciones en la banda. El peso del doblete dividido por el del escalar tiende a 8. Tras el filtro sigue siendo así porque el cociente de sus autovalores tiende a 1 y ambos tienden a cero. En unidades del peso escalar filtrado la masa de los demás modos es acotada, por el Gram y la monotonía del filtro. Sus cocientes de transferencia están uniformemente separados de 1. Por tanto, si $n\to\infty$ y $n\delta(\beta)\to u$, queda
$$
       D_X(2n)\longrightarrow F(e^{-u}),\qquad
       F(z)=\frac{(1+8z)(1+8z^3)}{(1+8z^2)^2}.
$$
Evaluar a los mismos $n$ los dos extremos crecientes
$$
       \beta_0(n)=n^{-1/2},\qquad
       \beta_1(n)=\left(\frac{32\log6}{3n}\right)^{1/4}.
$$
El primer cociente tiende a 1 y el segundo a $F(1/6)=196/121$. Entonces
$$
          \log(D_1/D_0)\to\log(196/121)>\log(21/16).
$$
El margen tolera incluso $D_0\le17/16$ y errores relativos de $1/32$ en los tres momentos del extremo final respecto del modelo de dos niveles. La comparación racional aparece en Lean. Por convergencia a período temporal infinito, la violación estricta persiste para períodos finitos suficientemente largos para cada $n$.

Opus propuso además $F(1/4)=3/2$ y la cota $F<13/8$. Se verifica multiplicando por el denominador y usando
$$
 25(1+8z^2)^2-320z(1-z)^2
       =(40z^2-4z)^2+(32z-5)^2.
$$
Esto corresponde al modelo de dos niveles. No se extrapola su validez a otros espectros. Un cociente que supera el presupuesto en una banda intermedia puede bajar de nuevo.

**Qué quedó refutado.** La universalidad sobre subintervalos de $\beta$ para $X$ falla sin ajustar el operador con el tiempo. Ambos extremos aquí van a cero. El contraejemplo no usa un inicio fijo ni un extremo final en el continuo isotrópico. Tampoco se puede saltar de $X$ a $Y$ a media integración de la acción sin contar la variación de la fuente.
