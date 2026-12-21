# Una obstrucción para medir el solapamiento en la trayectoria física

[Dictamen](SOLAPAMIENTO.md) · [Descomposición de la pérdida](GIRO_WILSON.md)

Se puede excluir una vía natural para la desigualdad (P+). Guardar todas las holonomías **sin suavizar** de una malla gruesa ordinaria en las dos paredes puede perder la señal entera. Esto incluye cualquier función de esas holonomías, aun si se escoge de forma óptima en $L^2$. La prueba trabaja directamente con la acción de Wilson, sin expansión en acoplamiento pequeño. Es una estimación de pérdida de información para una subálgebra. Una cota superior de este tipo no contradice (P+) para las paredes completas.

## 1. Enunciado finito

Usar un grupo de Lie compacto conexo $G$ de dimensión $d$ con una representación unitaria finita fija. Tener un conjunto de $N$ caminos orientados de las paredes, con productos ordenados $Y_1,\ldots,Y_N$. Exigir que se puedan seleccionar en cada camino al menos $m\ge 2$ enlaces que se recorren una vez, que no pertenezcan a ningún otro camino, y que **ninguna plaqueta contenga dos enlaces seleccionados** en toda la selección. Sea $\mathcal R$ la información de todos los enlaces salvo los elegidos. Sea $\beta$ el mayor coeficiente de una traza real normalizada en el peso de Wilson. Existen $c,C>0$ independientes de corte, acoplamiento, volumen y caminos tales que, con

$$
 \eta=C(1+\beta)^{d/2}\exp[-c(m-2)/(1+\beta)],\qquad
 \delta=(1+\eta)^N-1 ,
$$

la densidad condicional conjunta respecto a Haar producto cumple

$$
       \big\|p_{Y\mid\mathcal R}-1\big\|_\infty\le\delta . \tag{11}
$$

En particular, si $F$ es una fuente interior real de media cero, medible en $\mathcal R$, para $\delta<1$,

$$
 \big\|\mathbb E[F\mid Y]\big\|_{L^2} \le
       \frac{\delta}{1-\delta}\mathbb E|F| . \tag{12}
$$

Las paredes completas contienen más información que $Y$. No se condiciona simultáneamente al observador de (12) en los otros enlaces de la pared. Hacerlo invalidaría la deducción de pérdida total para ese observador ampliado.

## 2. Una desigualdad de representación uniforme en el entorno

Fijada $\mathcal R$ las variables elegidas son independientes por la hipótesis sobre plaquetas. Cada una tiene densidad $p=e^V/Z$ respecto a Haar. Para una métrica biinvariante fija, las derivadas de orden dos de $V$ en norma de operador están acotadas por $C_0\beta$. En cuatro dimensiones concurren a lo sumo seis plaquetas ordinarias por enlace, cada traza es una función lisa con multiplicadores unitarios en un compacto. Por Taylor en un máximo e integración en la bola de radio $c_0/\sqrt{1+\beta}$,

$$
             \|p\|_\infty\le C_1(1+\beta)^{d/2}.
$$

Además, por integración por partes,
$\int |\nabla\log p|^2 p=-\int(\Delta V)p\le C_2\beta$.
Una traslación izquierda por $g$ a distancia $l$ de la identidad cambia $p$ en norma $L^1$ a lo sumo $l\|\nabla p\|_1\le l\sqrt{C_2\beta}$. Esto se obtiene integrando a lo largo de una geodésica. Para $l\le c_2/\sqrt{1+\beta}$ las densidades de $U$ y $gU$ tienen masa común al menos $1/2$.

Para cualquier representación irreducible unitaria no trivial $\pi$, sea $r=\|\int\pi(U)p(U)dU\|_{\rm op}$. Tomar vectores unitarios $v,w$ con $\mathbb E\pi(U)v=rw$, siendo inmediato el caso $r=0$. Se tiene

$$
  \int\|\pi(U)v-w\|^2p(U)dU=2(1-r).
$$

Bajo la ley trasladada se tiene la misma igualdad con $\pi(g)w$ en lugar de $w$. Integrar la desigualdad triangular cuadrática contra el mínimo de ambas densidades da $\|\pi(g)w-w\|^2\le16(1-r)$ en la bola indicada. Por conexidad y diámetro acotado, cada elemento de $G$ es producto de a lo sumo $C_3\sqrt{1+\beta}$ elementos de la bola. Por unitariedad, telescopar y después promediar el cuadrado bajo Haar da

$$
 2=\int_G\|\pi(g)w-w\|^2dg\le16 C_3^2(1+\beta)(1-r).
$$

Se ha probado un déficit de al menos $c/(1+\beta)$ para **todas** las representaciones no triviales. No se usó que los transportes intermedios conmutasen ni que la ley de un enlace fuese central. El argumento también vale al tomar inversas o multiplicar a izquierda y derecha por elementos fijos.

## 3. Del producto ordenado a cualquier lectura de la red

Condicionada $\mathcal R$, cada camino es convolución ordenada de al menos $m$ leyes con traslaciones fijas entre ellas. La convolución por cada ley contrae la parte de media cero de $L^2(G)$ por el factor anterior, por Peter–Weyl y submultiplicatividad de la norma de las matrices de Fourier. Reservar el primer y último factor para la desigualdad $L^2*L^2\to L^\infty$ y centrar. Ambos tienen norma $L^2$ a lo sumo $C(1+\beta)^{d/4}$. Esto da $\eta$ para una trayectoria. La independencia condicional de los caminos en sus variables aleatorias restantes da (11) al multiplicar las densidades. Si se usan más de $m$ enlaces el resultado sólo mejora.

Para (12), la densidad marginal es al menos $1-\delta$ y el numerador de Bayes es $\mathbb E[F(p_{Y\mid\mathcal R}(y)-1)]$ por centrado. La cota es incluso uniforme en $y$. Consecuentemente cualquier observable de $Y$ con norma cuadrática uno tiene correlación con la fuente acotada por el lado derecho de (12). La estimación permite tomar trazas de caminos cerrados que se componen de los segmentos observados y también funciones no lineales de toda la red.

## 4. Aplicación y frontera de la refutación

Una malla cúbica recta en ambas paredes, de paso $\ell$ enlaces microscópicos y con segmentos entre vértices consecutivos, admite la selección con $m\ge \ell-2$ para $\ell\ge4$ y paredes suficientemente separadas. Basta omitir los enlaces de los extremos. Dos enlaces colineales sucesivos no comparten plaqueta. Las rectas paralelas están separadas y las perpendiculares sólo pueden crear conflicto cerca de los vértices. El período se toma compatible con la subdivisión.

En un toro de tamaño físico fijo con $n=1/a$ y $\beta=O(\log n)$, si $N$ es a lo sumo polinómico y $\ell/(\log n)^2\to\infty$, $\delta$ cae más deprisa que cualquier potencia de $1/n$. Esto incluye mallas de paso físico fijo y muchas mallas cuyo paso físico tiende a cero. La conclusión vale antes del límite de volumen, sin imponer uniformidad en el prefactor del ajuste respecto de ese volumen. Para la referencia al ajuste, véase [la documentación previa sobre el límite](FUENTES.md) y [la descripción de la construcción](https://alexisdpc.github.io/yang-mills/references/assessment-1-2026-11-10.pdf).

* Para cualquier fuente interior acotada por una potencia de $n$, incluso una suma polinómica de trazas locales con coeficientes polinómicos y logarítmicos, la contribución de $Y$ a la norma cuadrada de la respuesta tiende a cero. En una etiqueta distinta se debe verificar $\delta\,\mathbb E|F|\to0$. No basta que tenga norma OS finita.
* Para dos respuestas $f_0,f_t$ de las paredes completas y su proyección $P_Y$, la contribución $\langle P_Y f_0,P_Y f_t\rangle$ tiende a cero en las mismas condiciones, por Cauchy–Schwarz. Si los límites de ambas normas son positivos, también desaparece su contribución al coseno normalizado. El producto cruzado de las partes ortogonales es entonces el que lleva el solapamiento.
* El resultado no excluye caminos suavizados por flujo, promedios con información transversal, una red de enlaces microscópicos completos o una renormalización cuya norma ordinaria crezca demasiado. Una función de $Y$ multiplicada por una constante grande sigue sometida a la cota tras normalizar su norma. Una variable obtenida suavizando los **enlaces antes de multiplicarlos** ya no tiene por qué ser función de $Y$.

Una objeción natural es que la teoría abeliana también pierde información en líneas desnudas. Es correcta. La estimación es compatible con ambos tipos de grupo. Para encontrar el efecto diferencial no abeliano en la trayectoria física se necesita información que sobreviva al promedio transversal. En el régimen controlado del [cálculo de banda](WILSON_SOLAPAMIENTO.md) sí intervienen los pesos de los canales de color.

## 5. Antecedente directo

La idea de condicionar en enlaces de un lado ya aparece en [Chatterjee, lema 12.3, pp. 32–33](https://arxiv.org/pdf/2006.16229#page=32), que demuestra una cota de perímetro para la esperanza de un lazo rectangular y remite a [Simon y Yaffe](https://www.sciencedirect.com/science/article/pii/0370269382908152). En esta nota se necesita el control de la densidad conjunta condicional, en todas las representaciones no triviales a la vez y con dependencia explícita del acoplamiento para pasar al ajuste logarítmico. No se atribuye prioridad por esa formulación.
