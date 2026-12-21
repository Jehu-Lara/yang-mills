# Una cota de solapamiento para una fuente local de Wilson en cuatro dimensiones

[Dictamen y límites](SOLAPAMIENTO.md) · [Control analítico uniforme](BANDA_UNIFORME.md) · [Pruebas auxiliares](prueba_solapamiento.py)

**Proposición para revisión independiente.** En unidades de malla, tomar SU(2) fundamental con peso de Wilson $\exp[(B/2)\sum_{p\ {\rm temporal}}\chi_p+(s/2)\sum_{p\ {\rm espacial}}\chi_p]$, $\chi_p=\operatorname{Tr}U_p$ real. La sección es un toro cúbico de lado par $L\ge 8$. Se toma la longitud temporal infinita a $L$ fijo, desde toros pares. Se permiten los siguientes dos regímenes.

1. $B>0$ fijo y $0<s<s_0(B)$.
2. $0<B<B_0$ y $0<s<s_0$, con umbrales comunes para ese rectángulo, incluida la diagonal $B=s$.

En una esquina espacial $x$ sea $W_x$ la suma de las tres trazas de plaquetas espaciales positivas con origen $x$, menos las tres temporales con origen $x$ que avanzan hacia el futuro. Se puede omitir el segundo sumando o multiplicarlo por cualquier constante real fija, ajustando los umbrales. El representante en la mitad reflejada es su reflexión completa, incluidos los enlaces temporales.

Aplicar a $W$ el laplaciano de diferencias centradas de cuatro coordenadas, trasladar el resultado $d\ge2$ pasos a la mitad positiva y restar su copia $h\ge1$ pasos más tarde. Sean $J_L(n)$ los productos reflejados con hueco adicional $n$ y $\alpha_L(n)^2=J_L(n)^2/[J_L(0)J_L(2n)]$. Por [el cálculo de las dos paredes](CURL_T00.md), son límites de los momentos de la misma señal condicional en dos posiciones. Los enteros $d,h$ son fijos. Poner $r=I_2(B)/I_1(B)$, razón de Bessel modificadas, y $D=s^2(r^2+s^2)$.

Para constantes positivas independientes de $L,n$ y de los parámetros dentro del régimen indicado, con dependencia de $B$ en el primero,

$$
 \boxed{\quad\alpha_L(n)^2\ \ge\ c(1+nD)^{-3/2},\qquad n=0,1,\ldots .\quad} \tag{1}
$$

También se obtiene la misma cota en cualquier límite de esos momentos al crecer $L$ con acoplamientos fijos. En particular se satisface la versión en malla de (P+) para esta fuente en estos regímenes. La demostración usa la acción de Wilson completa en ellos. El teorema no identifica la fuente con el tensor renormalizado del límite de escala. El régimen de $B=s$ grande queda fuera.

## 1. Espacio de estados y reducción a una banda

Por fijación temporal en una tira abierta, o integración de los enlaces temporales como promedio de calibre en los vértices, la transferencia sobre funciones invariantes de los enlaces espaciales es, salvo un escalar,

$$
 T_s=e^{sV/2}K e^{sV/2},\qquad V=\tfrac12\sum_p\chi_p .
$$

$K$ es el producto por enlace de convoluciones centrales con núcleo proporcional a $\exp(B\operatorname{Tr}U/2)$ de integral uno. El promedio de vértices actúa como la identidad en funciones invariantes. Una inserción de traza temporal en un enlace se obtiene diferenciando el núcleo correspondiente antes de restringir a invariantes, con el término constante de normalización. La integración en la frontera temporal de un toro selecciona el estado superior al crecer el período, a volumen espacial fijo. La compacidad y la positividad estricta del núcleo dan simplicidad. Las potencias en los cocientes se normalizan por el autovalor superior.

Sobre espín $j$ el multiplicador de $K$ por enlace es $I_{2j+1}(B)/I_1(B)$ por integración de caracteres con la medida de clase $\frac2\pi\sin^2\theta\,d\theta$. Se ponen $u=I_3(B)/I_1(B)$ y $\lambda=r^4$. Los multiplicadores son positivos y decrecen estrictamente con el índice para $B>0$. Por ejemplo, la fórmula integral de $I_m$ con peso $e^{Bx}(1-x^2)^{m-1/2}$ y derivación logarítmica expresan $I_{m+1}/I_m$ como la media de $x$ bajo ese peso, estrictamente entre 0 y 1.

A $s=0$ el mayor autovalor no constante en el espacio invariante es $\lambda$. Una red de representaciones no triviales no puede tener un extremo de grado uno por la ley de Gauss. El soporte mínimo tiene cuatro enlaces formando una plaqueta. Allí el espín es constante por los entrelazadores bivalentes, y el único estado de espín fundamental es la traza. Esas trazas son ortonormales por Haar. El resto está por debajo o en $\max(r^5,u^4)<\lambda$.

Se emplean los resultados del [anexo de uniformidad](BANDA_UNIFORME.md). Al dividir la transferencia física centrada por $\lambda$ hay una banda aislada alrededor de 1. En la base de trazas proyectadas y ortonormalizadas su matriz $M$ admite un símbolo hermítico de tres orientaciones $M(k)$, $k\in(2\pi/L)\mathbb Z^3$. Los coeficientes y los restos de Taylor poseen cotas uniformes con dos derivadas en el momento. Trabajamos en coordenadas de esquina de las plaquetas o, cerca de cero, en coordenadas de centro relacionadas por una matriz diagonal unitaria. El anexo justifica aplicar expansión local incluso cuando $sL^3$ es muy grande.

## 2. Interacción a través de un enlace

El cálculo de segundo orden tiene antecedentes directos en [Münster, 1985](https://www-library.desy.de/preparch/desy/postpr/1985/desy85-007.pdf), [rStation 13](https://rstation.ai/problems/yang_mills/papers/13) y [rStation 14, §2](https://rstation.ai/problems/yang_mills/papers/14). En los dos últimos la sección abierta tiene dos dimensiones. En el toro espacial tridimensional las caras son dependientes alrededor de cubos, lo que obliga a revisar los órdenes superiores.

Sea $A$ la adyacencia de las plaquetas que comparten un enlace y son distintas. Cada una tiene doce vecinas. Con $f(x)=(1+x)/(1-x)$ se obtiene

$$
 M=I+s^2[a(B)I+b(B)A]+O_B(s^4),\qquad
 b(B)=\frac18\left[\tfrac14 f(r^2)+\tfrac34 f(r^2u)-f(r^4)\right]. \tag{2}
$$

La constante escalar $a$ no se usa. A continuación se comprueba el signo y la normalización.

* Al cambiar signos centrales de los enlaces en dirección $i$ por $(-1)^{\sum_{j<i} x_j}$ se invierte cada plaqueta espacial. Los lados pares hacen periódico el cambio. $K$ no cambia, las trazas cambian de signo simultáneamente. $M$ es par en $s$.
* Si $P$ es la proyección libre de plaquetas, $PVP=0$. El término cuadrático de $T_s$ entre trazas, incluyendo la eliminación de estados exteriores, tiene para cada estado intermedio de autovalor $\nu$ el factor $(\lambda+\nu)/4+(\lambda+\nu)^2/[4(\lambda-\nu)]$ entre dos $V$. Al dividir por $\lambda$ queda $f(\nu/\lambda)/2$. Se obtiene expandiendo las exponenciales y resolviendo a primer orden la ecuación en $1-P$. Normalizar por el vacío sólo cambia la diagonal. Un cambio analítico de base que empieza en la identidad no altera el primer coeficiente no escalar aquí.
* En un término no diagonal $p,q$ los únicos intermedios comunes son el vacío y el producto $\chi_p\chi_q$ descompuesto por espín. En efecto un cambio de signo central de un solo enlace exige que el conjunto de caras con multiplicidad impar sea un ciclo módulo dos. No hay ciclo de una a cuatro caras distintas. Para caras sin enlace común el producto tiene multiplicador $\lambda^2$ y se cancela con el vacío porque $f(1/\lambda)=-f(\lambda)$.
* Para caras vecinas quedan seis enlaces simples y el compartido. Allí $\frac12\otimes\frac12=0\oplus1$. La proyección a espín cero integra el enlace común, produciendo la mitad de la traza del contorno de seis enlaces, de norma cuadrada $1/4$. El producto completo tiene norma uno integrando primero enlaces exclusivos. Restan peso $3/4$ de espín uno y multiplicadores $r^6,r^6u$. Con los dos factores $1/2$ de $V$ se obtiene (2).

**El signo es estricto a todo $B>0$.** Para la ley de un enlace de $K$, $X=\operatorname{Tr}(U)/2$ satisface $\mathbb E X=r$, $\mathbb E X^2=(1+3u)/4>r^2$. Por convexidad y crecimiento de $f$ en $[0,1)$, el promedio de los dos términos supera $f(r^4)$. Para $r\to0$, $u=O(r^2)$ y $b=r^2/16+O(r^4)$. La ganancia se hace pequeña, por lo que (2) por sí sola no cubre la diagonal isotrópica.

## 3. El cubo en el límite temporal de acoplamiento fuerte

Tras extraer $\lambda$, el valor analítico de $M$ en $B=0$ es la matriz de covarianzas de las trazas espaciales bajo la medida tridimensional $e^{sV}dU/Z$. En efecto, en el cociente por constantes $K$ sólo conserva al orden $r^4$ las trazas. Si $w=e^{sV}$ y $m(g)=\int wg/\int w$, la expansión del cociente $K(wg)/K(w)$ al orden $r^4$ tiene parte no constante $\sum_p\chi_p\,m[\chi_p(g-m(g))]$. La corrección del vacío derecho de la transferencia no simétrica empieza en ese orden y sólo aporta una constante en este cálculo. Sobre las trazas se obtiene la covarianza. Su Gram es la misma covarianza, de modo que la ortonormalización no cambia esa matriz.

Para $p\ne q$, los primeros términos conectados de esta covarianza provienen de las cuatro caras restantes de un cubo que contiene a ambas. Definir $C_{pq}$ como el número de esos cubos y $C_{pp}=0$. La integral de las seis trazas es $2^{2-6}=1/16$. Se orientan coherentemente, se integran los doce enlaces por ortogonalidad con un factor $1/2$ y quedan ocho sumas de índices. El factor adicional $2^{-4}$ viene de $V^4/4!$ y las permutaciones. De ahí $C/256$.

Para justificar la exclusión de otros términos, toda colección de hasta seis caras con borde nulo módulo dos y sin repeticiones, si no es vacía, es la superficie de un cubo. Un ciclo no trivial en el toro tendría al menos $L^2$ caras por proyección a algún plano coordenado. Un ciclo homológicamente trivial es la frontera de un conjunto de cubos. En cada dirección cada línea mixta de cubos contribuye al menos dos caras. Si alguna dirección no tiene líneas mixtas, una frontera no vacía se repite $L$ veces. En otro caso a lo sumo seis caras obliga a una línea mixta por dirección. En una sección perpendicular a una dirección, las líneas paralelas a ésta, salvo la única mixta, son todas del mismo tipo, pues dos líneas vecinas llenas y vacías darían al menos $L$ caras. La cuadrícula de índices de líneas menos un punto es conexa. La única línea mixta difiere del fondo en un solo cubo, pues cada diferencia añade cuatro caras laterales. Esto prueba la afirmación. Si todas las multiplicidades son pares en las seis inserciones, intervienen a lo sumo tres caras distintas. Sus holonomías tienen trazas independientes por Haar, eliminando sucesivamente un enlace exclusivo de cada cara. Los cumulantes mixtos se anulan. El argumento de paridad vale también para cada bloque en la expansión en cumulantes.

En consecuencia, después de quitar un múltiplo escalar de la identidad, en el segundo régimen se obtiene

$$
 M(k)=\text{escalar}\ I+
    \frac{s^2 r^2}{16} A(k)+\frac{s^4}{256} C(k)
      +o\big(s^2r^2+s^4\big) . \tag{3}
$$

El resto es uniforme con dos derivadas. Resulta de (2), la continuidad analítica del término de cuarto orden en $B=0$ y la paridad en $s$. Esta vez ambos términos son del mismo orden en la diagonal.

## 4. Dispersión y peso de la fuente

En la base de centros, escribiendo $c_i=\cos(k_i/2)$ y etiquetando una cara por su dirección normal $i$, para $\{i,j,l\}=\{1,2,3\}$ se tiene

$$
 A_{ii}=2\cos k_j+2\cos k_l,\quad C_{ii}=2\cos k_i,\quad
 A_{ij}=C_{ij}=4c_i c_j \quad(i\ne j).
$$

Hay cuatro vecinas coplanares en $A$ y dos opuestas en $C$. Las perpendiculares están en ambos. A momento cero los vectores superiores son $(1,1,1)/\sqrt3$ y los autovalores máximos $12,10$ respectivamente, separados de los otros dos por 12 en ambos casos. Para toda combinación convexa el máximo es estricto fuera de cero en la zona de Brillouin. En efecto se puede aumentar la diagonal hasta su valor en cero y los elementos no diagonales hasta cuatro. Para que se conserve el máximo se necesitaría el vector de Perron en cero y ninguna pérdida en ninguna entrada. El desarrollo del autovalor superior es $12-4|k|^2/3+O(|k|^4)$ para $A$ y $10-|k|^2+O(|k|^4)$ para $C$, por evaluación de la parte cuadrática en el vector constante.

La separación local y la pérdida fuera de una bola pequeña sobreviven a (2) o (3), por compacidad de la familia de combinaciones y el control de dos derivadas. En particular el autovalor máximo de la transferencia normalizada centrada es $x_*=x(0)$ y cerca de cero

$$
    e^{-C_1 D |k|^2}\le x(k)/x_*\le e^{-c_1 D |k|^2}. \tag{4}
$$

Para el primer régimen las constantes dependen de $B$. La derivada lineal del máximo en cero es nula por realidad y simetría $k\mapsto-k$. Se puede usar la extensión hermítica del anexo antes de restringir a los momentos discretos. El resto del espectro fuera de esta banda es más bajo por separación espectral.

Sea $P_s$ la transferencia de Markov normalizada. Al condicionar la banda futura de $W$ en la sección de su origen se obtiene un vector centrado $w$. En $s=0$ es la suma de tres trazas espaciales, pues cada traza temporal tiene media condicional constante. Por el anexo el vector de coeficientes de su proyección en la base ortonormal, en cada momento, es

$$
 L^{-3/2}\left[(1,1,1)+O(s)\right]
$$

en la base de esquinas. En la de centros se insertan fases que tienden a uno cerca de cero. Por tanto la medida del vector sobre la rama superior pesa al menos $c/L^3$ por momento en una bola fija. Esto explica por qué se ha fijado el signo común de las tres caras espaciales.

Para el vector ya diferenciado, desplazado y restado, el multiplicador en un modo de momento $k$ y autovalor $x$ es

$$
 g(x,k)=x^{d-1}(1-x^h)\left[(1-x)^2-x\,4\sum_i\sin^2(k_i/2)\right].
$$

Se obtiene condicionando cada desplazamiento futuro por separado, sin usar potencias negativas. En la rama superior para $k$ suficientemente pequeño su módulo supera $c x_*^{d-1}$, ya que $x_*$ está uniformemente separado de 1 en cada régimen. En todo el espectro centrado su módulo no supera $C x_*^{d-1}$ y $\|w\|$ está acotada por las seis trazas. Esto da peso **normalizado** al menos $c/L^3$ en cada uno de los momentos elegidos, incluso cuando $B$ tiende a cero.

## 5. Obtención del solapamiento sin un ajuste exponencial

Si $\nu$ es la medida espectral del vector final dividida por su masa, poner $F_n=\int(x/x_*)^n d\nu$. Entonces $J_L(n)=J_L(0)x_*^n F_n$ y

$$
 \alpha_L(n)^2=F_n^2/F_{2n}\ge F_n
 \ge \frac{c}{L^3}\sum_{|k|\le k_0}e^{-C_1 nD |k|^2}
 \ge c'(1+nD)^{-3/2}.
$$

La última cota se obtiene contando los puntos de la malla en un cubo inscrito de lado proporcional a $(1+nD)^{-1/2}$. Si es más pequeño que la malla se usa el origen. Para parámetros positivos fijos la misma cuenta da cotas inferiores positivas de los tres momentos a tiempos fijos antes de tomar subsucesiones. Queda probada (1) con las hipótesis indicadas.

**Prueba adversaria.** Al cambiar la combinación espacial por $(1,-1,0)$ desaparece la amplitud en la rama escalar a momento cero por simetría. La estimación uniforme de peso por cada momento ya no se deduce. Si se permite $s$ grande, la continuación de la proyección puede perder separación, y un desarrollo formal de segundo orden deja de justificar (4). Incluso un valor de $B$ temporal arbitrariamente grande en el primer régimen sólo cubre $s$ suficientemente pequeño. Ninguno de los dos argumentos toma la trayectoria isotrópica de libertad asintótica.
