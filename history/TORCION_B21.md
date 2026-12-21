# Una obstrucción a las cancelaciones locales en Wilson SU(2)

[Dictamen](WILSON_B21.md) · [Frontera](FRONTERA_B21.md) · [Pruebas algebraicas](Colectiva.lean)

**Proposición de manuscrito para revisión.** En toros periódicos suficientemente grandes de cuatro dimensiones tomar la ley de Wilson SU(2) de densidad proporcional a $\exp(\beta S)$ respecto de Haar producto, $S=\sum_p x_p$, $x_p=\tfrac12\operatorname{Tr}U_p$. Usar la diferencia diagonal
$$
 Y=x_{12}+x_{13}-x_{02}-x_{03}
$$
en un sitio, también válida si cada orientación se promedia en las caras paralelas de una celda. Es una fuente candidata, pendiente de identificación con el tensor del informe.

Sea $X$ un campo vectorial real en los enlaces de una caja fija, con componentes polinómicas de grado acotado fijo en las coordenadas de SU(2) de esa caja, en el marco invariante izquierdo. Sus coeficientes pueden depender sin cota de $\beta,a,L$. Usar el mismo patrón trasladado en cada sitio. Poner
$$
 \mathcal D_\beta X=\operatorname{div} X+\beta X S,
 \qquad R=Y+\mathcal D_\beta X .
$$
La divergencia es respecto de Haar. Se admiten sumas de controles dentro del mismo espacio fijo, con o sin invariancia de calibre. Sea $\tau_z$ la traslación por $z$. Sea $f$ suave compacta de integral no nula y $f_a=(H_a-I)f$ con el promedio de salida de [A21](ESFERA_A21.md) a radio físico $\rho>0$. Suponer que el soporte ampliado cabe en una carta del toro con holgura para las cajas. Entonces para $a$ pequeño y $\beta$ suficientemente grande, con $C>0,K<\infty$ independientes del volumen, de $X$ y del corte,
$$
 \operatorname{Var}_{\beta}\left(\sum_z f_a(az)\tau_z R\right)
      \ge C a^{-4}(1+\beta)^{-K}. \tag{B1}
$$
La ausencia de $a^4$ en la suma corresponde a una densidad de dimensión cuatro multiplicada por $a^{-4}$ antes de integrar. Una normalización adicional $Z_a$ multiplica la cota por $|Z_a|^2$. Si $\beta=O(\log(1/a))$ tiende a infinito y $|Z_a|$ está acotado inferiormente por una potencia inversa del logaritmo, la varianza ordinaria diverge. Esto es compatible con autocorrelaciones reflejadas y separadas finitas.

## 1. Comparación de varianza para sumas de patrones fijos

Sea $F$ cualquier suma de términos de diámetro de soporte $\le d$ y grado $\le D$, con coeficientes arbitrarios. Existen $c,k>0$ dependientes de $d,D$ tales que
$$
 \operatorname{Var}_\beta F\ge c(1+\beta)^{-k}\operatorname{Var}_{0} F . \tag{B2}
$$
Colorear los enlaces de modo que ni un término ni una plaqueta contengan dos del mismo color. El número de colores está acotado por el grado del grafo de proximidad más uno. Condicionados los demás enlaces, los de un color son independientes por la acción de Wilson. La función $F$ es aditiva sobre ellos. Aplicar varianza total a cada color y sumar. Con $b$ colores,
$$
 b\operatorname{Var}_\beta F\ge\sum_e\mathbb E_\beta
       \operatorname{Var}_{\beta,e}(F\mid U_{\ne e}).
$$

En cualquier caja fija de enlaces, condicionando todos los exteriores, para polinomios $P$ del espacio fijo vale
$$
 \mathbb E_{\beta,\mathrm{int}} |P|^2\ge c_1(1+\beta)^{-k_1}\|P\|^2_{L^2(\mathrm{Haar})}.
$$
La parte variable de $S$ tiene constante de Lipschitz uniforme en esa caja. En una bola de radio $\epsilon=c_2/(1+\beta)$ alrededor de un máximo, la densidad condicional respecto de Haar normalizada es al menos $e^{-1}$ tomando $c_2$ suficientemente pequeño. Para funciones analíticas de un espacio finito sobre el producto conexo de esferas, algún orden finito $m$ del desarrollo de Taylor identifica la función en cada centro. En un centro fijo se sigue de la intersección nula de núcleos decrecientes y dimensión finita. La continuidad y compacidad permiten un orden común y una cota inferior uniforme para la norma del vector de derivadas hasta $m$ en la esfera unidad del espacio de funciones. Al reescalar la bola al radio uno en coordenadas normales, el polinomio de Taylor tiene norma al menos $c_3\epsilon^m$ por equivalencia de normas. El resto es $O(\epsilon^{m+1})$ uniformemente. El jacobiano aporta una potencia $\epsilon^{\dim}$ a la integral. Así sólo se pierde una potencia de $1+\beta$. Los espacios se toman como funciones restringidas al grupo, eliminando identidades polinómicas.

Aplicar la comparación primero en $e$ a $F-c'$ minimizando sobre constantes $c'$. Queda la varianza Haar de ese enlace. Ésta depende únicamente de su entorno de radio fijo y es suma de cuadrados de coeficientes polinómicos al expandir en una base Haar ortonormal de $e$. Volver a aplicar la comparación en ese entorno y promediar fuera. La suma de varianzas de un enlace bajo Haar producto domina $\operatorname{Var}_0 F$ por la descomposición ortogonal por soportes. Esto prueba (B2).

## 2. Un cociente finito de patrones

Expandir polinomios locales en productos de una base real ortonormal de funciones de enlace que contiene la constante y tiene paridad definida bajo $U\mapsto-U$. En cada órbita de monomios no constantes bajo traslaciones, sumar los coeficientes de todas las posiciones del patrón. Denotar el vector finito resultante por $\Pi R$. El diámetro se aumenta en lo necesario para las plaquetas en $\mathcal D_\beta$. En toros de lado mucho mayor que ese diámetro un patrón local no vacío carece de estabilizador de traslación. Así $\Pi R=0$ equivale a que $\sum_z\tau_z R$ sea constante como función de los enlaces.

En una base fija de campos $X$, $\Pi\mathcal D_\beta X=A(\beta)X$ con matriz afín en $\beta$. Demostraremos
$$
 \inf_X\|\Pi Y+A(\beta)X\|\ge c_4(1+\beta)^{-k_4}
          \quad (\beta\ge\beta_0). \tag{B3}
$$

### Contraste con un flujo del centro

Usar como testigo un toro auxiliar fijo de lado $l$ suficientemente grande. Elegir signos $z_p=-1$ únicamente en las caras $12$ con coordenadas base $x_1=x_2=0$, para cada $x_0,x_3$. Los demás valen $+1$. Su producto en cada cubo es uno. En cualquier caja local se pueden escribir como productos de signos de enlaces alrededor de las caras, por exactitud en una caja contráctil. La acción torcida es $S^z=\sum_p z_p x_p$ y $Y^z$ aplica esos signos a cada cara.

Si $\Pi(Y+\mathcal D_\beta X)=0$, el sumatorio sin torcer es constante. Promediar primero los campos bajo transformaciones centrales de calibre en vértices, preservando identidad y soporte en el marco izquierdo. La divergencia y la derivación de la acción conmutan con ese promedio. En cada monomio de componentes con paridad definida los enlaces de paridad impar forman ahora un ciclo módulo dos. Sustituir los signos de enlace de una primitiva local multiplica ese monomio por un signo bien definido. Dos primitivas en una caja difieren por signos de vértices, que desaparecen en el ciclo. Si el mismo monomio no constante aparece en dos cajas, pueden levantarse juntas a una caja contráctil algo mayor que contiene ambas por el diámetro fijo y el tamaño de $l$. La sustitución coincide en ambas copias.

Por ello al torcer la identidad término a término se conservan las cancelaciones entre cajas y la misma constante. Las derivadas izquierdas conmutan con la multiplicación por un signo central. En la caja ampliada de cada término se obtiene exactamente la divergencia ponderada por $\beta S^z$ del campo torcido. Por integración por partes en el toro, tanto para la ley ordinaria como para la torcida, se seguiría
$$
 \mathbb E_{\beta,z}\sum_x (\tau_x Y)^z
       =\mathbb E_{\beta,1}\sum_x\tau_xY. \tag{B4}
$$
Se tuercen las caras en su posición final, sin trasladar la hoja de signos con cada término.

### Comprobación de que (B4) no es una identidad analítica

Introducir acoplamientos $b_{\mu\nu}$ independientes. La diferencia de los dos lados de (B4) es
$$
 (\partial_{12}+\partial_{13}-\partial_{02}-\partial_{03})
       (\log Z_z-\log Z_1)\big|_{b_{\mu\nu}=\beta}.
$$
En la expansión de Taylor en cero sobreviven al integrar sólo productos que usan cada enlace un número par de veces por simetría central de Haar. Las caras de multiplicidad impar forman así un ciclo de dos dimensiones módulo dos. Para cambiar el signo debe cruzar la hoja un número impar de veces. Al proyectar al toro $12$ se obtiene un ciclo bidimensional no nulo, necesariamente el toro entero módulo dos. En concreto la paridad del número de caras $12$ sobre cada celda base es la misma por el cierre del ciclo y en la celda base $(0,0)$ es impar. Hacen falta al menos $l^2$ factores.

En grado $l^2$ sólo hay caras $12$, exactamente una sobre cada celda base. El cierre en cada enlace fuerza la misma altura $(x_0,x_3)$ en todas ellas. Hay $l^2$ planos. En cada plano la integral del producto de trazas normalizadas es $2^{-2l^2}$. Orientar coherentemente, posible porque la traza de SU(2) es real. Cada enlace integra una entrada y su conjugada dando dos deltas y un factor $1/2$. Queda un índice libre por vértice y otro factor $1/2$ por cara al normalizar. Con $l^2$ vértices, $2l^2$ enlaces y $l^2$ caras resulta la potencia indicada. El factorial de Taylor se cancela con las permutaciones.

Los términos de menor grado de ambas particiones coinciden y ambas valen uno en cero. Luego en grado $l^2$ la diferencia de logaritmos es $-2l^2\,2^{-2l^2} b_{12}^{l^2}$. Su derivada diagonal tiene coeficiente $-2l^4\,2^{-2l^2}\ne0$ en grado $l^2-1$. Por tanto (B4) falla en un intervalo de $\beta$ pequeños positivos.

### Cómo usar el dato de acoplamiento fuerte a $\beta$ grande

Sólo se transporta una incompatibilidad algebraica de dimensión fija. El rango genérico $r$ de $A(\beta)$ se alcanza salvo finitos puntos. Escoger $r$ columnas independientes en un punto del intervalo anterior de rango máximo. Al añadir $\Pi Y$ hay un menor de orden $r+1$ no nulo allí. Su determinante es un polinomio no idénticamente nulo. Para todo $\beta$ suficientemente grande sigue no nulo y su módulo está acotado inferiormente por una constante positiva. Reemplazar la última columna por $\Pi Y+A(\beta)X$ no altera el determinante pues las otras columnas generan la imagen en ese intervalo final. Por Hadamard su módulo es a lo sumo $C(1+\beta)^r\|\Pi Y+A(\beta)X\|$. Esto incluye $r=0$ y prueba (B3). No se ha continuado una expansión estadística de acoplamiento fuerte hasta el continuo.

## 3. La cancelación de suma cero no destruye el testigo

En cada órbita $o$ escribir $c_{o,h}$ para el coeficiente del monomio en la posición $h$ de $R$. La suma probada tiene coeficientes $g_{o,y}=\sum_h c_{o,h} f_a(a(y-h))$. Para la prueba de salida se tiene exactamente
$$
 \sum_z f_a(az)=0,\quad \sum_z az f_a(az)=0,\quad
 \sum_z |az|^2 f_a(az)=\mathbb E|X_N|^2\sum_z f(az).
$$
Se usa la simetría bajo inversión de la caminata y soporte sin envoltura. Por tanto
$$
 \sum_y |ay|^2g_{o,y}=(\Pi R)_o\,\mathbb E|X_N|^2\sum_z f(az).
$$
La suma de $f$ es de orden $a^{-4}$, el segundo momento de salida es al menos $\rho^2$ y $\sum_y |ay|^4=O(a^{-4})$ sobre el soporte físico común. Cauchy–Schwarz da $\sum_y|g_{o,y}|^2\ge c_5 a^{-4}|(\Pi R)_o|^2$. Sumar órbitas por ortogonalidad de Haar y aplicar (B2) y (B3) prueba (B1). Para el filtro temporal adicional de segundo orden usar como testigo la cuarta potencia de la coordenada temporal. La segunda diferencia de esa potencia es un cuadrático con término principal $12h_a^2 s^2$ y la salida tiene segundo momento temporal $\mathbb E|X_N|^2/4$. Se supone $h_a\to h>0$ físico.

## 4. Alcance para las inserciones renormalizadas

Para cualquier densidad $I_a$ en un espacio fijo de polinomios locales, aplicar lo anterior con $Y_a=a^4 I_a$ incluyendo todos los coeficientes de mezcla. Los pasos (B2) y §3 dan incondicionalmente en ese espacio
$$
 \operatorname{Var}_{\beta}\left(\sum_z f_a(az)\tau_z(Y_a+\mathcal D_\beta X)\right)
 \ge c\,a^{-4}(1+\beta)^{-k}
       \operatorname{dist}\big(\Pi Y_a,\operatorname{im} A(\beta)\big)^2. \tag{B5}
$$
Así una varianza ordinaria acotada exige distancia $O(a^2(1+\beta)^{k/2})$. Hay que evaluar esa proyección para los coeficientes reales de la jerarquía. El menor de §2 asegura la obstrucción cuando la clase es la diferencia de plaquetas por una normalización moderada, incluso sumando divergencias de ese espacio o diferencias de traslación que se anulan en $\Pi$. No asegura por sí solo esa identificación para $T_{11}$ físico.

El alcance y el grado fijos importan. La prueba no excluye campos cuyo soporte o grado crece, controles no polinómicos, coeficientes de control distintos en cada sitio sin trasladar la misma densidad, ni integrar exactamente regiones de tamaño físico. La varianza bajo la ley ordinaria de Wilson no es el cuadrado de una norma en el espacio físico de Osterwalder–Schrader.
