# Dos paredes móviles en Wilson. Pérdida, recuperación y una estimación local

[Índice](DICTAMEN_T00.md) · [Controles](control_paredes.py) · [Inserción de energía](PRUEBA_WILSON.md)

## 1. La igualdad que impide un argumento fácil

Período temporal $2H$ en sitios y lados espaciales de al menos cuatro. Usar las secciones de enlaces espaciales $X_i$ de la medida de Wilson, índices módulo $2H$. Fijar $F=W-\tau_h W$, real, con media cero y con soporte dentro de la parte común de las mitades que se comparan. En esta nota los desplazamientos son enteros. $W$ puede ser la densidad de energía renormalizada suavizada en una banda. A corte fijo se exige integrabilidad cuadrática y suficiente separación de las paredes.

En vez de mover $F$ un paso hacia el futuro, desplazar ambas paredes un paso hacia el pasado. Para el intervalo inicial $[0,H]$ y el final $[-1,H-1]$, poner

$$
 f=\mathbb E[F\mid X_0,X_H],\qquad
 g=\mathbb E[F\mid X_{-1},X_{H-1}],\qquad
 z=\mathbb E[F\mid X_{-1},X_H].
$$

Sea $I=\mathbb E f^2$ e $I'=\mathbb E g^2$. Son dos valores de la respuesta de Fisher separados por **dos** pasos en el hueco reflejado. Al condicionar en los exteriores de los intervalos, por la propiedad de Markov las tres medias sólo necesitan las secciones escritas. El exterior del intervalo mayor $[-1,H]$ está incluido en ambos exteriores. Por proyección ortogonal,

$$
 I-I'=L-R,\quad L=\mathbb E(f-z)^2,\quad R=\mathbb E(g-z)^2. \tag{4}
$$

En particular $L$ y $R$ son esperanzas de varianzas condicionales al fijar $X_{-1},X_H$. Para $L$ se integra $X_0$ y para $R$ se integra $X_{H-1}$. El hecho de que $z$ coincida es consecuencia de la independencia de los dos tramos dadas las secciones, incluso con plaquetas temporales. No hay inclusión directa entre las dos parejas inicial y final.

## 2. Cota de $L$ específica de Wilson

Usar la métrica biinvariante $-\Re\operatorname{Tr}(AB)/k$ en el grupo matricial $G\subset U(k)$ y su producto en la sección. Sea $\kappa_G$ la máxima curvatura de Ricci como forma respecto a esa métrica. Para SU(2) fundamental es $2$ por identificación con la esfera unitaria. Condicionar en todos los enlaces salvo los espaciales de la sección cero, manteniendo también los enlaces temporales fijos. Su densidad es proporcional a $e^{-V}$ con

$$
 V=-\beta\sum_{p\text{ incidente a la sección}} \Re\operatorname{Tr}(U_p)/k .
$$

La varianza media con ese condicionamiento es a lo sumo $L$, ya que se ha añadido información. $f$ como función de $X_0$ es lisa incluso para inserciones acotadas interiores, por integración en un volumen compacto con peso estrictamente positivo. Para $D=\Delta-\nabla V\cdot\nabla$ actuando en esa sección, definir

$$
 B=\mathbb E|\nabla f|^2,\qquad
 K=\mathbb E\|\nabla^2 f\|_{\rm HS}^2,\qquad
 D_2=\mathbb E(D f)^2 .
$$

Por integración por partes condicionada $\mathbb E[D f\mid\text{resto}]=0$ y $\mathbb E[f(-D f)]=B$. De ahí

$$
 L\ge \frac{B^2}{D_2}
 \ \ge\ \frac{B^2}{K+(\kappa_G+14\beta)B}. \tag{5}
$$

Si $B=0$ se toma cero como cota inferior. El operador $D$ aquí es un instrumento de cálculo en una sección, no el Hamiltoniano físico. La segunda desigualdad es la identidad de Bochner integrada
$D_2=K+\mathbb E[(\operatorname{Ric}+\nabla^2 V)(\nabla f,\nabla f)]$ y el cálculo siguiente.

### 2.1. Las rotaciones que se pierden al sumar valores absolutos

Para una variación $\exp(sY_e)U_e$ expresar en cada vértice los seis vectores salientes $v_{x,i}$, incluyendo para un enlace entrante la variación de su inverso $-\operatorname{Ad}_{U_e^{-1}}Y_e$. Cada cara espacial se escribe, al transportar sus cuatro generadores al principio del lazo, como $\operatorname{Tr}(\prod_{j=1}^4 e^{sA_j}U_p)$. La [desigualdad de esquinas, teorema 4.1 de rStation 2](https://rstation.ai/problems/yang_mills/papers/2) acota el módulo de la segunda derivada de la traza real por la suma de las cuatro normas cuadradas en las esquinas. En el marco del vértice cada una es $|v_{x,i}-v_{x,j}|^2$. En la última esquina el transporte incluye $\operatorname{Ad}_{U_p}$. Eliminar la holonomía cambia la desigualdad.

Para comprobar el ingrediente algebraico, diagonalizar $U_p$ y separar las entradas diagonales y los pares conjugados de los generadores antihermíticos. En la diagonal se usa $(\sum_j a_j)^2\le\sum_j(a_j+a_{j+1})^2$. Para dos fases $\phi,\psi$ poner $t=(\psi-\phi)/4$ y $c=\cos((\phi+\psi)/2)$. En las cuatro entradas superiores complejas, la forma de esquinas menos la segunda derivada, tras reordenar las fases por $\operatorname{diag}(1,e^{-it},e^{-2it},e^{-3it})$, tiene autovalores $4(1\pm\cos t)(1\pm c\cos t)$ y $4(1\pm\sin t)(1\mp c\sin t)$. Son no negativos y sustituir $U_p$ por $-U_p$ cambia el signo del Hessiano. Esta cuenta usa sólo matrices unitarias, también si $-U_p$ no pertenece a $G$. Dividir por $k$ da la convención de esta nota.

Sumar ahora en cada vértice sobre los pares de ejes distintos. La suma exacta es

$$
 6\sum_i |v_{x,i}|^2-\left|\sum_i v_{x,i}\right|^2
     -\sum_{j=1}^3|v_{x,+j}-v_{x,-j}|^2 .
$$

Cada enlace se cuenta en sus dos extremos. Por tanto las caras espaciales cuestan a lo sumo $12\beta\sum_e |Y_e|^2$. Las temporales contienen un solo enlace variable por cara y hay dos por enlace. Su Hessiano cuesta a lo sumo $2\beta\sum_e|Y_e|^2$. Esto prueba el $14$ de (5), uniforme en el volumen. Si se evita el lema de las esquinas, Cauchy–Schwarz y la cota por cara $(\sum_{e\in p}|Y_e|)^2$ dan $18$ en lugar de $14$.

**Auditoría de una falsa ganancia.** Por invariancia de calibre del observable de frontera $\sum_i v_{x,i}=0$ para su gradiente. El primer término que se resta no ofrece entonces margen adicional. El término de pares opuestos sí puede retenerse, al igual que el Hessiano real con su signo si se evalúa $D_2$ directamente.

## 3. Mejorar la prueba mediante variaciones colectivas

La pérdida admite ensayos que mueven muchas secciones a la vez. Se deja fijo el exterior de $[-1,H]$ y se varían sólo enlaces espaciales interiores. Para cualquier campo vectorial suave $Y$ en esas variables, $\mathcal S_Y=\operatorname{div}Y-\langle\nabla V_{\rm int},Y\rangle$ tiene media condicional cero en el exterior. Luego

$$
 L\ge\frac{|\mathbb E\langle\nabla f,Y\rangle|^2}{\mathbb E|\mathcal S_Y|^2}. \tag{6}
$$

Aquí se incluye la dependencia de los coeficientes de $Y$ respecto a la configuración. La elección en la sección cero $Y=\nabla f$ recupera (5). Para mejorarla, transportar $Y_0=\nabla f$ por los enlaces temporales a las secciones $1,\ldots,m<H$, sin mover los enlaces temporales. Para el enlace de origen espacial $x$ en la sección $j$ se usa el adjunto inverso del transporte temporal desde $(0,x)$ hasta $(j,x)$. Multiplicar por coeficientes reales $c_j$, con $c_0=1,\ c_{-1}=c_{m+1}=0$.

**Coste real del ensayo.** Sea $Z_j$ el campo de la sección $j$ sin el factor $c_j$. Condicionada la configuración salvo los enlaces espaciales de $1,\dots,m$, los campos $Z_j$, $j>0$, son invariantes por multiplicación correspondiente en los enlaces que varían y tienen divergencia cero. En (6) el numerador sigue siendo $B^2$. El denominador exacto es

$$
 D_2+\sum_{j=1}^m c_j^2\,\mathbb E[\nabla^2 V_{\rm int}(Z_j,Z_j)]
  +2\sum_{j=0}^{m-1} c_j c_{j+1}\,\mathbb E[\nabla^2 V_{\rm int}(Z_j,Z_{j+1})].
 \tag{7}
$$

En efecto, para un producto de puntuaciones con al menos un índice positivo integrar primero en una sección positiva que no cambie el otro campo. Las variables de $Z_j$ son $X_0,X_H$ y enlaces temporales. La derivada de la divergencia de $Z_0$ en una sección positiva intermedia es cero. La independencia de las coordenadas de la variedad producto elimina los términos no vecinos. Para la diagonal del índice positivo se usan trayectorias geodésicas. Esta verificación evita tratar un campo dependiente del entorno como constante en la sección cero.

Para una plaqueta temporal entre $j$ y $j+1$, las dos variaciones se transportan al mismo generador $Y$ con signos opuestos. Por ciclicidad, la traza variada toma la forma $\Re\operatorname{Tr}(e^{s(c_j-c_{j+1})Y}U_p)$ en un marco común. Se obtiene, después de sumar, la mayorante

$$
 K+\kappa_G B+\beta B\left(
  12\sum_{j=0}^m c_j^2+\sum_{j=-1}^m(c_{j+1}-c_j)^2
 \right). \tag{8}
$$

En particular el transporte cancela exactamente la variación temporal en una región de $c_j$ constante, incluso para holonomías no conmutativas. Las caras espaciales siguen costando.

El mínimo del paréntesis satisface $14c_j=c_{j-1}+c_{j+1}$ para $1\le j\le m$. Su valor es $14-c_1$, que al crecer $m$ tiende a $7+4\sqrt3$ porque la raíz menor es $7-4\sqrt3$. No se reemplaza el valor finito por su límite en una cota inferior a $H$ fijo. La mejora de la mayorante universal es pequeña. El denominador exacto (7) se minimiza con una matriz tridiagonal de covarianzas y puede ser mejor. El resultado también explica por qué extender un mismo movimiento en todo el tiempo no basta en general.

## 4. Dónde se necesita una estimación de larga distancia

En $k$ desplazamientos consecutivos hacia el pasado, $2ak$ es el incremento del hueco físico. Para el paso $j$ llamar $I_j$ a la respuesta y $D_j$ al denominador de cualquier ensayo anterior con numerador $B_j^2$. Mientras $I_j>0$ poner

$$
 \eta_j=\frac{B_j^2}{D_j I_j},\qquad \rho_j=R_j/I_j.
$$

Basta demostrar $\sum_{j<k}(\eta_j-\rho_j)\ge c>0$ a distancias arbitrariamente tardías de la extracción, con $2ak\to b>0$ fijo. En efecto $I_{j+1}/I_j\le1-\eta_j+\rho_j\le\exp(-\eta_j+\rho_j)$. Esto da $q=e^{-c}$, y la reducción por la carga daría brecha al menos $c/(2b)$ bajo sus hipótesis. No hace falta una ganancia en cada paso ni que todo el espacio de estados satisfaga una desigualdad funcional. La recuperación puede medirse sin resolver el problema de autovalores como la varianza condicional de $g$ en la sección $H-1$ dados $X_{-1},X_H$.

**Fallo de cierre.** La estimación del Hessiano no da una cota inferior para $B_j/I_j$ ni una cota superior para $K_j/B_j$. Tampoco controla $\rho_j$. La conservación del tensor impone cancelaciones en separaciones físicas fijas, pero no acota de forma uniforme esos cocientes de derivadas de las medias condicionadas. No se ha demostrado el presupuesto positivo de la suma para Wilson en el límite. Atribuir una ventaja sólo al número de generadores no abelianos sería incorrecto. La cota de curvatura incluso añade un coste positivo.

## 5. Refutación exacta de eliminar la pared lejana

En un anillo binario ferromagnético de longitud $2H$ con $0<\lambda=\tanh\beta<1$, la transferencia normalizada por su máximo es una matriz de Markov de autovalores $1,\lambda$. Los espines se denotan por $S_j$. Para $F=S_d-S_{d+h}$,

$$
 \mathbb E[S_j\mid S_i=x,S_l=y]=
 \frac{x\lambda^{j-i}+y\lambda^{l-j}}{1+xy\lambda^{l-i}}\quad (i<j<l)
$$

en el intervalo elegido. La correlación es $(\lambda^s+\lambda^{2H-s})/(1+\lambda^{2H})$. Por tanto

$$
 I_d=\frac{(1-\lambda^h)^2}{1+\lambda^{2H}}
       \big(\lambda^{2d}+\lambda^{2H-2d-2h}\big).
$$

Si $2d+h+1=H$, se cumple $I_{d+1}=I_d$ aunque $L=R>0$. Para $H=6,d=2,h=1,\lambda=1/2$ se verifica exactamente en [control_paredes.py](control_paredes.py). El fenómeno también ocurre lejos del centro en sentido aproximado si la longitud de correlación crece más rápido que el período. El modelo no demuestra esa recuperación en Wilson. Refuta que la sola información de una pérdida positiva y la propiedad de Markov den el margen requerido.
