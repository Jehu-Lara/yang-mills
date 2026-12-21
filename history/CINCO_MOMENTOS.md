# Cómo comprobar el margen de masa con derivadas euclídeas

[Dictamen](CURVATURA.md) · [Cota de movimiento](MASA_R.md) · [Certificados algebraicos](Check.lean)

Sea $G(t,\mathbf x)$ la función de dos puntos conectada de la densidad hermítica de energía, con las convenciones de reflexión del expediente, en una fase del límite de Wilson. Aquí $t>0$. Considerar las cinco cantidades

$$
      K_j(t)=\left.\partial_t^2\,\Delta_E^{j+2}G(t,\mathbf x)
                    \right|_{\mathbf x=0},
      \qquad j=0,1,2,3,4,\qquad
      \Delta_E=\partial_t^2+\sum_i\partial_i^2 . \tag{28}
$$

No son valores coincidentes. Se toma el límite de las correlaciones suavizadas antes de localizar y derivar en puntos separados. Pueden obtenerse distribucionalmente actuando con derivadas sobre pruebas y después aproximando las deltas. La representación espectral positiva, la temperancia y el cono futuro dan dominación para todas esas derivadas en compactos de $t>0$. No se afirma que derivar directamente las plaquetas de una malla dé los representantes renormalizados correctos.

En el integrando $e^{-tE+i\mathbf k\cdot\mathbf x}$ el laplaciano euclídeo multiplica por $m^2$ y la segunda derivada temporal por $E^2$. Por tanto $K_0$ es la normalización de la ley (24), salvo una misma constante positiva para todos los $j$, y

$$
               U_j=K_j/K_0=\mathbb E_{\pi_t}m^{2j}.
$$

Suponer el canal no nulo. Entonces $U=U_1>0$. Las siguientes estimaciones conciernen a la misma ley de masa **después** de la inclinación. No exigen reconstruirla ni conocer su borde.

## 1. Primer control con tres momentos

Poner $b=\mathbb E m^3$ y $a=\mathbb E m$. Cauchy–Schwarz da $U^2\le a b$, $b^2\le U U_2$. De ahí $U^3\le a^2 U_2$. La declaración «momentsLC» comprueba esta última implicación. Resulta

$$
       \operatorname{Var}_{\pi_t} m \le
       B_2= U\,(1-U^2/U_2).
$$

Esta cota sólo necesita $K_0,K_1,K_2$. Puede perder un factor cuatro para una distribución estrecha lejos de cero.

## 2. Afinar el control con cinco momentos

La desigualdad puntual para $x\ge0$ es
$$
 8(x-1)^2\le(x^2-1)^2(8-11x^2+5x^4).
$$
La diferencia entre derecha e izquierda es
$x(x-1)^4(5x^3+20x^2+29x+16)$, no negativa. La comprueba «fourthMajorant» de Lean. Al tomar $x=m/\sqrt U$ se tiene $\mathbb E x^2=1$. El error cuadrático respecto a $\sqrt U$ es al menos la varianza. Se obtiene

$$
 \operatorname{Var}_{\pi_t}m
 \le B_4=\frac U8\left[-19+35\frac{U_2}{U^2}
               -21\frac{U_3}{U^3}+5\frac{U_4}{U^4}\right].
$$

Para datos exactos $B_4\ge0$. En cálculos numéricos los términos de distinto signo pueden sufrir cancelación, por lo que una estimación con intervalos debe propagar conjuntamente los errores de las cinco cantidades, especialmente los del denominador.

## 3. Hipótesis suficiente pendiente

Por (27), bastaría establecer para el tensor físico

$$
                  \boxed{\limsup_{t\to\infty} t^2\min(B_2(t),B_4(t))<4.} \tag{29}
$$

Se puede permitir que el control más útil cambie con $t$. El paso a la respuesta original conserva la prueba fija indicada en el expediente. Las derivadas son auxiliares para acotar su curvatura. El lado derecho de (29) no depende de la escala elegida. Una multiplicación común de $G$ por una constante positiva se cancela. No se ha deducido (29) de la acción de Wilson.

**Control de ajuste.** Para una densidad de masa con borde positivo $M$ y comportamiento proporcional a $(m-M)^{a-1}$, $a>0$, la ley de $t(m-M)$ bajo (24) tiende a una gamma de forma $a$, con convergencia de momentos de todo orden fijo, por integración primero en $E-m$ y cambio de escala. La función de peso en $m$ tras ese paso es positiva y lisa cerca de $M$, por el mismo argumento que en [OBJECIONES_R §3](OBJECIONES_R.md). Así $t^2 B_2\to4a$, mientras que $t^2 B_4\to a$. En efecto, $U\to M^2$, $\sqrt U-\mathbb E m=O(t^{-2})$ y el error de la mayorante de grado ocho es de cuarto orden en $m/\sqrt U-1$. Para una masa única ambos controles valen cero. Para una mezcla muy ancha la condición puede ser excesiva.

El cálculo se puede cotejar en el retículo mediante los momentos reflejados y derivadas de pruebas separadas, conservando antes los términos de contacto, simetría y renormalización que correspondan. Una lista finita de separaciones con buen resultado no prueba el límite superior.
