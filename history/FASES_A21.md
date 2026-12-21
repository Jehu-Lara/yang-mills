# Retirar la malla de las tres correlaciones en la construcción evaluada

[Dictamen](MALLA_A21.md) · [Prueba de esfera](ESFERA_A21.md) · [Coste entre escalas](ANGULO_A21.md)

## 1. Qué se toma de la evaluación ajena

El [informe del 10 de noviembre, §§4.1–4.3, 5, 6.1 y 7.1](https://alexisdpc.github.io/yang-mills/references/assessment-1-2026-11-10.pdf#page=5) describe una jerarquía de campos, sus inserciones, un límite y un tensor normalizado. Aceptamos aquí esos enunciados como insumos para la reducción. No se ha ejecutado su desarrollo de Lean. Se requieren además las hipótesis espectrales de §2. Hay una diferencia práctica decisiva entre dos versiones de la fuente.

* Para la diferencia de plaquetas elementales de Z falta probar la identificación. El informe advierte en §4.1 que el emparejamiento clásico de una plaqueta sobre enlaces suaves no determina el representante que utiliza el teorema.
* Para obtener un enunciado directamente compatible con los límites del informe, fijar la componente **$T_{11}$** del tensor de §7.1, elegir un representante de su clase como combinación finita de etiquetas de peso hasta cuatro y usar esa combinación de las inserciones renormalizadas $I_{N,p}$ de la ecuación (5) de §4.2. El representante de la clase límite puede elegirse una vez fijada la subsucesión de volumen. Los coeficientes de renormalización dependen de la malla y el volumen. No se identifican con una constante común por plaqueta.

Para cada separación $t>0$ usar la prueba conjunta producto del reflejo de $f_*$ y la trasladada temporal de $f_*$ de [ESFERA](ESFERA_A21.md). Es suave, compacta y sin coincidencias entre las dos inserciones. Se puede emplear el mismo razonamiento para $f$ sin filtrar. El soporte cabe en los toros suficientemente grandes para cada $t$ fijo. El teorema 4.1, ecuaciones (6)–(8), permite retirar la malla a volumen físico fijo. El teorema 5.1, ecuación (10), permite pasar luego por una misma subsucesión de volúmenes a la mezcla. Para la prueba de salida discreta $f_a$ se aplica además la equicontinuidad explicada en [ESFERA, §2](ESFERA_A21.md), primero a volumen fijo. Para evitar esa extensión basta muestrear directamente $f_*$.

Denotar las correlaciones finitas por $Q_{N,p}(t)$ y sus límites sucesivos por $Q_{\rm mix}(t)$. No se supone que el toro periódico tenga el espectro del vacío a temperatura cero. Para este paso sólo hacen falta correlaciones a tiempos fijos. La positividad espectral se usa **después** de los dos límites, mediante la descomposición de §6.1. La combinación de pruebas tiene integral cero, así que las medias constantes por fase desaparecen, aunque difieran.

## 2. Una misma integrabilidad para la mezcla, sin cota uniforme impuesta a cada fase

Suponer que en casi toda fase $\omega$ la representación positiva de la componente diagonal espacial es la de [REPOSO_V, §1](REPOSO_V.md), salvo un posible término de vacío. En particular su peso para $m>0$, con $E^2=m^2+|p|^2$, es
$$
 \frac{(m^2+p_1^2)^2}{2E}\,d^3p\,\sigma_\omega(dm)
$$
absorbiendo constantes universales en $\sigma_\omega$. Se admite la órbita de masa nula descrita allí, eliminada por el filtro de esfera. Se exige señal masiva no nula en un conjunto de fases de medida positiva. Para la representación general del tensor véase [Karateev, v3](https://arxiv.org/abs/2012.08538). La adecuación de esta representación a las etiquetas y al sector de cada teoría reconstruida es una hipótesis explícita.

Sea $U_\omega(1)$ la autocorrelación reflejada **sin** la diferencia de esfera, con la prueba $f=v w$ a separación 1. Puede incluir el vacío. Hay una constante $c_f>0$ independiente de la fase con
$$
 c_f\,\sigma_\omega((0,1])\le U_\omega(1).
$$
En efecto $\widehat w$ no se anula cerca de cero. Escoger un pequeño conjunto de momentos de volumen positivo dentro de esa vecindad con $|p_1|\ge\epsilon>0$. Allí, para $0<m\le1$, la energía está acotada, el numerador es al menos $\epsilon^4$ y el factor de Laplace de $v$ tiene mínimo positivo. La positividad permite restringir la integral. Este argumento aprovecha una componente espacial completa, incluso si interesa sólo el borde en reposo.

Con $Q_\omega$ la correlación filtrada se obtiene ahora
$$
 \int_1^\infty t^{q-1}Q_\omega(t)\,dt
 \le C_f\left(U_\omega(1)+Q_\omega(1/2)\right),\qquad q=10
 \tag{14}
$$
o $q=14$ si también se aplican las dos diferencias por mitad. Para $E\le1$ usar la integral radial $2/15$ del cálculo local y la cota precedente. Para $E>1$ usar $\int_1^\infty t^{q-1} e^{-tE}dt\le C_q e^{-E/2}$. El desplazamiento temporal adicional entre mitades no cambia los factores de la fuente. Al integrar (14), ambos términos derechos son correlaciones mixtas finitas por §1 y la descomposición. Así la mezcla satisface la integrabilidad sin postular una cota uniforme de $\sigma_\omega$ ni un intercambio de medidas en el parámetro de masa. La medibilidad conjunta de la señal resulta de la medibilidad en fase a tiempos fijos y la continuidad en tiempo. Una mezcla de señales positivas es completamente monótona, por ejemplo por positividad de todas sus diferencias alternadas y continuidad local dominada.

## 3. La desigualdad que sigue faltando para Wilson

Fijar $S,T>0$, $t_j=T2^j$. Definir para cada lista de tres tiempos $S,S+t_j,S+2t_j$ el coste
$$
 r_{N,p,j}=\log\frac{Q_{N,p}(S)\, Q_{N,p}(S+2t_j)}
                         {Q_{N,p}(S+t_j)^2}.
$$
Se usan correlaciones reales, tomando parte real si es necesario. El logaritmo sólo se evalúa en la cola donde los tres valores son positivos, lo que se deduce en el orden de límites para cada lista finita de valores límite positivos. Bastaría demostrar para todo entero $n\ge1$ con un mismo $C$,
$$
 \liminf_{k\to\infty}\liminf_{N\to\infty}
 \sum_{j=1}^n\frac{[r_{N,p(k),j}-qj\log2-\log(j+1)]_+}{j+2}
       \le C\log(n+2). \tag{15}
$$
Cada suma **finita** pasa exactamente al continuo por §1. Por (14) y [ANGULO, (13)](ANGULO_A21.md) resultaría un borde $M>0$ para la señal mixta. Para casi toda fase hay entonces el mismo intervalo espectral vacío en este canal, aunque no hayamos obtenido (15) para las fases individuales.

En efecto, para $0<d<M$ y enteros $l\ge1$, la esperanza de $e^{dl} Q_\omega(l)$ es a lo sumo $e^{dl-M(l-1)}Q_{\rm mix}(1)$. La suma en $l$ converge. Por Tonelli los términos tienden a cero casi seguramente. Una masa espectral positiva de la señal en $[0,d]$ lo impediría. Tomar todos los $d$ racionales en $(0,M)$ y usar la visibilidad de cada órbita positiva de §3 de ESFERA. Se obtiene $\sigma_\omega((0,M))=0$ casi seguramente. Esta deducción no desintegra el cociente de tres correlaciones ni exige que las representaciones sean idénticas.

**Frontera de la conclusión.** El teorema de convergencia no aporta (15), que necesita información sobre el acoplamiento y las cancelaciones entre escalas arbitrariamente grandes. El argumento tampoco cubre una órbita exactamente nula, todas las fases excepcionales ni estados invisibles al tensor. Para una brecha del hamiltoniano completo quedarían además las hipótesis de [la reducción por cargas](DICTAMEN_T00.md). El resultado se formula para el representante renormalizado, sin transferirle la cota perturbativa de Z.

## 4. Cómo controlar las fases excepcionales con dos hipótesis adicionales

El [informe, §6.2](https://alexisdpc.github.io/yang-mills/references/assessment-1-2026-11-10.pdf#page=9) menciona continuidad y soporte pleno al discutir la igualdad de componentes. Aquí bastan esas propiedades para pruebas fijas. Si $\omega\mapsto Q_\omega(l)$ es continua para cada entero $l\ge1$, la medida de fases tiene soporte pleno y las representaciones anteriores valen en cada componente, el borde obtenido de (15) alcanza **toda fase de esa descomposición**. En efecto, casi seguramente
$$
 Q_\omega(l)\le e^{-M(l-1)}Q_\omega(1).
$$
Para cada $l$ la desigualdad define un cerrado de medida plena y por tanto cubre el espacio. Después se puede enviar $l$ a infinito y excluir toda masa en $[0,d]$, $d<M$, en cada componente. Esto no compara distintas subsucesiones. Sin soporte pleno o continuidad sólo se ha probado la versión casi segura.

El teorema 7.1 del [informe, p. 10](https://alexisdpc.github.io/yang-mills/references/assessment-1-2026-11-10.pdf#page=10) da una vía para verificar la no trivialidad. En una fase donde se dispone de su asintótica no nula para la traza centrada y de la descomposición covariante usual del tensor, la traza anula el término longitudinal de la órbita nula por $p^2=0$. El vértice ya fue centrado en la fase. Por ello debe quedar peso a masa estrictamente positiva y la componente espacial completa lo detecta. Si esto se acredita en una fase del soporte con continuidad de la señal, su positividad se extiende a un abierto de medida positiva. La afirmación requiere que se use el mismo representante del tensor que en la ley de la traza. No se ha formalizado esta identificación.
