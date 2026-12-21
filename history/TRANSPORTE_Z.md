# Yang–Mills 4D · Hasta dónde llega el presupuesto de plaquetas

20–21 de diciembre de 2026, México. Manuscritos para revisión. [Fuentes](FUENTES_Z.md) · [Lean](LEAN_Z.md) · [Criterio original](RESPUESTA_V.md)

**Veredicto.** No se ha demostrado ni refutado el presupuesto de $\log(21/16)$ desde una partida fija hasta el continuo isotrópico de Wilson. Sí se puede distinguir una violación para la fuente anterior, una cancelación exacta para todo acoplamiento y una prueba manuscrita con interacción positiva al retirar sólo el paso temporal.

Para una correlación de transferencia positiva $Q$ usar $D(t)=Q(t/2)Q(3t/2)/Q(t)^2$. El presupuesto se refiere a $\log D_{\rm fin}-\log D_{\rm inicio}$. Requiere usar la misma fuente a ambos extremos de cada comparación, o incluir la variación de operador. Se presupone $Q(t)>0$ en los cocientes.

| Pregunta | Resultado y alcance |
|---|---|
| ¿Se cancela el término de contacto entre plaquetas? | [Identidad Z2–Z3](FUERZA_Z.md). Sí, exactamente en toros finitos de Wilson SU(2) a $\beta>0$, para productos reflejados de inserciones lineales de plaquetas con soportes disjuntos y coeficientes fijos. Sobreviven pares de ciclos orientados y el carácter adjunto. |
| ¿El incremento está acotado en cualquier subintervalo? | [Cruce §4](CANALES_Z.md). Para la fuente anterior $X$ el cociente final sobre inicial puede tender a $196/121>21/16$. Los dos extremos se acercan a acoplamiento fuerte. La amplitud relativa de dos ramas es 1 a 8. |
| ¿Se puede cambiar la mezcla de canales? | [Fuente de hipercubo §1–3](CANALES_Z.md). En reposo se puede representar la misma señal física por una diferencia de componentes diagonales, si se demuestra la correspondencia reticular. Para la nueva fuente $Y$ en el régimen de banda fuerte se obtiene $D\le31/27$. |
| ¿Qué ocurre al retirar el paso temporal? | [Manuscrito de tiempo continuo](HAMILTON_Z.md). Con $a_t=\tau$, $B=1/\tau$, $s=\kappa\tau$, $0\le\kappa\le2^{-45}$, tras tomar $\tau\downarrow0$ a volumen fijo se obtiene $D_Y\le17/13<21/16$ uniformemente en los lados espaciales indicados. Se conserva la malla espacial. No se presupone cuál de los dos niveles es el inferior. |
| ¿Es imprescindible exigir el presupuesto puntual? | [Criterio acumulado Z4](PROMEDIO_Z.md). Para forzar borde positivo del canal basta un control integrado en escala logarítmica, con un término crítico de orden $\log\log R$. No se ha probado su hipótesis dinámica en el ajuste físico. |

## Qué aporta el cambio de fuente

En la representación relativista conservada, $T_{00}$ a momento cero no contribuye a la señal de masa positiva. Restarlo no cambia esa señal. En la red la resta modifica la proyección espacial libre de $(-1,1,1)$ a una dirección proporcional a $(0,1,1)$. La fracción escalar pasa de $1/9$ a $2/3$. La segunda combinación deja también $1/3$ en el doblete. Incluso si el doblete queda debajo se conserva margen para pequeñas perturbaciones. Este cálculo evita basar toda la cota en el signo de un desdoblamiento que puede ser muy pequeño.

La comparación racional del manuscrito temporal es estrecha. Se tiene $\log(17/13)=0,268264$ frente a $\log(21/16)=0,271934$. La diferencia es $\log(273/272)$. El control se obtiene de una cota espectral, sin estimar por valores absolutos el término de cada plaqueta. La restricción $\kappa\le2^{-45}$ es sólo una elección segura en las cuentas del manuscrito. No se optimizó.

## Pregunta pendiente precisa

Sobre la diagonal isotrópica, para la fuente nueva $Y$, probar el control superior de
$$
   \int_{\beta_0}^{\beta_1}\beta\,\langle W\mathcal R\rangle_\beta\,d\beta
$$
por $12\log(21/16)$ en el orden de límites físico, con $W$ y $\mathcal R$ de [FUERZA_Z](FUERZA_Z.md). Si falla, investigar el control integrado (Z4). Es imprescindible comprobar el paso de la inserción de hipercubo al tensor renormalizado y no intercambiar la proyección a momento cero con el límite local sin control de volumen. Una solución para este canal tampoco exime de verificar el argumento del tensor para todo el espacio físico y el alcance en grupos de calibre.

Los [30 controles de dependencias de Lean](LEAN_Z.txt) respaldan las implicaciones algebraicas. Los dos cálculos de banda y los límites necesitan revisión matemática. No se afirma una solución del problema de Clay ni prioridad sobre la bibliografía.
