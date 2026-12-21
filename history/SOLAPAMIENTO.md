# Yang–Mills 4D · Qué se puede probar sobre una respuesta de frontera

20 de diciembre de 2026, México · Documento para revisión matemática · [Etapa anterior](DICTAMEN_T00.md) · [Fuentes y versiones](FUENTES_SOLAPAMIENTO.md)

**Resultado central.** No he probado ni refutado la desigualdad en el límite físico isotrópico. Obtuve una prueba manuscrita en un régimen de Wilson SU(2) a malla fija y una obstrucción que sí se aplica cuando el acoplamiento inverso crece logarítmicamente. El alcance de las dos conclusiones es diferente. Los argumentos están sujetos a revisión independiente.

## 1. El objetivo

Sean $J(t)$ los momentos reflejados de la inserción renormalizada de densidad con la prueba diferenciada y la diferencia temporal de [CURL_T00](CURL_T00.md). Para $J(0)>0$ se busca, a $t_n=2^n t_0$ tardío,

$$
 \alpha(t_n)^2=\frac{J(t_n)^2}{J(0)J(2t_n)}
   \ \ge\ A\,\frac{2^{-12n}}{n+1},\qquad A>0. \tag{P+}
$$

La reducción anterior usa sumabilidad, positividad espectral, localidad, conservación, covariancia e identidad de carga (W). Aun si se probara (P+) en una sucesión de medidas habría que cerrar esos enlaces con la construcción exacta y su fase.

## 2. Qué cambia con las nuevas pruebas

| Documento | Conclusión para contrastar |
|---|---|
| [Borde espectral y refutación](BORDE_SOLAPAMIENTO.md) | La cota pide una brecha y peso suficiente cerca del primer borde. Una modificación local de un tensor masivo conserva su carga y puede destruir (P+). Esto refuta una deducción basada sólo en esos axiomas. La modificación cambia el comportamiento ultravioleta. |
| [Cota en Wilson 4D SU(2)](WILSON_SOLAPAMIENTO.md) | Para una fuente explícita de seis plaquetas diferenciada, $\alpha_L(n)^2\ge c(1+nD)^{-3/2}$ con $D=s^2(r^2+s^2)$, $r=I_2(B)/I_1(B)$, a acoplamiento espacial inverso $s$ suficientemente pequeño. Admite $B$ temporal fijo arbitrario con umbral dependiente de $B$, y un rectángulo uniforme cerca de cero que incluye la diagonal isotrópica pequeña. |
| [Anexo de uniformidad](BANDA_UNIFORME.md) | La estimación de la banda se basa en una actualización de un enlace por vez del logaritmo del vacío y en los soportes de Fourier. Se separa el control por enlace del control de la derivada entera. Se precisan los radios cualitativos, sin umbral numérico certificado. |
| [Redes desnudas en el ajuste físico](REDES_WILSON.md) | En grupos compactos conexos, las holonomías de una malla gruesa de segmentos largos se aproximan conjuntamente a Haar bajo las condiciones geométricas indicadas. Una lectura limitada a esa red pierde asintóticamente toda la señal de fuentes interiores centradas con norma ordinaria de crecimiento polinómico. |
| [Pérdidas angulares por ciclos](GIRO_WILSON.md) | En los toros físicos se expresa la pérdida total del ángulo como suma de defectos de proyección positivos. El bosque inicial cuesta cero. Se acota la cola de representaciones de cada enlace, preservando las cancelaciones entre entornos. Sigue faltando controlar la suma sobre los ciclos de la pared. |

El cálculo de banda usa primero tiempo infinito a sección fija. Usa $d,h$ en pasos de malla fijos y una fuente elegida por su simetría. No intercambia ese orden con la extracción de la teoría de octubre ni identifica los coeficientes de las plaquetas con su tensor renormalizado. En cambio la identidad de pérdidas angulares y la pérdida de información por redes largas se aplican directamente en los toros finitos antes del límite.

## 3. Cuatro intentos de romper la prueba

1. **Un estado demasiado débil en el borde.** El coseno cancela el exponencial principal. Si se suprime el peso del borde mediante un polinomio de la masa invariante, la cota puede fallar incluso con carga correcta. La ley de corta distancia y los elementos de matriz concretos importan.
2. **Interacciones que se vuelven pequeñas en la diagonal.** El desplazamiento de segundo orden entre plaquetas vecinas es estrictamente positivo pero su coeficiente se anula al apagar la interacción temporal. En tres dimensiones espaciales el término de cubo es del mismo orden en la diagonal. Se incluyeron ambos, y su dependencia de momento coincide con la expansión de Münster en el orden común. El [contraste](FUENTES_SOLAPAMIENTO.md) registra los antecedentes.
3. **Intercambiar infinito temporal, infinito espacial y malla cero.** Se hizo explícito en qué orden se obtiene la cota de banda. Tomar $s$ pequeño para cada $B$ no permite elegir $s=B\to\infty$.
4. **Proyectar primero en lazos macroscópicos para retener el modo lento.** La cota de densidad conjunta impide ese paso si se conservan únicamente los segmentos desnudos de la malla especificada. No implica que las paredes microscópicas pierdan el solapamiento. La suma de proyecciones sobre ciclos cortos o la información de caminos suavizados puede comportarse de otra forma.

## 4. Primera desigualdad que falta en la propia medida

En [GIRO_WILSON, fórmula (14)](GIRO_WILSON.md) el número $R'_l$ es el error cuadrático relativo de predecir la señal en la posición $l+1$ usando un múltiplo óptimo de la de $l-1$, ambas sobre las mismas paredes. Basta controlar a separación física grande

$$
 \limsup_{\rm extracción}\sum_{l=1}^{2r-1}
   \min(l,2r-l)\log(1+R'_l)
   \le 12n\log 2+\log(n+1)+C,
 \qquad 2ra\to 2^n t_0 .
$$

Esta igualdad de objetivo con (P+) no es por sí misma un progreso dinámico. La parte que permite abordar enlaces concretos es (15)–(16), donde sólo quedan entornos de los ciclos tras centrar y truncar con error controlado. Una vía suficiente sería que $R'_l\le p/l^2$ con $p<12$ después de una escala física fija y que la contribución inicial fuese acotada. En el ajuste de Wilson no he probado ese coeficiente. Si el espesor del borde resulta insuficiente para (P+), [la suma ponderada exacta](BORDE_SOLAPAMIENTO.md) sigue ofreciendo una vía que exige sólo brecha.

## 5. Verificaciones

[Script local](prueba_solapamiento.py) · [Resultados](CONTROL_SOLAPAMIENTO.txt) · [Fuentes](FUENTES_SOLAPAMIENTO.md).

Los controles cubren factores de Bessel, geometría de las caras, conteo de índices del cubo, dispersión a orden bajo, sumas de momentos y truncación radial. No son una simulación de Wilson a acoplamiento débil, una prueba de los restos analíticos ni una verificación formal. No se atribuye prioridad. No se publicaron archivos ni se ejecutaron modelos externos.
