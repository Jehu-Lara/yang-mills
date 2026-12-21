# Registro de verificación formal y alcance

[Dictamen](CURVATURA.md) · [Código de prueba](Check.lean) · [Enunciado de revisión](Revision.lean) · [Salida reproducible](LEAN_R.txt)

## 1. Método de comprobación local

Se adoptaron aquí la separación de enunciado y prueba, la compilación desde cero y la inspección de axiomas. El [Comparator de Lean](https://github.com/leanprover/comparator) y un segundo núcleo como Nanoda ofrecen controles que **no** se ejecutaron en esta entrega. El archivo de enunciado local importa la biblioteca de prueba y comprueba su tipo en el mismo Lean. Comparte las definiciones y el entorno. Esto no identifica por sí solo la correspondencia con el problema físico.

## 2. El teorema que sí pasó

En [Check.lean](Check.lean), buscar «heatWilson». En [Revision.lean](Revision.lean) se vuelve a escribir el objetivo como «target» y se asigna al teorema «accepted». Sea
$$
   F(s)=\sum_i w_i e^{-sT_i},\qquad w_i,T_i\ge0
$$
para una lista finita arbitraria. El resultado certificado, especializado a los números reales, se lee
$$
 l\ge100000,\quad 2F(l/4-1)\le99F(l)
 \quad\Longrightarrow\quad
 l^2\big[F(l-1)F(l+1)-F(l)^2\big]\le10F(l)^2 .
$$

La declaración usa un anillo conmutativo linealmente ordenado y una función «Expo» que vale 1 en cero, es no negativa, transforma sumas en productos y domina la tangente $1+x$. No se añadieron esos hechos como axiomas globales. Son campos explícitos de la estructura que se entrega como argumento. Se usan auxiliares con $4q=1$, $5lc=12$, $c\ge0$ y $2560d=3$, que en los reales existen. No se necesita dividir por la masa en el núcleo. Para enunciar $R'_l$ como razón se requiere además $F(l)>0$. No se instaló Mathlib ni se formalizó una instancia concreta de la exponencial real.

La prueba va de las propiedades de «Expo» a las cotas de la exponencial, al control por átomo, a la inducción sobre listas y al producto exacto de los momentos vecinos. El objetivo final no pide como hipótesis la cota del segundo momento ni la varianza. Se verificaron también desigualdades de las formas de ciclos, el promedio de signos, la comparación racional de Bessel, la aritmética del cruce de Riccati, dos identidades para medidas de dos niveles y la parte algebraica de la [estimación cinemática](MASA_R.md). Cada declaración conserva sus premisas en el código.

## 3. Qué hay que verificar todavía

| Tramo | Estado |
|---|---|
| Lista espectral finita y condición (H) hasta la cota con 10 | Comprobado por Lean sin admisiones. |
| Integrales generales y representaciones espectrales | Argumentos de análisis escritos. El certificado de listas no cuantifica sobre medidas continuas. |
| Coeficientes de Fourier, producto de transferencias, vacío, convergencia de la banda y sus derivadas | Manuscritos previos y cálculos auxiliares. Falta la construcción formal de esos objetos. |
| Comparación de calor | Hay certificados de desigualdades de matrices y constantes. Quedan fuera la integración de Bessel, la transformación de Poisson, el límite uniforme y la deducción de (H) a partir de Wilson. |
| Varianza a masa fija y mezcla | Álgebra verificada. La integración por partes, Brascamp–Lieb, las leyes de probabilidad y el paso a la representación de Lorentz se justifican en papel. |
| Masa invariante en el ajuste físico | No se ha probado el margen dinámico. No hay un teorema formal ni manuscrito completo de la brecha de Clay. |

## 4. Reproducción y límites de confianza

Se usó [Lean 4.27.0 oficial](https://github.com/leanprover/lean4/releases/tag/v4.27.0) para Windows, con hash SHA-256 del ZIP «9f93a4f467aa8a14a52aafd60b6fbbc41e85970c0831d9118f3b2fe90bedd38b», cotejado con el registro de la auditoría anterior del proyecto. Se extrajo localmente el subconjunto necesario de binarios y bibliotecas. Sólo se importa Init en la solución. Desde esta carpeta ejecutar con Python 3 «python comprobar_lean.py» o pasar como primer argumento la ruta a lean.exe de esa versión.

[El verificador](comprobar_lean.py) copia únicamente los dos archivos Lean en una carpeta temporal nueva, compila con las advertencias tratadas como errores y comprueba las salidas de «#print axioms». El [registro](LEAN_R.txt) incluye la versión, huellas de los dos archivos, las definiciones principales y 36 consultas de dependencias. En el objetivo final aparecen sólo propext, Classical.choice y Quot.sound. La verificación de formato del script es auxiliar. La comprobación de términos corresponde al núcleo de Lean. El número de consultas no mide qué porcentaje del problema físico está formalizado.

## 5. Segundo objetivo formal

En «Revision.physicalBound», $P$ representa los momentos de $x=m/\sqrt{U}$ hasta orden ocho. El registro «Moments» exige positividad para polinomios no negativos de la forma $ax+bx^2+cx^4+dx^6+ex^8$. Esto se satisface integrando bajo la ley de masa normalizada y no exige asignar valores a funciones arbitrarias no integrables. Con $A=t^2U$ y $B=\operatorname{Var}_{P_t}(tE)$, la premisa cinemática es (25). El otro supuesto es $8t^2 B_4<32$, escrito con las componentes normalizadas del registro. Lean demuestra $B<12$ para esa instancia abstracta. El margen uniforme al tomar límite superior requiere un margen uniforme en la premisa, como se pide en [CINCO_MOMENTOS](CINCO_MOMENTOS.md). Todavía no se ha certificado que las correlaciones de Wilson satisfagan esas premisas.

## 6. Refutación y mejora del margen

«Ciclos.slopeGain» y «Ciclos.wrongMass» comprueban los últimos pasos algebraicos de [la revisión del contraejemplo](MASA_R.md). «Ciclos.tangentFraction» y «Ciclos.meanBarrier» prueban la tangente y la exclusión $w\ge239/20$ bajo las condiciones algebraicas de [MARGEN_65](MARGEN_65.md). La prueba del límite superior, las identidades de derivación y la interpretación de los momentos son manuscritas. El umbral 6,5 usa un argumento distinto de «Revision.physicalBound», cuya premisa de margen sigue siendo 4.
