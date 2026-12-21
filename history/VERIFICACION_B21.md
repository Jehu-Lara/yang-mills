# Alcance de las verificaciones

[Dictamen](WILSON_B21.md) · [Lean](Colectiva.lean) · [Registro Lean](LEAN_B21.txt) · [Ensayos](control_B21.py) · [Salida](CONTROL_B21.txt)

## Lean 4.27.0

[El verificador](verificar_B21.py) copia únicamente el archivo fuente en un directorio nuevo, limpia las rutas Lean del proceso y compila con advertencias tratadas como errores. Comprueba la versión, el hash y las dependencias declaradas por #print axioms. Compilaron 17 resultados con Init. Se registraron únicamente propext, Classical.choice y Quot.sound o sus subconjuntos. Para reproducir con Lean en PATH y Python con NumPy, desde esta carpeta o el paquete de pruebas se ejecuta

```powershell
python verificar_B21.py
python control_B21.py
```

| Grupo | Qué verifica | Qué falta |
|---|---|---|
| Colectiva, 10 resultados | Cuadrado del residuo y criterio suficiente, óptimo, álgebra dual, determinante de dos réplicas, desplazamiento del segundo momento, Cauchy–Schwarz en listas, propagación de paridad y tamaño de superficie dado el cierre proyectado | Construcción de la integral de Wilson, marginales, resolución de Poisson, proyección de ciclos, comparación analítica, prueba del rango del espacio concreto |
| Holonomia, 7 resultados | Identidades de cuaterniones y esfera, derivada del observable neutro, álgebra de las cotas de Poincaré y entropía, cancelación de potencias radiales | Reducción por árbol y lazos, geometría de Haar, integración angular, cotas asintóticas y su interpretación |

No se formalizó el teorema físico (15) ni se recompiló la construcción de terceros. Los resultados analíticos de B21 son argumentos de manuscrito que requieren revisión independiente.

## Controles numéricos

En tres tamaños se comprobaron las acciones de configuraciones de referencia de SU(2), una transformación central y un cambio de calibre. En otros tres tamaños se comprobó el cierre de la hoja y se contrajeron los índices de Haar de un plano. Se verificaron la identidad de dos réplicas y la minimización sobre 100 espacios finitos aleatorios. El caso de umbral usa transformadas sintéticas de ley gamma y no pretende estimar la masa de Wilson. El primer intento con 10 000 escalas aún sobrepasaba la tolerancia asintótica 0,012 para el orden 6. Se aumentó a 100 000 sin cambiar la tolerancia. No se simuló la medida física a acoplamiento débil.
