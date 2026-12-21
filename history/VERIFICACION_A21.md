# Controles de la ronda A21

[Dictamen](MALLA_A21.md) · [Fuente Lean](Malla.lean) · [Registro limpio](LEAN_A21.txt) · [Ensayos](CONTROL_A21.txt)

## Prueba formal local

Con Lean 4.27.0 se compiló [Malla.lean](Malla.lean) en un directorio temporal nuevo, sólo con Init, advertencias como errores. Se revisaron las dependencias de 19 resultados mediante #print axioms. Sólo aparecieron propext, Classical.choice y Quot.sound, o subconjuntos. [El verificador](verificar_A21.py) acepta la ruta a lean.exe como argumento. Para reproducir desde la carpeta de la entrega con Lean en PATH y Python con NumPy ejecutar

```powershell
python verificar_A21.py
python control_A21.py
```

| Grupo | Comprobación exacta | Alcance que queda fuera |
|---|---|---|
| Malla, 10 | Paso de prefijos abstractos, ejemplo triangular, álgebra de ventanas, suma telescópica, defecto, testigo positivo, suma de filas, cono con error, colapso y reescala polinómica | Integrales, Cauchy de funciones, convergencia analítica, desigualdades espectrales y estimaciones de Fourier |
| Caminata, 3 | Identidad de Green hasta un número finito de pasos para un operador aditivo, cancelación armónica y monotonía de ocupación | Salida infinita, estimación de esperanza y límite de la esfera |
| Angulo, 3 | Dos tangentes dadas, propagación de un presupuesto afín por inducción y obstrucción a un testigo en borde cero | Teorema de Laplace, logaritmos, Jensen, suma armónica y desigualdad dinámica (15) |
| Wilson, 2 y Haar, 1 | Contradicción algebraica de la constante, comparación de cuarta potencia y cancelación de una integral bajo cambio de signo | Construcción de Haar, Peter–Weyl, min–max y campo físico |

La [prueba numérica](control_A21.py) ejecuta mezclas de 11 energías con semilla fija, controles de escalas y caminatas 4D deterministas con residuo de probabilidad inferior a $10^{-14}$ en los casos calculados. Su salida es aproximada. No muestrea la medida de Wilson. No se ha recompilado la construcción externa del grupo.
