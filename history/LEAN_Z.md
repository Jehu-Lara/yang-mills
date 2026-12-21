# Qué comprobó Lean en la tanda del presupuesto

[Dictamen](TRANSPORTE_Z.md) · [Código Lean](Presupuesto.lean) · [Verificador](verificar_Z.py) · [Registro final](LEAN_Z.txt)

Se usó Lean 4.27.0 oficial con Init. Con Python 3 y Lean instalado, ejecutar desde esta carpeta «python verificar_Z.py ruta/al/lean». El verificador copia el archivo a un directorio nuevo, trata advertencias como errores, comprueba el resultado del compilador y examina las dependencias impresas. Las 30 consultas finales no arrojan admisiones ni dependencias fuera de propext, Classical.choice y Quot.sound. No se usó Comparator ni un segundo núcleo.

* **Presupuesto.** El funcional «Resto» expresa la positividad sobre polinomios cúbicos en $[0,1]$. «momentos» y «transporte» demuestran las desigualdades multiplicadas por sus denominadores bajo el control de peso. «cruce» y «testigo» verifican la razón racional de dos niveles y una tolerancia de perturbación. «fuerza» usa las dos identidades de integración por partes como premisas.
* **Hamilton.** «umbral» y «presupuesto» tratan la cola de masa relativa a lo sumo $27/13$. «fijo», «contraccion», «aislado», «margen» y «paso» prueban cálculos de constantes bajo hipótesis escalares. El nombre del espacio de declaraciones no implica la formalización de un operador hamiltoniano.
* **Cotas y Enlace.** Se incluyen la suma de cuadrados sugerida por Opus, la contradicción local de la barrera sugerida por Neon, las dos opciones de energía de borde y las expansiones polinómicas de las seis grapas, las trazas y la combinación de tres inserciones.

**Sin formalizar.** El cálculo de Haar, la fórmula de transferencia, los operadores no acotados, el álgebra de Fourier por soportes, la estimación de Cauchy, los límites y los argumentos de análisis están escritos en los manuscritos. Lean no prueba que los supuestos del funcional se cumplan para la medida física. Tampoco se ha demostrado en papel la desigualdad en el continuo isotrópico.

[Pruebas numéricas](probar_Z.py) con Python y NumPy, [salida](PRUEBAS_Z.txt). Se usaron 3.000 distribuciones con fracciones y 2.000 conjuntos de seis grapas unitarias para verificar identidades. No son simulaciones de la medida de Wilson.
