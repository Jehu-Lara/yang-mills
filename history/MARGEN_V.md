# Yang–Mills 4D · La varianza de masa y las correlaciones de reposo

20 de diciembre de 2026, México. Revisión. [Antecedentes y fuentes recientes](FUENTES_V.md) · [Expediente anterior](CURVATURA.md) · [Lean](LEAN_V.md)

**Resultado.** No logré demostrar ni refutar $\limsup\operatorname{Var}_{\pi_t}(tm)\le6{,}5$ en la trayectoria física de Wilson. Obtuve una reducción a correlaciones ordinarias de tres separaciones, un argumento directo de acoplamiento fuerte y dos objeciones a justificaciones que podrían llevar a una conclusión equivocada.

## 1. Qué se consiguió probar y bajo qué condiciones

1. [En la teoría límite](REPOSO_V.md), bajo los supuestos espectrales del tensor, el margen es equivalente al mismo margen para la ley de masas de una sola correlación $Q$ de $T_{11}$ completo a momento espacial cero, con segunda diferencia en cada mitad. Se puede estudiar incluso sin conocer el borde de masa. Es crucial cambiar de componente, porque $T_{00}$ pierde la señal masiva al fijar momento cero.
2. Basta obtener para tiempos largos $Q(t/2)Q(3t/2)\le2Q(t)^2$. En papel se obtiene varianza de reposo a lo sumo 4 y el certificado algebraico da $16/3$. Si se buscan condiciones necesarias, [la familia (34)](RESPUESTA_V.md) admite también una refutación. El fracaso aislado del factor 2 no refuta el margen.
3. [En la propia medida de Wilson SU(2) a acoplamiento fuerte](WILSON_V.md) la desigualdad sale del peso relativo del estado escalar en un observable de plaquetas con signos fijos. La prueba manuscrita usa la banda del expediente anterior. La interacción de color en el enlace compartido y el cubo cerrado ordenan el escalar y el doblete. Las constantes son uniformes en los volúmenes espaciales indicados. La fuente aún no está identificada con el tensor renormalizado del continuo. La misma uniformidad falla si se permite sintonizar los coeficientes de la fuente con el tiempo.
4. [En un regulador finito](RESPUESTA_V.md), (35) da el cambio exacto del cociente al variar el inverso de acoplamiento. Se cancelan los términos de vacío y los términos afines en la separación. Partiendo del factor 2, un incremento logarítmico firmado no superior a $\log(21/16)$ sería suficiente con la comparación analítica. **No hay todavía una estimación de esa integral al crecer el inverso de acoplamiento**, ni un paso uniforme a la proyección de momento cero en la fase reconstruida.

## 2. Un control que sí descarta una vía de prueba

En (24) tomar $\sigma(dm)=m^\alpha dm$ con $\alpha>-1$. El cambio de variables $Y=tE$, $R=m/E$ produce variables independientes
$$
 Y\sim\mathrm{Gamma}(13+\alpha,1),\qquad
 R^2\sim\mathrm{Beta}((5+\alpha)/2,7/2).
$$
Se obtiene separando la potencia $E^{12+\alpha}$ del factor $R^{4+\alpha}(1-R^2)^{5/2}$. Para $\alpha=1$, $\mathbb E R=3465\pi/16384$ y
$$
 \operatorname{Var}(tm)=1260/13-196(3465\pi/16384)^2
             \simeq 10{,}4019.
$$
Constante a todo tiempo, excede el margen. Esta ley es positiva, temperada y localmente finita. Refuta una deducción que use sólo esas propiedades y el núcleo de Lorentz. No se ha construido una teoría de Wilson con esta ley. Para un borde positivo $M$ con peso $(m-M)^6 dm$ cerca del borde se obtiene asimismo varianza límite 7 por el cambio $t(m-M)$, aun habiendo una brecha en la medida. El margen es una condición más restrictiva que la mera existencia de una brecha.

## 3. Comprobación de las revisiones

* [Auditoría del artículo de Faizal y Shabir](AUDITORIA_V.md). Se verificaron signos en el PDF y se compararon las afirmaciones con el apéndice. La cota inferior sola no da la superior. Una premisa adicional del apéndice puede reparar ese paso. La conversión de unidades y D.49 tienen problemas distintos. No se infiere una refutación de todo el artículo.
* [Registro de Lean](LEAN_V.txt). Compilación limpia y 55 consultas de dependencias, 21 de esta ronda. Se verifican implicaciones algebraicas. Las hipótesis dinámicas de la medida física quedan fuera.

La búsqueda no localizó una certificación pública del mismo margen en el continuo. No se atribuye prioridad. El [CMI](https://www.claymath.org/millennium/yang-mills-the-maths-gap/) sigue mostrando el problema como abierto.
