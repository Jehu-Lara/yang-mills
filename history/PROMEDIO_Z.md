# Una alternativa al presupuesto puntual

[Dictamen](TRANSPORTE_Z.md) · [Señal física y medida](REPOSO_V.md)

**Proposición.** Sea $Q(t)=\int_{[0,\infty)}e^{-tE}\nu(dE)>0$ finita para $t>0$, con $\nu$ positiva y $\int_1^\infty t^6 Q(t)\,dt<\infty$. Sea $D(t)=Q(t/2)Q(3t/2)/Q(t)^2$ y $c=\log(4/3)$. Si para cierto $T>1$ y todo $R$ grande
$$
 \int_T^R\log D(t)\,\frac{dt}{t}
       \ \le\ 7c\log R+c\log\log R+O(1), \tag{Z4}
$$
entonces $\inf\operatorname{supp}\nu>0$. Se fijan unidades de tiempo. La $Q$ de (30) cumple la hipótesis de integrabilidad. No he demostrado (Z4) para esa $Q$ física.

El criterio tolera picos. En particular basta $D\le(4/3)^7$ finalmente. Su objetivo es un borde positivo en este canal. **No garantiza varianza menor o igual que 6,5**, y para obtener una brecha de todo el sector de vacío aún habría que justificar la identificación del tensor, la ausencia de sectores invisibles y los argumentos de carga del expediente.

## Prueba integral

Poner $g=\log Q$. Las derivadas están justificadas por dominación a tiempos positivos y $g''$ es una varianza. Mediante la segunda diferencia,
$$
 \log D(t)=\int_{t/2}^{3t/2}(t/2-|s-t|)g''(s)\,ds.
$$
Fijado $s$, el núcleo integrado en $dt/t$ entre $2s/3$ y $2s$ da $cs$. En efecto las integrales a izquierda y derecha de $s$ dan $s/2-s\log(3/2)$ y $s\log2-s/2$. Por Tonelli y positividad, para $S=3T/2$ y $x\ge S$,
$$
 A(x):=\int_S^x s g''(s)\,ds\le c^{-1}\int_T^{2x}\log D(t)\,\frac{dt}{t}
          \le 7\log x+\log\log x+C.
$$
Si el borde fuese cero, $-g'(t)\to0$ por concentración de la ley inclinada en el borde. Luego
$$
 g(S)-g(x)=\int_S^x\int_u^\infty g''(s)\,ds\,du
 \le A(x)+x\int_x^\infty g''(s)\,ds
 =x\int_x^\infty A(s)\frac{ds}{s^2}.
$$
La última identidad usa integración por partes y $A(s)/s\to0$. El último promedio es a lo sumo $7\log x+\log\log x+C'$ por integración directa, usando $\log\log(xv)\le\log\log x+\log v$ para $x\ge e,v\ge1$. Por tanto $Q(x)\ge c_0 x^{-7}/\log x$ finalmente. Contradicción con la integrabilidad.

## Caso crítico y control independiente

Para $p>1$ usar en (30) $\sigma(dm)=\mathbf1_{0<m<e^{-1}}\,dm/[m\log^p(1/m)]$. Es localmente finita sin borde positivo. El cambio $v=tm$ da
$$
 Q(t)=h^4 t^{-7}(\log t)^{-p}
      \left[6!+\frac{p\int_0^\infty e^{-v}v^6\log v\,dv}{\log t}
             +O((\log t)^{-2})\right].
$$
En $v\le\sqrt t$ Taylor con segunda derivada acotada para $(1-z)^{-p}$ en $z\le1/2$ controla el error por un múltiplo de $(\log v)^2/(\log t)^2$. El factor de diferencia temporal dividido por su primera potencia da error $O(v/t)$ allí. En el resto la exponencial domina las potencias de $\log t$. Así $\log D(t)=7c+pc/\log t+O((\log t)^{-2})$. La integral de (Z4) vale $7c\log R+pc\log\log R+O(1)$. No se puede aumentar el coeficiente de la corrección logarítmica en esta clase positiva. Tampoco basta $\limsup D=(4/3)^7$.

Neon propuso otra prueba del caso puntual. Para $w(u)=-\log(e^{7u}Q(e^u))$, la cota puntual equivale a $2w(u)\le w(u-\log2)+w(u+\log(3/2))$. Restar $\epsilon e^u$ preserva la desigualdad y, con borde cero, hace que la función tienda a menos infinito. Un máximo a la derecha del intervalo inicial contradice la desigualdad eligiendo el máximo más a la derecha. Al quitar $\epsilon$ se obtiene $Q(t)\ge c_1 t^{-7}$. La comparación en un punto máximo se verifica en «Cotas.barrera». La prueba integral anterior extiende el resultado a un presupuesto acumulado.

## Lectura para el transporte

Cuando la partida tiene un polo visible separado y masa total finita, $\log D_{\rm inicio}$ es exponencialmente pequeña a tiempos grandes. Su integral en $dt/t$ cuesta una constante. Se puede entonces intentar (Z4) directamente para el incremento firmado de [FUERZA_Z](FUERZA_Z.md) en el orden de límites admisible. No se ha justificado una integración conjunta en tiempo y acoplamiento uniformemente en los reguladores. Si sólo se dispone de $D_{\rm inicio}\le2$, su costo puede ser $\log2\log R+O(1)$ y hay que descontarlo del presupuesto.
