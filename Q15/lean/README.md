# Lean package

| File | Content |
|---|---|
| `Q15/Prefijos.lean` | Sequences only: definition of (15) (`Quince`), telescoping, `nucleo`, `barrera` |
| `Q15/Senal.lean` | The signal `Q` (`Senal`), (14) (`Catorce`), `quince_da_brecha` |
| `Q15/Barrera.lean` | `sin_constante_de_escala`; finite-order threshold (`Umbral`) gives (15) |
| `Q15/Umbral.lean` | The two equivalences: `quince_es_grosor`, `quince_es_brecha` |
| `Q15/Reparada.lean`, `Q15/Exacta.lean` | The one-scale criterion and what it is equivalent to |
| `Q15/Fluctuacion.lean` | Mean against variance: `media_contra_varianza`, its exact form, and `varianza_da_quince` |
| `Q15/Controles.lean` | False neighbours refuted, and examples showing that the hypotheses are not empty |
| `Q15/Axiomas.lean` | Prints the axioms; output in `axiomas.txt` |
| `Repite.lean` | Replays every declaration through the kernel; output in `repeticion_nucleo.txt` |

Lean 4.27.0 and Mathlib v4.27.0:

~~~sh
lake exe cache get
lake build
lake env lean --run Repite.lean Q15.Fluctuacion
~~~

`lake build` completed without errors on 23 December 2026 (Windows, prebuilt Mathlib). The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, with no `sorry`. The replay uses Lean's own kernel, not an independent checker. Comments in the code are in Spanish.
