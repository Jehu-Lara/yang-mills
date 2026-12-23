# Lean package

`Ym/` is the library of [F21](../../F21/lean_beta_1_5/README.md), copied unchanged. `Y22/` is new.

| File | Content |
|---|---|
| `Y22/Statement.lean` | The statement, importing Mathlib only. Start here |
| `Y22/Bridge.lean` | `statement_holds` and `sanity_holds`: that statement is true |
| `Y22/Gauss.lean` | The weight `exp(β x·y)` as a Gaussian integral, and its moments |
| `Y22/Linea.lean`, `Y22/Lista.lean` | The kernel lemma, link by link: `paso`, `lista`, `una_linea` |
| `Y22/Lineal.lean` | Energy of the line and the linear bound for even side: `linea_J`, `no_hueco_lineal`, `lineal_par` |
| `Y22/Tipo.lean`, `Y22/Cadena.lean`, `Y22/Impar.lean` | Positive-type kernels and odd side: `kk_gr`, `lazo_impar`. The theorems for every side are here: `lineal`, `cota_lineal` |
| `Y22/Cierre.lean` | Consequences: `lado_lineal`, `caja_fija_lineal`, `criterio_lineal`, and a false neighbour |
| `Y22/Caja.lean`, `Y22/Par.lean`, `Y22/Criterio.lean` | Dirichlet form, centre symmetry, reflection positivity, and a first version with a logarithm |
| `Y22/Controles.lean` | False neighbours refuted, and the constant 1/4, which is attained |
| `Repite.lean` | Replays every declaration through the kernel |

Lean 4.27.0 and Mathlib v4.27.0:

~~~sh
lake exe cache get
lake build
lake env lean --run Repite.lean Y22.Impar
~~~

The archived outputs come from calling `lean` on each file. A full `lake build` of this package was still running when it was uploaded; the first modules had passed.

`axiomas.txt` lists the axioms of the main theorems: `propext`, `Classical.choice`, `Quot.sound`. `repeticion_nucleo.txt` is the output of the replay. It uses Lean's own kernel, not an independent checker. Comments in the code are in Spanish.

The copies that must fail are outside the package, in [`../alteradas/`](../alteradas/).
