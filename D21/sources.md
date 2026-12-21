# Source versions and verification boundary

The [coefficient argument](renormalization.md) uses the October submission as hosted at [319ecd5274](https://github.com/yang-mills-group/YM/commit/319ecd5274241200b27bb5b143a59133fd670ea6). The table identifies the Git objects consulted. The source is linked rather than vendored.

| File within YM | Git blob |
|---|---|
| [OPE/Measuring/Joined](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OPE/Measuring/Joined.lean) | `e52bf8a73c3140485392bd4dc5c3a1d4a920c8b9` |
| [OPE/Rough/Supply](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OPE/Rough/Supply.lean) | `dec555099d45c087c62d406a12179c7281c95918` |
| [OPE/Replicas/Budget](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OPE/Replicas/Budget.lean) | `64bce09df22cfdf08d05fbfaa63c4c82d5840b8e` |
| [OPE/Rough/Factory](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OPE/Rough/Factory.lean) | `ff1bfafa1cdde820bbbcb8fcaafdeec32fd5814b` |
| [OPE/Columns/SectorCost](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OPE/Columns/SectorCost.lean) | `f183b69b3aea7b35f766e49988fe2f00738011ea` |
| [OPE/Columns/Cone](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OPE/Columns/Cone.lean) | `f69e5756cb188867dc70c268f3d9403c5b14f72a` |
| [OPE/Rate](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OPE/Rate.lean) | `cddd05911276f24b8e282713df813234bfbeec61` |
| [Source/Insertion](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Source/Insertion.lean) | `cf95522abfc3eacc307180b161a77b5c626d6975` |
| [Next/UV_STRESS/Least](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Next/UV_STRESS/Least.lean) | `0fee25d6fb8b7418973fb8e8ce711485b7673677` |
| [Labels/Polynomial](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Labels/Polynomial.lean) | `8701fd8a046871c4240dcadbd2c0f0398c4ff9dd` |
| [Push/RELAY_MARK/Dollar](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Push/RELAY_MARK/Dollar.lean) | `702664032bd8491b70434f0b3b92dbdab52e46b8` |
| [Labels/Reference](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Labels/Reference.lean) | `7137f5304e19eab05c6bc0b6a97cc0be7445301b` |

The [predictor comparison](boundary.md) uses [Stephanie Alexander, Yang–Mills mass gap: a reduction of the transfer gap to collar decay](https://github.com/stalex444/yang-mills-collar-reduction/tree/b50085b61faefc67027e1104f748faefdfd4070d). We compared the registered and repository revisions on 21 December 2026 and read the README and the modules Solution, CollarReduction, TwoCollarCounterexample and FiniteThreshold. No external Lean build is included in our results.

## Scope of the D21 files

* [Transport.lean](Transport.lean) proves a quotient deduction from an inverse, a distance separation premise and the discounted inequality, order comparisons for the rate and obstruction, a shifted quadratic inequality, a width estimate, arithmetic of the top weight, a plateau inequality, a log-convex ratio bound and induction for a geometric contraction. The separation premise and the RG estimate are arguments in the text, not results derived in this local Lean file.
* [Triangle.lean](Triangle.lean) proves the ascending and descending discrete summation identities and combines them into (D4) for all natural lengths in a commutative ring. The elementary logarithmic comparison yielding (D5) as a sufficient condition is in the manuscript.
* [boundary.py](boundary.py) uses exact Python fractions for the three-mode check, finite moment matching and instances of the shifted bound. The general construction of the chains and its asymptotics are analytic arguments.
* The archived scripts and local lemmas are research checks. They do not certify that a theorem statement fully represents Wilson theory or that the hypotheses of any transfer theorem hold in that theory.

The first manuscript to review is [renormalization.md](renormalization.md), especially the **same-family** requirement and the inference from a signed-permutation lift to a nonzero difference. For a challenge independent of the model, check the [pair of reversible chains](boundary.md) and the distinction between log-convex moments and future predictors.
