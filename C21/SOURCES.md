# Source audit and review scope · 21 December 2026

This note uses the [November 10 assessment](https://alexisdpc.github.io/yang-mills/references/assessment-1-2026-11-10.pdf), §§3–5, 7.1 and Appendix A, pp. 23–25. It concerns the October formal package. The [group index](https://github.com/yang-mills-group/submissions) lists the November perturbative matching package separately. The [KITP statement page](https://www.kitp.ucsb.edu/statement-by-the-yangmills-working-group) and [verification repository](https://github.com/yang-mills-group/YM) showed a November 25 update. The results of external formalizations are inputs as described in the assessment. No third-party build or audit of the full proof is claimed here.

## Definitions inspected in the original package

The links below track main and the Git blob identifiers record the versions consulted. These identifiers refer to individual files. The normalization uses the two-dimensional defining representation.

| Source | Readout | Git blob |
|---|---|---|
| [MatrixGroup](https://github.com/yang-mills-group/YM/blob/main/submissions/openai-20261028/submission/YM/Gauge/MatrixGroup.lean) | price is one minus real trace divided by representation dimension | 9db6c958d7502f354bb0562cec862ac6b7fd2364 |
| [Law](https://github.com/yang-mills-group/YM/blob/main/submissions/openai-20261028/submission/YM/Wilson/Law.lean#L29-L58) | negative exponent with positive energy | 89ac2a90f9b29bb36145a84001277dd579af7993 |
| [LatticeFamily](https://github.com/yang-mills-group/YM/blob/main/submissions/openai-20261028/submission/YM/Extraction/LatticeFamily.lean#L26) | Family.seen calls O with the token weight and coordinates | 371977b5d05db4408d7b6ec66952ac169da143dd |
| [Construction](https://github.com/yang-mills-group/YM/blob/main/submissions/openai-20261028/submission/YM/Source/Construction.lean#L24-L105) | Family.O, factory, fixed section, reality and signed symmetry | a038ae8fbb47685de7f2dad12bbfda61c5c7e056 |
| [Insertion](https://github.com/yang-mills-group/YM/blob/main/submissions/openai-20261028/submission/YM/Source/Insertion.lean#L73-L116) | TransferData.cylinder, terminal.symm, initial and Based.orients | cf95522abfc3eacc307180b161a77b5c626d6975 |
| [Reference](https://github.com/yang-mills-group/YM/blob/main/submissions/openai-20261028/submission/YM/Labels/Reference.lean#L58-L78) | Frame.scaled multiplies by a power specified by the second grade | 7137f5304e19eab05c6bc0b6a97cc0be7445301b |
| [Local](https://github.com/yang-mills-group/YM/blob/main/submissions/openai-20261028/submission/YM/Source/Local.lean#L82-L147) | Projects, SectionData.evalC, places, Sound, unit and covariance | 09a6fb954cbd7cd1807a70356e8966e2ed54413c |
| [Basis](https://github.com/yang-mills-group/YM/blob/main/submissions/openai-20261028/submission/YM/Labels/Basis.lean#L48-L58) | real homogeneous frame and grade bound | c45887e0b158b9466fe566fda384af9926595 |

The spacing is the selected sequence $a_N$ of the history, physical length $L_p$, integer side $L_p/a_N$, and $\beta_{N,p}/\log(1/a_N)\to b_*>0$ per assessment. The group identifies $\beta=1/g_0^2$ in its own convention. No conversion to another definition of $g_0$ is used. Weight four cancels the prefactor $a_N^{-4}$ exactly in [B5 §6](B5.md). The inverse map is given abstractly. I found no numerical matrix for the chosen diagonal observable in these definitions. The November one-page PDF could not be read through its raw URL in this search. I have not transferred assumptions from November to October.

## Comparisons deserving attention

* The [Delphi / Palomar entry](https://delphi.science/r/palomar/PALOMAR-2026-12-12-000048) and [Alexander repository](https://github.com/stalex444/yang-mills-collar-reduction) study uniform predictor variance decay for a dense family and a transfer operator. They give an abstract reduction, with a stronger two-collar condition failing in a gapped model. Our [shifted-cut argument](B7.md) concerns the loss incurred by restricting the differentiated links of a variational certificate for two translates of one field. Neither estimate supplies the other without further work.
* [Hexagon 2611.00543v1](https://hexagonmath.org/2611.00543v1) describes an explicitly conditional tunneling route. [2610.00341v7](https://hexagonmath.org/2610.00341v7) retains a missing uniform cube estimate. [Preprints v4](https://www.preprints.org/manuscript/202611.1282) reports limited coupling ranges. [Suzuki v2](https://arxiv.org/abs/2612.28122) discusses Bianchi identity violation and monopole currents. None of the claims inspected provides the needed bound on the two overlaps across the chosen trajectory.
* [rStation 17](https://rstation.ai/problems/yang_mills/papers/17) and [18](https://rstation.ai/problems/yang_mills/papers/18) address different geometries with static charges at fixed spacing. The free-wall counterexample cannot be transferred to the vacuum periodic case. Both URLs were already in the previous inventory. See also [current discussions](https://rstation.ai/problems/yang_mills/discussion).
* Related methods include [zero modes in four dimensions](https://arxiv.org/abs/2303.01008), [twisted boundary conditions](https://arxiv.org/abs/1409.1445) and [coordinate-space lattice methods](https://arxiv.org/abs/hep-lat/9502017), [control variates](https://arxiv.org/abs/2307.14950) and [multilevel correlators](https://arxiv.org/abs/2406.12656). These references provide context, not verification of (1), (3) or (11). No priority claim.

## What is checked

With Python 3.11 and Lean 4.27.0 run the following from the extracted directory, passing the installed executable's full path.

~~~text
python check.py PATH_TO_LEAN_EXECUTABLE
python one_link.py
~~~

The first program compiles [Escalas.lean](Escalas.lean) with Init only in a clean temporary directory. Fourteen theorem reports use only propext, Classical.choice and Quot.sound. There are no placeholders in this file. It checks completion of a square, symbol and color arithmetic, the mode-count difference, the dyadic increment, its telescoping over arbitrary finite prefixes, cleared products, threshold propagation, an order cancellation, margin and shifted-cut inequalities. It does not formalize the group integrals, projection, stationary phase, spectral limit, analytic inequalities or mass gap.

The rational tests reconstruct the six-column Gram from the incidence counting formula and test augmented ranks. The test of (3) uses the elementary Gaussian symbol only and rectangular aspect ratio eight, not the iterated limits. It gives 2.50620, 1.79690, 1.70693, 1.67967 at short sides 4, 8, 12, 16 against the predicted 1.64493. The synthetic Laplace tests use 100 dyadic scales in each of four models. A first unscaled floating-point test underflowed. The current check evaluates the relative gain with stable log1p and expm1 and compares the direct evaluation away from underflow. The separate one-link check is an exact rational test with analytic Taylor bounds. [Lean and numerical output](CONTROL.txt) · [One-link output](ONE_LINK.txt).

Review questions in priority order are whether the periodic central chart and zero-mode remainder justify the scalar claim, whether the fixed jet determines the asserted leading Fourier symbol for every allowed section, whether the signed lift covers the intended quotient, and whether the shifted half conditioning uses exactly the admissible interior links.
