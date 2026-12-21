# Weight four after removing the unit line

**D21 · Proposed deduction from the October Wilson construction.** The assertion is about the size of the coefficients of a fixed nonconstant reference label. It is not an infrared mass bound. The external results below were read at source level. The local Lean file checks part of the deduction abstractly and does not import the external development.

## 1. A bound that does not require inverting a numerical matrix

Use the family $C$ in the proof of the original [assembled](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OPE/Measuring/Joined.lean#L25-L51). This matters: bare invertibility on an arbitrary family would not suffice. In that proof [noel_columns](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OPE/Rough/Supply.lean#L29) supplies both $C.\mathrm{Makes}$ and a [Package](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OPE/Replicas/Budget.lean#L13-L17) extending [TableTickets](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OPE/Rough/Factory.lean#L18-L30). We require this particular extra structure and the same section and reference frame throughout. No identification of two unrelated existence witnesses is permitted.

Fix fundamental SU(2), weight bound 4, a cutoff $N$ above the reference level, and volume index $p$. On the fixed finite-dimensional reference coefficient space put

* $T=\mathrm{terminal}_{4,N,p}$ and $B=T^{-1}$.
* $P=\mathrm{low}(3)$, the coordinate projector onto weights at most 3, and $H=I-P$.
* $U=\operatorname{im}P$, $v$ the fixed label, $g=\operatorname{dist}_\infty(v,U)>0$.
* $\theta_N$ the positive threshold and $w=\mathrm{scaled}(\theta_N^{-1})Bv$, the coefficients in the fixed section of $a_N^4 I_{N,p}(v)$.

The [polynomial definitions](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Labels/Polynomial.lean#L48-L112) use variables of weights $i+2$ and impose color invariance. Through weight three, only constants and linear terms can occur. There is no invariant linear functional on any jet: the color action is a sum of adjoint actions restricted by linear spatial conditions, and Haar averaging the color of any jet gives zero. Thus $U$ is exactly the unit line. [reads and unit_coord](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Source/Insertion.lean#L111-L126) imply $T(a_N^4 e_0)=a_{\rm ref}^4 e_0$, hence $TU=U$. This is why simply estimating the full norm of $Bv$ would miss the issue.

The key inequality is [discounted in SectorCost](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OPE/Columns/SectorCost.lean#L24-L43), with $d=4,e=3,k=N$. For **every** $x$ there exists $y$ such that
$$
 B y\in U,\qquad
 \|x-y\|_\infty\le f_N\,\|B x\|_1,\qquad
 f_N=\mathrm{gel}(N)(1+\mathrm{columns}_N).
$$
Here the [quota](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Next/UV_STRESS/Least.lean#L19-L21) is evaluated at the **bare** end by [bare_coord](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Source/Insertion.lean#L98-L114). The power of $a_{\rm ref}/a_N$ is $4-(3+1)=0$. Using a fixed intermediate level or the unrestricted front estimate would not give this conclusion.

**Remove the counterterm before applying the inequality.** Choose $x=T H Bv=v-TPBv$. Then $x-v\in U$ and the witness $y$ is itself in $U$. Consequently
$$
 g\le\|x-y\|_\infty\le f_N\|H Bv\|_1\le f_N\|H w\|_1. \tag{D1}
$$
The final inequality holds coordinate by coordinate by [low](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OPE/Columns/Cone.lean#L23-L32), [scaled](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Labels/Reference.lean#L58-L66) and $0<\theta_N\le1$ as used in [issued and pay_back](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Push/RELAY_MARK/Dollar.lean#L107-L125). The threshold is inverted, not multiplied in the forward direction.

By [fare_rate](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OPE/Columns/SectorCost.lean#L136-L146) with index the identity and denominator the schedule scale, the rate is zero. [RateIs](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OPE/Rate.lean#L27-L30) takes the logarithm **before** division by the scale. Equivalently the schedule spacing has rate $-1$ as used in that same proof. Thus for every $\epsilon>0$ and sufficiently fine spacing,
$$
 \boxed{\quad \|H w\|_1\ge g\,a_N^\epsilon\quad} \tag{D2}
$$
uniformly in $p$. The bound is subpower, not necessarily inverse polylogarithmic. The latter does not follow from a zero logarithmic rate. For instance $\exp(-\sqrt{\log(1/a)})$ is eventually smaller than every inverse log power.

## 2. Application to a diagonal lift and failure tests

For a signed-permutation covariant lift of $T_{11}$, take the difference with its 00 image **before** applying D1. The map $B$ commutes with signed permutations by [orients](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Source/Insertion.lean#L113-L114). Homogeneous rescaling and the fixed section commute as well. The difference is odd under swapping 0,1 and has no unit component. In weight four color invariance forces the unique quadratic pairing of two curvature variables. Axis sign invariance keeps repeated planes only. Permutations of the three axes other than the specified one leave just the incident and nonincident sums. Subtraction therefore gives a fixed one-dimensional pattern with coefficient $d_{N,p}$ up to a fixed normalization. If the reference difference is nonzero then $|d_{N,p}|\ge c_\epsilon a_N^\epsilon$.

One sufficient nonvanishing check uses the same covariant, conserved tensor and positive massive spectral weight assumed in [A21](../history/FASES_A21.md). In the rest frame conservation kills the temporal component on positive-mass orbits, while the spatial component has nonzero weight on some positive-mass interval. By continuity of the momentum weights on a compact subinterval away from zero the two components cannot agree as fields. This reasoning uses nonzero massive **weight**, not a positive infimum of its support. Establishing all these spectral hypotheses for the chosen construction remains separate.

For an arbitrary fixed space of local polynomial controls, adjoin its swapped copy and use $I-\text{swap}$ of norm at most two in the Haar quotient. Assuming the traceless auxiliary-torus argument of [C21 §4](../C21/B5.md), this gives
$$
 \delta_\beta(a_N^4 I_{N,p}(T_{11}))\ge c'_\epsilon a_N^\epsilon.
$$
This route entirely bypasses the singular periodic scalar calculation. With [B5](../history/TORCION_B21.md) and $\beta=O(\log(1/a_N))$, the ordinary variance is bounded below by $c a_N^{-4+2\epsilon}(1+\beta)^{-K}$, diverging for $0<\epsilon<2$. For separated bands and translated controls of that class this precludes [B7](../history/FRONTERA_B21.md) when the reflected denominator stays bounded. No such conclusion follows for growing collective fields.

**What could refute this deduction?** A different carrier lacking TableTickets, cutoff-dependent labels tending to the unit, a lift with zero traceless image, or a flaw in the jet-to-symbol argument would each break a specified step. Equivariance alone is inadequate: a scalar $a_N^3$ times the identity on the traceless space is an equivariant invertible inverse transport but violates D1 for fixed nonzero input and subpower fare. No Wilson counterexample is furnished by that abstract map.

## 3. Check on the scalar objection

The periodic sector has a real degeneracy. On constant links near the center the Wilson action begins at quartic order. A bound by a quadratic approximation uniform over all such links would fail. In [C21 §5](../C21/B5.md), $b$ includes **all** constant color directions, and $u$ contains only nonzero transverse momenta. The stated estimate is for the difference of two matched observables $R=P_s-V$ after summation and constant subtraction, not for $V$ minus its Gaussian approximation. In tree coordinates let $F$ be the six vector parts of the constant-link faces. The vector of local loops is $AF+O(|b||F|+|F|^2)$, with $A$ the signed areas. Conjugation removes the linear term. The quadratic form of the difference vanishes on $AF$ for arbitrary curvature data by matching. The remainder is bounded by $C(|b|+|F|)|F|^2$, and $|F|=O(|b|^2)$, $|F|^2\asymp V(b)/n$. This also covers commuting links. No division by the Gaussian quadratic form in the constant directions is justified. Nor does a two-sided comparison of partition functions justify termwise differentiation of asymptotics. The logarithmic average in C21 avoids that inference. The full scalar integration remains a proposed argument for review.

[Local algebraic checks](Transport.lean) · [Source identification](sources.md) · [Second objective](boundary.md)
