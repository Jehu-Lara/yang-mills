# Boundary reach, nearby tests and the limits of predictor contraction

**D21 · Working arguments for review.** All claims concerning a Laplace transform apply after the ordered fixed-list limits in [A21](../history/FASES_A21.md). A finite-temperature periodic correlator need not be a vacuum Laplace transform.

## 1. A sharper necessary bound for a strip

Use the notation of [C21](../C21/B7.md). Set $A=Q(S), C=Q(S+t), B=Q(S+2t)$ and $\alpha^2=C^2/(AB)$. Require the source and both reflected supports to fit with the shifted cuts. A control may depend on the omitted strip, but may differentiate only links interior to both positive halves. At finite regulator integrate by parts conditional on the complement of the shifted interior. For every such control and real $\lambda$, the conditional square is bounded below by the squared norm of the conditional mean. Its Gram entries are $A',C',B'$ at shifts shortened by $2h$, since the two spatial cuts separate the action. The dual term uses the original boundary and is at most $B$. Minimization gives the necessary strict inequality $B'-C'^2/A'<(1-\eta)B$. The limiting inequality is weak. This step does not take limits of fields or of optimizing coefficients.

Let $Q(s)=\int e^{-sE}\,d\nu(E)$ have lower edge $M\ge0$. At fixed $h$ with $Q(S-2h)<\infty$, the entire shifted residual at each $\lambda$ is
$$
 \int e^{-SE} e^{2hE}(e^{-tE}-\lambda)^2\,d\nu
 \ \ge\ e^{2hM}\int e^{-SE}(e^{-tE}-\lambda)^2\,d\nu.
$$
Take the infimum on both sides. This gives the nonasymptotic bounds
$$
 e^{2hM}(1-\alpha^2)\le1-\eta,\qquad
 2Mh(1-\alpha^2)\le\alpha^2-\eta. \tag{D3}
$$
If $M>0$ and $\alpha^2<1$, then $h\le\log((1-\eta)/(1-\alpha^2))/(2M)$. No regularity or density at the edge is used. Without an atom at the energy edge, the normalized exponential concentrates on sets of vanishing probability, hence $\alpha^2\to0$. The bound then gives C21 (11). At $M=0$ it supplies no positive width restriction. At a single energy $\alpha^2=1$, division by its complement is invalid. An upper bound on admissible width is not a construction of a field of that width.

## 2. A local test for both neighboring certificates

On a grid of fixed physical step $T>0$, put $P_k=Q(S+kT)$, $L_k=\log P_k$, $d_k=L_{k-1}-2L_k+L_{k+1}$. Reflection positivity gives $d_k\ge0$ on the limiting sequence. For $m=2^j$, define
$$
 D_m=2L_m-3L_{2m}+L_{4m}
     =\sum_{k=m+1}^{4m-1} w_{m,k}d_k,\qquad
 w_{m,k}=\min\{2(k-m),4m-k\}. \tag{D4}
$$
To check the sum, extend weights by zero. Their second differences vanish except at $m,2m,4m$ where they are $2,-3,1$. This is exactly $r_{j+1}-r_j$ and equals $-2\log a_j-\log c_j$ in C21. It separates the affine exponential decay from the remaining cost. In particular, a sufficient scalar test for every sufficiently large $k$ is
$$
 P_{k-1}P_{k+1}
 \le P_k^2
 \left(\frac{k^2}{k^2-1}\right)^q
 \frac{\log^2 k}{\log(k-1)\log(k+1)} . \tag{D5}
$$
Indeed $d_k$ is then bounded by the second difference of $b(k)=-q\log k-\log\log k$. Thus
$$
 D_{2^j}\le q\log2 -2\log j+3\log(j+1)-\log(j+2).
$$
From $j_0$ through $n-1$ the log terms sum to $2\log n-\log(n+1)+O_{j_0}(1)$, at most $\log(n+1)+O_{j_0}(1)$. This proves the stronger bounded-excess form of (15) if D5 holds. Even multiplying the right hand side of D5 by $\exp(e_k)$ is allowed when $e_k\ge0$ and $\sum k e_k<\infty$. Indeed each $k$ enters at most two open intervals $(2^j,4\cdot 2^j)$ and each weight is at most $k$. The accumulated error is at most $2\sum k e_k$.

In a lattice calculation each test uses three times and a common rounding convention. One may certify strict versions by B7 at those three times. Slack tending to zero for each fixed list suffices. Taking $n$ to infinity at a fixed regulator is not justified.

The continuous sufficient counterpart is
$$
 \mathrm{Var}_{s}(E)\le s^{-2}(q+1/\log(s/T)+1/\log^2(s/T))
$$
for large $s$, where the law is tilted by $e^{-(S+s)E}$. Twice differentiating $\log Q(S+s)$ gives that variance, while the comparison function is $-q\log(s/T)-\log\log(s/T)$. Integrating against the nonnegative triangular kernel for unit second differences on the $s/T$ grid gives D5. This is an **unproven target** for the Wilson measure. The next example tests how far predictor contraction can go toward it.

## 3. What Alexander proves and what remains open

We inspected [Stephanie Alexander's fixed revision](https://github.com/stalex444/yang-mills-collar-reduction/tree/b50085b61faefc67027e1104f748faefdfd4070d) and its [Palomar record](https://delphi.science/r/palomar/PALOMAR-2026-12-12-000048). The GitHub head matched that revision at inspection. In [§§3–5](https://github.com/stalex444/yang-mills-collar-reduction/blob/b50085b61faefc67027e1104f748faefdfd4070d/README.md) Estimate E asks for a common fractional drop in squared future-only predictor norms for a spanning family of centered trials, subject to margins and cutoff quantifiers. The transfer theorem and the assertion that the blocked law meets its hypotheses are separate. In [Solution](https://github.com/stalex444/yang-mills-collar-reduction/blob/b50085b61faefc67027e1104f748faefdfd4070d/Solution.lean) the first eight statements concern reductions and the next five concern a counterexample. [CollarReduction](https://github.com/stalex444/yang-mills-collar-reduction/blob/b50085b61faefc67027e1104f748faefdfd4070d/CollarReduction.lean) also treats restarted and finite budgets. The finite-space variants in [FiniteThreshold](https://github.com/stalex444/yang-mills-collar-reduction/blob/b50085b61faefc67027e1104f748faefdfd4070d/FiniteThreshold.lean) do not supply a uniform continuum estimate.

For nonnegative log-convex moments $b_n$ the ratios $b_{n+1}/b_n$ are nondecreasing when positive. A bound $b_n\le C q^{2n}$ on the entire tail forces every ratio to be at most $q^2$, since a larger one propagates forever. This explains why a trial-dependent prefactor can be harmless and why a finite list alone does not have the same force. In Alexander's [three-mode example](https://github.com/stalex444/yang-mills-collar-reduction/blob/b50085b61faefc67027e1104f748faefdfd4070d/TwoCollarCounterexample.lean), set $\lambda=(1/6,1/3,1/2)$ and $w=(3,-3,1)$. Direct summation of squared tail coefficients gives
$$
 v_j=\sum_{a,b}\frac{w_aw_b(\lambda_a\lambda_b)^j}{1-\lambda_a\lambda_b},\qquad
 v_1=v_2=v_3=331/157080>v_4 .
$$
Therefore $v_2+v_3\le(t+t^2)v_1$ fails for every $0<t<1$. This checks the plateau arithmetic. It does not identify this predictor sequence with the even transfer moments of a self-adjoint operator. Indeed such a plateau followed by a drop violates log-convexity. The independent check uses rationals in [boundary.py](boundary.py). Alexander's repository pins Lean 4.35.0-rc2 with Mathlib. We inspected its text and did not rebuild its dependency tree. Our own Lean file uses 4.27.0 with Init only.

## 4. A converse test with the same gap, matching finite sign correlations and opposite budgets

Here is a counterexample to inferring (15) from **even a strong analogue of E** in general reversible chains. It is not a counterexample to Alexander's theorems or a Wilson theory.

Fix $0<\rho<1$. On $x=(z,\sigma)$, $0<z<1,\ \sigma=\pm1$, take stationary measure $\pi=\mu\otimes\mathrm{fair}$ and $r(x)=\rho z$. With probability $r(x)$ retain the state; otherwise refresh from $(1-r)\pi/\pi(1-r)$. The Markov operator is
$$
 Kf=rf+(1-r)\pi((1-r)f)/\pi(1-r).
$$
This is positive self-adjoint by the multiplication plus rank-one formula. For centered $f$,
$$
 \langle f,(I-K)f\rangle=\inf_c\pi((1-r)|f-c|^2)\ge(1-\rho)\|f\|^2.
$$
Thus $\|K\|_{\rm centered}\le\rho$, with equality if the support of $z$ reaches 1, by odd functions localized near 1. For any centered past reading ending at time zero, condition first on the present to get $g$. In the stationary chain its predictor on the full future from $j$ onwards is $(K^jg)(X_j)$ by the Markov property and reversibility. Its squared norm contracts each step by at most $\rho^2$. This holds for every such reading with the same constant. For the bounded sign observable the odd sector gives the exact correlation
$$
 Q_n=\rho^n\int z^n\,\mu(dz).
$$

Use the probability laws $\mu_d(dz)=d(1-z)^{d-1}dz$ with integer $d>0$, moments $m_d(n)=1/\binom{n+d}{d}$. At $S$ fixed and unit steps, $r_j=d j\log 2+O(1)$ by the finite product for the binomial coefficient. The Laplace interpolation has positive energy edge $-\log\rho$, no atom there and all polynomially weighted integrals finite. For $q=10$ the case $d=3$ passes and $d=11$ fails linearly in the number of scales. For $q=14$ use $d=15$ as the failing case.

**Exact indistinguishability for any prescribed finite horizon.** Choose distinct $z_i\in(0,1/2)$ for $i=0,\ldots,N$ and solve the Vandermonde system
$$
 \sum_i u_i z_i^n=(m_3(n)-m_{11}(n))/2,\quad 0\le n\le N.
$$
Since $\sum_i u_i=0$, augment $\mu_3$ by atoms of weights $|u_i|-u_i$ and $\mu_{11}$ by $|u_i|+u_i$, then divide both by $1+\sum_i|u_i|$. The resulting laws are probabilities with identical first $N$ moments including zero. Their added contributions decay exponentially and leave the power exponents unchanged. Both chains have the same centered norm $\rho$ and the same contraction guarantee. Their measured overlaps agree throughout any prescribed finite prefix if $N$ includes all its required times. Their infinite budgets differ. This construction is existential for each $N$ separately. It does not claim a single pair agrees at every finite horizon.

The rational tests cover $N=2,4,8,16,32$ and verify D3 on the resulting finite lists. The earlier trial of the moment matcher missed the factor $1/2$; the equality check detected it and the corrected system above passes. The obstruction explains why measuring predictor contraction alone cannot close the Wilson problem through (15). One must control the distribution of energy above the edge or an equivalent family of correlation ratios.

[Transport and coefficient estimate](renormalization.md) · [Local Lean statements](Transport.lean)
