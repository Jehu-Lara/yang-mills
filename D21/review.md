# Independent adversarial checks of the C21 arguments

Two isolated AI reviews (Opus and Neon) examined a mathematical synopsis without seeing each other's answers. Their suggestions were checked against the manuscripts. They did not review the whole source tree and do not constitute independent human peer review. The following are our assessments of the mathematical issues raised.

## What survives the objections

* Both reviews recovered the sign and factor $\pi^2/6$ for the traceless free symbol. The coefficient follows also by summing the odd axial Fourier coefficients $-2/(\pi^2 m^4)$ with the signed multiplier $-4$ over nonzero odd integers. This checks the leading constant, not the general interacting estimate.
* A uniform Gaussian approximation in **all** directions at a central periodic minimum fails. The constant modes have quartic action. In [C21 §5](../C21/B5.md) the Gaussian step is confined to nonzero transverse modes. The relative estimate concerns the **matched difference**. See [the detailed reply](renormalization.md). An anisotropic limit of the total scalar remainder would also be unsafe. C21 uses cubic tori for the scalar calculation, a rectangle only for the traceless contrast, and derivative bounds on the symbol. No bound uniform in support or degree is asserted.
* In a temporal period $2L$, replacing only the cut at zero by $h$ gives unequal slabs and breaks the reflection argument. The two cuts must be moved from $(0,L)$ to $(h,L+h)$. Inserting a factor $e^{2hM}$ into a finite periodic correlation would separately assume a positive-energy Laplace representation which need not hold. [D3](boundary.md) uses that factor **only after the ordered limits**. The two-cut calculation is a necessary condition for controls whose differentiated links lie inside both halves.

## An actual blind direction of the Gaussian trace

In the six-plane space take the linear combination of $1-x_{ij}$ with coefficients $+1$ on 01 and 23, $-1$ on 02 and 13, zero elsewhere. Its Gaussian numerator is
$$
 (d_0+d_1)+(d_2+d_3)-(d_0+d_2)-(d_1+d_3)=0.
$$
Every color and every nonzero momentum gives zero. More generally the incidence map from plane weights to their four axis sums has rank four: a linear relation would give $u_i+u_j=0$ for every pair, forcing every $u_i=0$. Its two-dimensional kernel is invisible to the leading symbol. On the other hand an axis-1 diagonal lift has weight $a$ on its three incident planes and $b$ on the others. Its axis sums are $3a$ and $a+2b$ (three times). Their simultaneous vanishing implies $a=b=0$. This is exactly where signed-permutation covariance enters. Extending the traceless test to all independent plane weights is unjustified. Vanishing of a leading Gaussian contrast does not imply zero distance.

## A sharp logarithmic failure at the edge

Take $M>0$, $\gamma>0$ and $q=10$ or $14$. Up to normalization use the positive energy density, $u=E-M$,
$$
 \mathbf1_{0<u<e^{-e}}\frac{u^{q-1}}{\log(1/u)\,[\log\log(1/u)]^\gamma}.
$$
Writing $x=tu$ in the Laplace integral shows
$$
 Q(t)\sim e^{-Mt}\Gamma(q)t^{-q}/(\log t\,(\log\log t)^\gamma).
$$
Indeed for $x\le\sqrt t$ the ratio of the slowly varying factors to the value at $1/t$ is bounded uniformly for large $t$ and tends to one for each fixed positive $x$. Beyond $\sqrt t$ the polynomial and logarithmic losses are absorbed by the exponential. Thus
$$
 r_j=qj\log2+\log(j+1)+\gamma\log\log(j+2)+O(1).
$$
The budget grows as $\gamma\log n\log\log n+O(\log n)$. Yet the adjacent cost tends to $q\log2$. Convergence of the step costs to the nominal constant is insufficient. No differentiation of an unspecified asymptotic remainder is needed. This example is a Laplace measure, without a Wilson identification.

## Review priorities

The two useful targets for outside review are the application of the transport estimate at the bare endpoint and the passage from the matched jet to the Fourier symbol on arbitrary fixed stencils. For the infrared question the main missing input is a bound on the three-time curvature, or a sufficiently small cumulative excess. No reviewer supplied that input.
