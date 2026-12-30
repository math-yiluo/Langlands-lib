# Uniform growth along the reverse ray

Fix a maximal face $S$ and a speed $b$. Write $H$ for the adelic height of a positive-size matrix realization, $z(t,y)$ for the boundary point, $\delta(t)$ for the modular density and $A(t)$ for the split point with coordinate $t$. For degree $r$, `maximalFaceGrowthFactor` is the real number

$$
B=\sqrt{\delta(-b)}\,H(A(-b))^r.
$$

`reverse_bound_maximalFaceProfile` assumes the constant term is bounded in norm by a constant times $H^r$. For each boundary point $y$ and intercept $a$ the normalized profile $u$ then satisfies

$$
|u(y,a-bt)|\le C e^{Bt}\quad(t\ge0).
$$

The leading constant may depend on the function, $y$ and $a$.

## Derivation

The proof extends the unit-step argument of `RankOneReverseGrowth`. Addition in the split coordinate becomes multiplication of split points by `relativeSplitAdelicPoint_add` in `GeometricKernel.FixedShift`. The exponential density formula gives $\delta(s+t)=\delta(s)\delta(t)$. Submultiplicativity of height therefore bounds the continuous majorant
$w(t)=\sqrt{\delta(a-bt)}\,H(z(a-bt,y))^r$ by $w(t+1)\le B w(t)$. Bounding $w$ on $[0,1]$ and iterating with $B\le e^B$ gives the result.

`HasHighMaximalIntegrals.radial_bounds` takes a family of represented eigenrows with one high integrability threshold. `EigenrowHeightGrowth` supplies a common polynomial degree, which is preserved by integration over the radical. For $b>0$, `MaximalFaceForward` applies at a single parameter above the threshold. Thus for each row and almost every $y$, all intercepts $a$ give square-integrable functions on the positive half-line both for $u(y,a+bt)$ and for $e^{-(B+1)t}u(y,a-bt)$. The exponent $B+1$ works for the whole family.
