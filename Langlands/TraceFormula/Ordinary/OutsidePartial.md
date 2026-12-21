# Partial L-ratios on the imaginary axis

`Langlands.TraceFormula.Ordinary.OutsidePartial` treats the ratio preceding (3.7) in James Arthur, *A stable trace formula I. General expansions*, §3, pp. 42–44. It works one root at a time and uses complex conjugation for the opposite factor on the axis. The input `PartialL` consists of a nonzero real scale $k$, a meromorphic function $F$ on $\mathbb C$ and a point with a punctured neighborhood on which $F$ does not vanish. The scale accounts for the conversion from the real root coordinate to the imaginary part of the argument.

## Regular parameters

For $s=0,1$ let $z_s(t)=s+ikt$. The set `PartialL.domain` consists of the real parameters where $F$ is analytic and nonzero at both $z_s(t)$. This set is open by continuity. The finite meromorphic order of $F$ at one point implies finite order everywhere by connectedness. Thus near any point, on a punctured neighborhood, $F$ is analytic and nonzero. The derivative of $z_s$ is nonzero, so the same punctured-neighborhood assertion holds on each line. Intersecting the two conditions proves density.

`partialRatios` pairs $F(z_0(t))/F(z_1(t))$ with its complex conjugate. Analyticity under composition, restriction of scalars and division gives `regular_partial` on the domains above.

## Omitting finitely many places

Write $D_v(z)=P_v(\exp(-z\log q_v))$ for the denominator of a local block. `PartialL.deplete` replaces $F$ by

$$F_T(z)=F(z)\prod_{v\in T}D_v(z).$$

Each denominator is entire. If it vanished on a neighborhood of zero, it would vanish along the imaginary twist near zero, contrary to the isolated-zero result for the local block. This proves that the depleted function again meets the nonvanishing condition.

For scales matching $k$, `PartialL.ratio_deplete` identifies the new ratio with the old ratio divided by the product of $D_v(z_1(t))/D_v(z_0(t))$. This algebraic identity uses Lean's total division. Derivatives for the comparison are taken on open regular sets. `change_partial` applies `raw_congr` and `change_unramified` to give the splitting sum of the depleted coefficient and `finiteCoefficient` at each Levi. It allows the original and depleted domains to differ.

The result assumes the two outside coefficients have analytic extensions with the weighted integral estimates. It does not assert the existence of meromorphic continuation for a given automorphic Euler product or identify its opposite root with the chosen conjugate.
