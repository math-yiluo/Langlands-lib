# Unitary quotients of finite order

`Langlands.TraceFormula.Ordinary.OutsidePhase` derives a sufficient condition for the analytic and weighted integral estimates in the outside coefficient construction of James Arthur, *A stable trace formula I. General expansions*, §3, (3.7)–(3.8) and Lemma 3.2, pp. 42–45. The proof uses zero counts and the variation of a curve on the unit circle.

## Quotient on a dense set

`FiniteOrderOn D g` requires two entire functions $P,Q$ of finite order, with $Q$ nonzero somewhere, such that $P(x)=g(x)Q(x)$ for $x\in D$. This permits common zeros. Suppose $D$ is dense, $g$ is meromorphic on the real line, and at each point of $D$ it is continuous and has modulus one. The analytic representative $u=\operatorname{phase}(g)$ is then unitary and agrees with $g$ on $D$. Continuity extends $P(x)=u(x)Q(x)$ to every real $x$.

## A single zero count for both components

Differentiating $u\overline u=1$ shows that when a component of $u'$ vanishes, either $u'=0$ or $u^4=1$. The latter follows because a nonzero real or purely imaginary tangent forces the point of the circle to lie on a coordinate axis. Differentiating the product identity gives, on the real axis,

$$H=(P'Q-PQ')(P^4-Q^4)=u'(u^4-1)Q^6.$$

The left side is entire of finite order. For nonconstant $u$ choose $x$ with $u'(x)\ne 0$. The derivative remains nonzero nearby. Also $u^4-1$ is nonzero in a punctured neighborhood of $x$, since any zero there at $x$ has nonzero derivative. The isolated zeros of $Q$ therefore leave a point with $H\ne 0$. `FiniteOrderOn.critical` uses `EntireOfFiniteOrder.count_real` for $H$ to bound all the critical points needed in `CriticalBound`.

`weightedVariation_of_finiteOrder` applies the integral criterion, treating a constant representative separately. As $|u|=1$, the same weighted bound applies to $c u'/u$ for any constant $c$. For a regular pair of equal-modulus factors use their opposite-to-positive ratio and $c=1/2$. `localSlope_finiteOrder` identifies the resulting extension on the open regular domain. `extends_finiteOrder` then uses the polynomial formula in the root slopes for all Levi coefficients. This argument requires the finite-order representation of each such ratio and does not prove that condition for a specified automorphic family.
