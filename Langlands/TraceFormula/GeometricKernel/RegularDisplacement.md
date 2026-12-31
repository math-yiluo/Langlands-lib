# Change of a regular orbital term under a shift of truncation

Fix a regular twisted rational point $s$, orbital measures $M$ and centre
measures $T$. Write $d$ for its adelic image, $A$ for the adelic group,
$B$ for its full twisted centralizer and $\phi$ for `regularOrbitFunction`.
The quotient measure is `T.fullOrbitMeasure M`. This calculation uses
the rational centralizer integral and the two formulas for regular
elliptic classes and classes with opposite minimal walls.

## Normalization

For a representative $zx$ with $z$ in the canonical positive centre and
$x$ in the norm-one group, `regularWeightedFunction` has value
$$
 \Phi_p(Bzx)=W(p,x)\,\phi(Bzx).
$$
Here $W$ is `centralizerFlagWeight` at the trivial character, in the
original rational quotient measure. The definition uses the norm-one
coordinate of `fullOrbitProduct` and a quotient representative.
`FlagMeasures.regularWeightedFunction_eq` identifies the product with the
kernel covolume times `fullOrbitalFunction`, and the formula for every
representative follows from `fullHeightWeight_mk`.

## Twisted rank one

Suppose the action on simple relative roots has one orbit. Denote the
orbit weight by $w$ and `regularSlope` by $c$. For every $p,u$ the
centralizer weight displacement gives the pointwise difference
$$
 \Phi_{p+u}-\Phi_p=c\,w(u)\,\phi.
$$
Assume also that the based action transports the root data and the twist
fixes the pair, that `SplitRegular` holds and that the continuous circle
character is trivial on the rational group and the canonical positive
centre. For every $f$ in `tests F G`, `integrated_regularWeighted` proves
absolute convergence of the integral of $\Phi_p$ and identifies it, after
multiplication by `jacobian θ`, with the integrated class $J(p)$ for every
$p$. In the elliptic case the result follows by inserting the rational
covolume in `integrated_regularElliptic`. Otherwise the parameter space
is nontrivial and the signed length formula is valid at every parameter,
so `integrated_regularRankOneOrbital` applies.

`integrable_regularOrbitFunction` proves absolute convergence for $\phi$
as well. The elliptic case follows from the elliptic formula. In the other
case take $p=0$ and $u$ equal to `rankOneUnit` in the difference identity.
The difference is integrable and $w(u)=1$, so one can divide by $c>0$.
Finally, integration of the difference for arbitrary $p,u$ gives
`integrated_regular_add`,
$$
 J(p+u)=J(p)+c\,w(u)\,\text{regularOrbitIntegral}(s,T,M,\omega,f).
$$
The unweighted orbital integral here already contains the moving centre
Jacobian.
