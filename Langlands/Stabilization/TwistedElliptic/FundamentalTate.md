# Tate conditions for the normalized global fundamental classes

Let $E/F$ be a finite Galois extension of number fields with group
$G=\operatorname{Gal}(E/F)$, and let $C_E$ be the idele class group of $E$ with
its $G$-action, as the representation `relativeIdeleClassRepresentation F E`
over the lifted integers. The family `fundamentalClasses` of
`Langlands.Stabilization.TwistedElliptic.GeometricCharacter` chooses, for every
such extension, a class $u_{E/F}\in H^2(G,C_E)$. It is normalized by the local
invariants, and its defining property includes the axioms `Generates` and
`Restriction` of `Langlands.ClassFieldTheory.Global.FundamentalClassStatement`.

`FundamentalTateStatement` asserts that $u_{E/F}$ is a Tate class in the sense
of `Langlands.Tate.IsTateClass` (`Langlands.Cohomology.Tate.FreeTensorCupStatement`).
For every subgroup $S\le G$:

- $H^1(S,C_E)=0$;
- the restriction $\operatorname{res}_S u_{E/F}\in H^2(S,C_E)$ has additive order $|S|$;
- every element of $H^2(S,C_E)$ is an integer multiple of $\operatorname{res}_S u_{E/F}$.

These are the hypotheses of Tate's theorem on cup product with a fundamental
class, the cohomological form of the axioms of a class formation for the
idele classes. The statement quantifies over all finite Galois extensions
$E/F$ in one universe, with a chosen `Fintype` structure on the Galois group
as `IsTateClass` requires.
