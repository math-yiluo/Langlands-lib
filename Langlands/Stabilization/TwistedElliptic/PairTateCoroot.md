# Integral differences in the coroot lattice

For a reduced root datum with a `RootOrbit.Twist`, let \(C\) be the
integral coroot lattice and let \(t\) act on cocharacters.
`Twist.coroot_difference` proves that for \(x\in C\) and \(n>0\),
\[
  \sum_{k=0}^{n-1}t^k x=0 \quad\Longrightarrow\quad
  x=y-ty\quad\text{for some }y\in C.
\]
This is the integral step needed when the image of a cocharacter of the
quotient torus lies in the coroot lattice. The implication does not
require the power \(t^n\) to be the identity.

## Proof

`Twist.signBase` is the base associated to the regular cocharacter in
the twist. `Twist.signBase_stable` uses preservation of positivity. A decomposition
of a transformed simple root as a sum of positive roots would pull back
to such a decomposition of the original root. Thus the simple coroots
are permuted. They are independent and span \(C\) over the integers.

`span_difference` restricts to the span and applies `basis_difference`.
The latter adapts the argument of `IsPermutationSummand.torsionFree`
in `Langlands.Endoscopy.SimultaneousTransfer.PermutationTorus`. Put
\(Q=C/(1-t)C\), with quotient map \(q\). Map each basis element \(b\)
to the generator indexed by \(q(b)\) in the free abelian group on the
set \(Q\). The resulting linear map \(f\) satisfies \(ft=f\), so the
orbit sum gives \(nf(x)=0\), hence \(f(x)=0\). Evaluation of the
formal generators at their indices recovers \(q\) from \(f\).
Consequently \(q(x)=0\), which supplies the desired integral difference.
