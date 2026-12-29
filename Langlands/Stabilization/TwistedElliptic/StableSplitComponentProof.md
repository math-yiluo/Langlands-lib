# Characters of a stable centralizer

`stableSplitComponent` proves `StableSplitComponentStatement` in `SplitMeasureInputs`.
Let \(I\) be the stable centralizer of a quasi-semisimple rational twisted point
over a number field \(F\), and put \(C=I^\circ\). We prove finite generation
of \(X^*(I)_F\) and show that restriction to any split component has torsion
kernel and finite-index image. This is the character input to the split
measure convention of Labesse (2004), §V.1.

## Characters trivial on the identity component

The first argument works for any smooth affine group \(I\) over a field.
By `IdentityComponent.exists_powerLift`, some positive power of the universal
point of \(I\) factors through \(C\). Write \(n\) for this exponent.
For every character trivial on \(C\), its value on the universal point
is therefore a unit \(u\) of \(R=\Gamma(I,\mathcal O_I)\) satisfying \(u^n=1\).
Evaluation there distinguishes characters by naturality on all test schemes.
The argument only uses the power map as a morphism of schemes.

Smoothness implies reducedness, and \(R\) is Noetherian since \(I\) is affine
of finite type over a field. The minimal primes of \(R\) are finite in number
and have zero intersection. Reducing the units modulo those primes embeds
the group of \(n\)-th roots of unity into a finite product of finite groups,
since each quotient is a domain. This proves `finite_ker_identityComponent`.

For the stable centralizer, `stableIdentityReductive` gives connected
reductivity of \(C\). By `rationalCharacterLattice`, \(X^*(C)_F\) is finitely
generated. The image of restriction to \(C\) is a submodule of this Noetherian
module. Finite generation of the image and finiteness of the kernel give
finite generation of \(X^*(I)_F\) in `finite_of_identityComponent`.

## Restriction to a split component

Let \(a:A\to I\) be a split component. The split torus factors through \(C\).
The resulting map \(b:A\to C\) is a closed central embedding. Every central
split torus in \(C\) stays central in \(I\) by
`Centralizer.isCentral_stable_of_identityComponent`, using the presentation
of the stable centralizer by multiplication of its central and neutral factors.
Any enlargement of \(b\) through a central split torus in \(C\) thus yields
one of \(a\) in \(I\). Maximality of \(a\) gives maximality of \(b\).

By `characterRestrict_injective_of_centralSplitTorusCharacter` applied to
\(C\) and \(b\), any character of \(I\) trivial on \(A\) is trivial on \(C\).
It belongs to the finite kernel above and hence is torsion. Finally
`CharacterRestrictionFiniteIndex.finiteIndex_range_characterRestrict`
applies directly to \(a\). Its hypotheses require an affine group of finite
type and a central split subtorus, so it also covers disconnected \(I\).
