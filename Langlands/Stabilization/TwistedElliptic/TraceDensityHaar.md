# Haar measure of an adelic box

Let \(S\) be a closed subgroup of the adelic points of a finite type affine
group over a number field. Assume membership in \(S\) is tested place by
place as in `TraceDensity.IsPlacewise`. For a left Haar measure \(m\) on
\(S\) and arbitrary left Haar measures \(m_p\) on its one-place subgroups,
`IsPlacewise.exists_box_measure` gives a left Haar measure \(\nu\) on the
subgroup trivial at a given finite set \(s\). It satisfies

\[
  m\left(C\prod_{p\in s} U_p(r)\right)
  = \nu(C)\prod_{p\in s} m_p(U_p(r))
\]

in real masses. Here \(C\) belongs to the outside factor and each \(U_p(r)\)
lies in the one-place subgroup at \(p\). The left side uses the pushforward
of \(m\) along the inclusion. `sliceMass` evaluates the local factor by
pulling back the ambient set along the one-place inclusion and converting
its measure to a real number. The convention sends infinite mass to zero.

The formula follows from `TraceDensityPlacewise` and Haar uniqueness.
First, one-place subgroups are closed by intersecting the kernels of the
other projections with \(S\), so they admit Haar measures. The factors are
locally compact and second countable. Pull \(m\) back by the product
isomorphism `IsPlacewise.split`. It is a positive scalar multiple of the
product of the chosen local measures and an auxiliary outside Haar measure.
Absorb this scalar into the latter. `IsPlacewise.preimage_box` identifies
the box with a rectangle. Measurable embeddings give the pushforward
identities for arbitrary sets, and the product and finite product rectangle
formulas yield the equality after conversion to real masses.
