# Characters and points of a central extension

These internal lemmas extract consequences of `CentralSequence k π` for
integration. The fppf quotient identifies the full kernel with the range
of $k$ on every test scheme. This gives exactness on adelic points,
and the closed immersion $k$ is injective there. Naturality of the
diagonal map and its injectivity for an affine target give exactness on
the embedded rational subgroups. Centrality holds on adelic points by
evaluation of the centre condition.

For a quasi-compact quotient morphism the adelic image is normal.
`CommutatorDescent.hom_comp` lifts the commutator of two target points
because the kernel is central. Multiplying this lift by a lift of the
second point gives a lift of its conjugate by the first point.

On rational characters, pullback by $\pi$ is injective by cancellation of
the quotient map. Its image lies in the kernel of restriction along $k$.
Conversely a character trivial on $k$ kills the full kernel, so for the
quasi-compact quotient it factors by `FpqcHomDescent.hom`. This proves
exactness at the middle character group.
