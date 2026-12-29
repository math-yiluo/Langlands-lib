# Building the regular class from Weyl lifts

`regularWeylOfLift` proves `RegularWeylOfLiftStatement`. Take the group,
point homomorphism and maximal torus supplied by `WeylLiftStatement`. For
each Galois element choose the prescribed Weyl action and a lift of it.
`WeylLift.twist_of_lifts` gives a torus whose geometric embedding into the
group is Galois equivariant up to conjugation by these lifts.

Choose a fixed point of this torus by `WeylLift.regular_point` and call
its image $z$. The conjugation law now carries $\sigma z$ to $z$ by the
chosen lift. The centralizer condition holds on all geometric test schemes,
and the inverse image description of the maximal torus ensures that each
geometric point commuting with $z$ maps into the full torus of $S$.
