# Specifying a stable coroot and its reflection

`StableCoroot.lift_coroot` lifts every coroot of a realized reduced datum at a split maximal torus through a compatible maximal torus of the simply connected derived cover. Choose a base and simple root vectors to form a pinning. In `lift_pinned`, maximality identifies the prescribed torus upstairs with the pullback torus of the derived cover pinning. Transport the coroot indexed by the inverse image of the given index.

For the geometric comparison, suppose a stable root is the restriction of the root of `a`, and its coroot comes from a cocharacter `v` of the fixed cover torus. `prescribed_coroot` applies the stable normalizing reflection to the norm coroot. The resulting cocharacter in the ambient group is conjugate to the original one, so their lengths agree. In `Geom.exact_coroot`, `coroot_of_length` gives the norm coroot or its double. The pairing of the specified root with `v` is two and determines the scale, giving exactly `a.prePair.2`.

`carries_of_stable_reflection` compares conjugation on the fixed cover with the formula in `folded_representative`. The two normalizers agree there, so `carries_of_agreement` gives the desired action on the quotient.
