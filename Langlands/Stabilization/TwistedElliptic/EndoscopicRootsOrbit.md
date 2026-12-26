# The orbit properties of an admissible torus

`Geom.orbitProperties` proves `EndoscopicTorus.OrbitProperties` in characteristic
zero, which is Labesse II.4.1.

* Every pair in `GeometricRoot.pairs` comes from exactly one `T.Root`. By
  `Geom.pairs_eq` the pair is `(root j, coroot j)`; `exists_root` gives the root and
  `root_eq_of_idx` its uniqueness.
* The period is positive (`period_eq`, `RootOrbit.Twist.per_pos`). No root is both of
  type 2 and of type 3 (`short_iff`, `long_iff`, `not_long_of_S`). The descended orbit
  sums exist and are unique (`exists_norms`, `Root.norms_unique`).
* Both normalized pairs pair to `2` (`prePair_pairing`, `endoPair_pairing`). With
  `scale_eq` (the factor `d` of the statement is `RootOrbit.Twist.scale`), the
  pairings become `scale * S = 2` (`scale_mul_S`). For the endoscopic pair this uses
  `pairing_norm` and `pairing_N_self`. For the pre-endoscopic pair it uses
  `pairing_resCh` and `Nc_eq`.
