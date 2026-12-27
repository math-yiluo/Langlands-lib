# Splitting adelic subgroups defined place by place

For an affine group \(H/F\), let \(S\) be a subgroup of \(H(\mathbb A_F)\)
and \(T_p\) a subgroup of \(H(F_p)\) for each place \(p\).
`TraceDensity.IsPlacewise S T` means that an **adelic** point belongs
to \(S\) exactly when its projection lies in \(T_p\) at every \(p\).
This definition imposes no assertion that an arbitrary family of points
of \(T_p\) is adelic.

The finite product decomposition below is a restriction of
`AdelicGroupPoints.finiteSetDecomposition` in `Global.AdelicFiniteSetSplit`.
It uses the subgroups `atOnly` and `outside` of `AdelicTransport` and
`SpecialTransport` so that the factors agree with the groups used for
local charts and comparison away from a finite set.

* `IsPlacewise.atOnlyEquiv` identifies \(T_p\) with `atOnly S p` by
  inserting a point at \(p\) and the identity everywhere else. Its inverse
  is projection at \(p\).
* For a finite set \(s\), `IsPlacewise.split` gives an isomorphism of
  topological groups
  \[
     \left(\prod_{p\in s} \mathrm{atOnly}(S,p)\right)
       \times \mathrm{outside}(S,s) \longrightarrow S.
  \]
  Project the one-place factors to their local groups and include the
  remaining factor in the ambient kernel. The ambient decomposition sends
  these data into \(S\) by the placewise test. In the inverse direction,
  the outside component belongs to \(S\) because its coordinates on \(s\)
  are the identity and its other coordinates are unchanged. One-place
  insertion recovers the other factors. These constructions are continuous
  in the subspace and product topologies.
* `IsPlacewise.split_eq_prod` realizes this map by multiplication with
  the outside factor first, followed by the ordered product over `s.toList`.
  At a place in \(s\), only its own factor contributes because this list
  has no repetitions. At the other places only the outside factor
  contributes. Equality follows from determination of adelic points by
  their projections.
* `IsPlacewise.preimage_box` therefore expresses the preimage in \(S\)
  of `box s (Subtype.val '' C) U r` as the image under `split` of the
  product of the one-place preimages of \(U_p(r)\) and \(C\). This holds
  for arbitrary \(C\) in the outside subgroup whenever \(U_p(r)\) is
  contained in `atOnly S p` for all \(p\in s\).

The box formula is an equality of sets, independent of any measure or
regularity hypotheses on the factors.
