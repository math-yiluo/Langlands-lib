# Finite separation of geometric quasi-semisimple twisted classes

`TwistedOrbitSeparationStatement` fixes a quasi-split chart `L` over a
field `F` of characteristic zero, with `K` its algebraic closure and `B`
the base change of the group to `K`. It asserts the existence of a finite
set `S` in `Lie.coordinateAlgebra B` with two properties.

* For every commutative `K`-algebra `A`, every `g,p ∈ B(A)` and every
  `s ∈ S`, the values of `s` at `g⁻¹ p θ(g)` and `p` coincide. This
  includes nonreduced test algebras. Here `θ` is `L.twistClosure`.
* For `q,r` in `Geom L.group` each admitting a `PreservedPair` as in
  `Prenorm`, equality of the values of all `s ∈ S` implies that some
  geometric point conjugates `q` to `r` in `geomChart L.twist`. Values
  are taken after the inverse of `Lie.affineBaseChangeEquiv`, so both
  points are tested on the same geometric coordinate ring.

This derived statement combines the Borel-pair description of the
quasi-semisimple locus with closed twisted classes and geometric
reductivity. The closed class argument by Borel saturation allows
arbitrary outer order. The finite covariant families of
`GroupScheme.Reductive.StableCovariantFamily` and homogeneous invariant
lifting in `GroupScheme.Reductive.InvariantPowerLift` give a route to
separation for each pair by working on the product group with the graph
of the twist. Finite generation of the ideal of differences on the
product then gives one family for the whole locus. This property makes
no assertion about generation of the invariant ring or separation of
arbitrary points over test algebras.
