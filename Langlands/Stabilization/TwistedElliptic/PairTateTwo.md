# The degree-two cocharacter map

`AtLevel.twoClass` sends an invariant cocharacter \(s\) at a finite
splitting level to the adelic class represented by the inflated
evaluation of \(a\otimes s\), where \(a\) is an idèle-class
two-cocycle. This is the degree-two end of the shifted pair sequence
in `TorusClassSequence`. The map agrees with projection of the total
Tate cocycle (`project_total`) and with postcomposition of
cocharacters (`singleMap_twoClass`). Norms go to the identity by the
explicit differential of the Tate one-cochain. For arithmetic classes,
`twoClass_inflate` gives the change of splitting field with the relative
degree on the source as in `PairTateInflate`.

## Finite-level comparison

The calculation is derived from degree zero of `Tate.freeTensorCup`
and the comparison of ordinary and Tate cohomology. In
`TorusClass.tensor_surj` let \(D\) be a free integral module with an
action of a finite group and let \(a\) represent a Tate class for
\(A\). Take the preimage of a degree-two class for \(A\otimes D\)
under the cup product isomorphism, then choose an invariant \(m\)
representing that degree-zero Tate class. `Tate.tensorCup_invariantRight`
identifies the cup product with the map induced by \(v\mapsto v\otimes m\).
Naturality of `Tate.ordinaryToTate` and the cochain criterion for equality
of ordinary classes give a cochain relating the input to \(a\otimes m\).

For the idèle-class representation and the cocharacter lattice,
`twoClass_of_tensor` evaluates this cochain to give the adelic
boundary witness. Conversely, `norm_of_tensorBoundary` assumes a
boundary witness represented by a tensor cochain at the same level.
Surjectivity of restriction and injectivity of evaluation recover the
boundary equation in the finite tensor representation. The theorem
`Endoscopy.Rigid.KottwitzFinite.norm_of_boundary` then gives a
cocharacter whose norm is \(s\). These two arguments concern finite-level
representatives. They do not require any assertion about factoring
arbitrary locally constant cochains at a prescribed level.
