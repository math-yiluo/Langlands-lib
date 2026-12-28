# Functoriality of idele values in the torus

This module proves that the adelic values of cocharacters defined in
`GeometricCharacter` are natural in the torus. Let \(f:U\to V\) be a
homomorphism of commutative group schemes over a number field \(F\), let
\(E\) be a number field over \(F\) embedded in \(\bar F\), and write
\(f_E:U_E\to V_E\) for the base change of \(f\) (`Adelic.baseMap`).

## Main results

- `Adelic.classMap_ideleValue`: for a cocharacter \(x\) of \(U_E\) and an
  idele \(b\) of \(E\),
  \(\mathrm{classMap}\,f\,(\mathrm{ideleValue}_U(x,b)) =
  \mathrm{ideleValue}_V(f_E\circ x,b)\).
- `Adelic.classMap_tateCochain`: the same identity for the cochains
  `tateCochain` built from a two-variable family of ideles,
  \(g\mapsto\prod_t \mathrm{ideleValue}(\sigma_{gt}x,b(g,t))\).

## Supporting lemmas

- `sum_galoisRepresentation_comp` commutes the norm \(\sum_g g\cdot\nu\)
  with postcomposition by \(f_K\). Apply
  `cocharacterLattice.galoisRepresentation_postcompose` to each summand.
  In particular a norm-zero cocharacter stays norm zero after pushforward.
- `affineBaseChangeEquiv_comp` uses `GroupScheme.baseChangePointsEquiv_comp`
  to identify points of a base change naturally in the group object.
  Consequently `cocharacterValue_comp` sends the value \(\nu(a)\in Z(A)\)
  on a unit \(a\) of a \(K\)-algebra \(A\) along \(g\) to the value of
  \(g_K\circ\nu\) on \(a\).
- `towerIsoOf_naturality` and `towerExtension_comp`: extension of
  cocharacters along a tower \(F\subset E\subset M\) commutes with
  postcomposition by the base change of a homomorphism; the tower
  isomorphism of base changes is natural in the group object.

## Proof

The evaluation and tower identities follow by unfolding the maps into
composites of morphisms of schemes and applying naturality.
The class statement then follows because
`classMap f` acts on the quotient of adelic points by composition with
\(f\) (`Adelic.classMap_proj`), and the cochain statement because
`classMap f` is a group homomorphism, so it commutes with the finite
product defining `tateCochain`.
