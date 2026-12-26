# Reduction of the comparison of equivalent elliptic endoscopic pairs

The module `Langlands.Stabilization.TwistedElliptic.EndoscopicEquivalenceReduction` proves
`EndoscopicEquivalenceReductionStatement` (module `EndoscopicEquivalenceSteps`):
`WeylComparisonStatement` and `MarkedTorusStatement` together imply
`EndoscopicEquivalenceStatement` (Labesse, *Stable twisted trace formula: elliptic terms*
(2004), Lemma IV.3.2).

## Results

- `EllipticEndoscopy.Carries.compatible`: assume `WeylComparisonStatement`. If `A.Carries B w`,
  then `A.Compatible B w e` for some isomorphism `e : A.M.group ≅ B.M.group`.

  The equivalence contains `A.I.Related B.I w`. Its second part, `MatchesRoots`, gives an
  isomorphism `e` of the geometric quotient tori that induces `w` on geometric points and
  carries the endoscopic pairs `A.E.torus.endoPairs A.D.κ` exactly onto
  `B.E.torus.endoPairs B.D.κ`. Its third part puts every discrepancy of `w` in `B.I.Weyl`. The
  `roots` fields of the realizations `A.H` and `B.H` rewrite the endoscopic pairs as the
  root–coroot pairs `GeometricRoot.pairs` of the endoscopic groups at `A.H.i` and `B.H.i`.
  `B.I.Weyl` is `B.E.torus.endoWeyl B.D.κ`, which is by definition
  `GeometricRoot.weyl (B.E.torus.endoPairs B.D.κ)`, and `PreIndex.discrepancy` is by definition
  `GeometricRoot.discrepancy`. So `WeylComparisonStatement` applies to the quasi-split groups
  `A.H.group` and `B.H.group` with their maximal tori `A.H.i` and `B.H.i`. It gives an
  isomorphism `f` and a geometric point `y` with
  $f(i_A(a)) = y\,i_B(w(a))\,y^{-1}$. Since `A.M.incl` is evaluation of `A.H.i` on geometric
  points, this is `A.Compatible B w f`.
- `endoscopicEquivalenceReduction`: the first conjunct of `EndoscopicEquivalenceStatement` is
  `Carries.compatible`, and the second conjunct is `MarkedTorusStatement`.
