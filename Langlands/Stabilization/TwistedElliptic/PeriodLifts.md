# Central lifts in the period space

Let \(T\) be the admissible maximal torus of an `EllipticEndoscopy`
over a number field. Fix its matrix pairing \(P\), a norm marking
`P.NormMark`, a reductive ambient matrix model and a diagonal Cartan
for the endoscopic dual. Write \(v:T\to V\) for the quotient map in
the resolution. In `T.Periods`, `fixedPeriods` consists of the
Galois-fixed classes and `movingPeriods` is the image of `move` along
\(v_*\).

`MatrixPairing.NormMark.periodLifts` sends a central lift \(z\) to
the class obtained by applying `onLifts`, pulling the resulting
character back through `relativePresentation.proj`, and using
`fromFixed`. Three properties give the central lift part of
`TorusPeriods`.

* Its kernel consists of the lifts in the endoscopic dual. Indeed,
  `log_pull_injective` and surjectivity of the relative projection
  make `fromFixed` injective, so `onLifts_ker` applies.
* Its matrix exponential is \(szs^{-1}z^{-1}\). The identity
  `relativePresentation_v` turns evaluation on \(v_*\) into a
  difference of characters. The twist evaluation formula and
  `matrixExp_eq_of_eval` then identify the matrix.
* Its image consists of the classes in both subgroups whose matrix
  exponential is central in the ambient dual. Exactness of the
  relative presentation identifies the lattice on which the
  character must vanish with the image of \(v_*r_*\), where \(r\)
  comes from the simply connected cover. Thus `matrixExp_central`
  gives the condition in `mem_fromFixed_range`. Surjectivity of
  `onLifts` supplies the lift in the reverse direction.
