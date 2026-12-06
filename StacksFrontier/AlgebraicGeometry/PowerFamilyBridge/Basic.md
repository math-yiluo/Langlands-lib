# Comparison of integer tensor powers of invertible sheaves

Module `StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file constructs an isomorphism between two tensor powers of an
invertible module sheaf in every integer degree, on a site with a
commutative structure sheaf and weak sheafification for abelian groups
satisfying `WEqualsLocallyBijective`.

`Stacks.PowerFamilyBridge.tensorPowerIsoTensorPow` compares
`Stacks.SheafOfModules.TensorPower.tensorPower`, obtained by iterating
the autoequivalence of right tensoring on the unit sheaf, with
`AlgebraicGeometry.SheafOfModules.tensorPow`, which uses a chosen tensor
inverse in negative degrees.

Both powers start at the unit in degree zero. `natIso` builds the
comparison upward using the two successor isomorphisms. `negIso` builds
it downward using full faithfulness of tensoring by the invertible module
to recover the isomorphism before tensoring.

The two families use distinct library invertibility classes.
`instIsInvertible` infers `Stacks.SheafOfModules.IsInvertible` from
`AlgebraicGeometry.SheafOfModules.IsInvertible`, the hypothesis of the
comparison.

References include Tag 01CS for invertibility and Tag 01CU for the
integer tensor powers. The second family is used in the ampleness theory
cited as Tag 01PS, Tag 01VH, Tag 01VN, and Tag 0891.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PowerFamilyBridge/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.PowerFamilyBridge.algebraicGeometryIsInvertible`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
