# The minimum size of an affine open cover

Module `StacksFrontier.AlgebraicGeometry.Cohomology.UniformVanishing.CoverNumber`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_finite_affineOpen_cover` gives, for every quasi-compact open `U` of a scheme `X`, a family of affine opens indexed by `Fin n` with union `U`: choose affine neighbourhoods inside `U` using the affine basis and take a finite subcover.

`Scheme.affineCoverNum` is the infimum in `ℕ` of the sizes of such finite affine covers, the number `t(U)` of Tags 01XI and 071L. `Scheme.affineCoverNum_le` bounds it by the size of any supplied cover. For quasi-compact `U` the set of sizes is nonempty, so its infimum belongs to it, and `Scheme.exists_affineCover_affineCoverNum` gives a cover attaining the minimum. `Scheme.eq_bot_of_affineCoverNum_eq_zero` then shows that a quasi-compact open of covering number zero is empty. Without quasi-compactness the infimum may be over an empty set and then equals zero.

The module docstring also announces a lemma that in a quasi-separated scheme a nonempty finite intersection of quasi-compact opens is quasi-compact; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/UniformVanishing/CoverNumber.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.affineCoverNum_bot`, `AlgebraicGeometry.isCompact_finsetInf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
