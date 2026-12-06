# Comparisons for iterated scheme base change

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometrically.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The iterated pullback of a scheme along a pair of morphisms is isomorphic to the pullback along their specified composite (`iteratedBaseChangeIso`), compatibly with projection to the original scheme (`iteratedBaseChangeIso_fst`). When two paths share a composite, the file uses these isomorphisms to construct a comparison morphism between the indicated base changes (`iteratedBaseChangeComparison`) and checks its projection equation (`iteratedBaseChangeComparison_fst`). After its first projection lemma, `iteratedBaseChangeIso` is marked `irreducible`, so later proofs use it only through that lemma. The module docstring also lists a compatibility of the isomorphism with the second projection, which is not in the file.

For towers of fields the spectrum maps compose as required by the scalar tower (`specMap_algebraMap_comp`). The spectrum map of a purely inseparable field extension is universally injective (`universallyInjective_specMap_of_isPurelyInseparable`): the criterion by field-valued points reduces this to uniqueness of extensions of field maps across a purely inseparable extension.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometrically/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.iteratedBaseChangeIso_snd`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
