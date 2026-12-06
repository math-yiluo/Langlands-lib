# Homogeneous evaluation cochains

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.EvaluationCochain`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given a degree-t internal Hom section φ from L to M and a degree-r local section k of K, `evaluationCochain` acts on a degree-s internal Hom section ψ from K to L by first evaluating ψ at k, then applying φ. The operation has degree t+r and includes the sign (−1)^(r−(r+s)r). It is constructed on the slice over the object where φ and k are sections, so k is restricted when evaluating over a smaller object.

Through the section-to-cochain identification this gives `evaluationSection`, a section of SheafHom(SheafHom(K,L),M) of degree t+r. The file proves its value on sections over objects of the slice (`evaluationSection_applyOver`), its additivity and O(U)-linearity in φ and in k (`evaluationSection_add_left`, `evaluationSection_smul_right` and their companions), and its compatibility with restriction (`evaluationSection_restrict`); `evaluationCochainAt` transports the cochain to a degree n with t+r = n. These are ingredients for, not yet the construction of, the evaluation chain map.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EvaluationCochain.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 16 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.evaluationCochainAt_v`, `AlgebraicGeometry.RingedSite.evaluationSection_apply`, `AlgebraicGeometry.RingedSite.map_id_section`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
