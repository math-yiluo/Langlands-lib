# Quasi-coherent objects in a derived category on a chaotic site

Module `StacksFrontier.AlgebraicGeometry.DerivedQCoh.AffineSiteQuasiCoherentObjects`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed site with chaotic topology (`X.J = ⊥`), flat ring restrictions, and given derived base-change data `bc` on its ring sheaf. `isQCProperty` is the derived base-change condition `IsQC` of Tag 0GYV on a complex, and `qcohCohomologyProperty` requires its cohomology modules to be quasi-coherent. `isQC_eq_hasQuasicoherentCohomology` identifies the two as object properties by applying the flat-restriction comparison of Tag 0GZR, `isQC_iff_hasQuasicoherentCohomology`, pointwise and using propositional and function extensionality.

`equivOfEq` transports full subcategories of any category along equality of predicates, both functors being inclusions and unit and counit identities, yielding `derivedQuasiCoherentEquivQC`. Both subcategories are taken inside the same derived category of modules on the ring presheaf. The result does not identify the derived category of the abelian category of quasi-coherent modules with this full subcategory, nor does it compare different topologies. The scheme-level results listed in the module docstring (the chaotic site of affine opens, flatness of its restrictions, the equivalence of (4) and (5) of Tag 0GZZ and its triangulated structure) are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineSiteQuasiCoherentObjects.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 5 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 5 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
