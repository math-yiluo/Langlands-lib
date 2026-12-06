# Internal Hom out of the structure sheaf

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.FromTheStructureSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed site; the complex-level and derived results take its three universes equal (`RingedSite.{u, u, u}`), and the derived ones assume `HasDerivedCategory`. For a complex I of `O`-modules, `structureSheafHomIso` identifies SheafHom(O[0],I) with I by evaluation at the unit section. Locally, a homogeneous cochain out of O[0] is one map from the rank-one structure module and is determined by its value at 1. Restriction preserves that unit, and the differential of O[0] is zero, so the evaluation is a morphism of complexes; it is an isomorphism by that local bijectivity, and natural in I (`structureSheafHomEvaluation_naturality`).

The derived comparison first uses a K-injective representative and then transports to the given derived object. The theorem `derivedStructureSheafHomIso_model` shows that on the class of a K-injective complex I, `derivedStructureSheafHomIso` is the comparison `derivedSheafHomComparison` followed by evaluation at 1. The natural isomorphism `derivedStructureSheafHomNatIso` gives RSheafHom(O[0],−) ≅ Id on the derived category.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/FromTheStructureSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
