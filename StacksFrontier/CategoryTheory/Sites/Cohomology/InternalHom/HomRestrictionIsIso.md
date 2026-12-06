# The internal Hom restriction map is an isomorphism

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.HomRestrictionIsIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an object U of a ringed site X with all three universes equal (`RingedSite.{u, u, u}`) and complexes A, B of modules, `isIso_of_isInternalHomRestrictionMap` shows that a chain map SheafHom(A, B)|_U ⟶ SheafHom(A|_U, B|_U) is an isomorphism, for arbitrary B. Its hypothesis, `IsInternalHomRestrictionMap`, identifies each local cochain component with the restriction comparison `internalHomOverIso` of ordinary internal Hom sheaves (Tag 0E8H). Those component maps are isomorphisms; their inverses assemble because cochains are arbitrary families of the homogeneous components, yielding sectionwise bijectivity in each degree and hence the chain isomorphism.

`complexMap_naturality_right` proves that the restriction comparison `DerivedHomRestriction.complexMap` of `derivedHomRestriction X U` commutes with the maps induced by a map g : B ⟶ B' of target complexes. Both sides agree after evaluation on a further local section since restriction and ordinary postcomposition commute.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/HomRestrictionIsIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
