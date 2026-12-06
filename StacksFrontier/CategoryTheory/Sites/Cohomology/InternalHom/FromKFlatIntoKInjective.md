# K-injectivity of internal Hom from a K-flat source

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.FromKFlatIntoKInjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site whose topology admits sheafification of abelian groups and satisfies `WEqualsLocallyBijective`, with the sheaf tensor product additive in each variable and the tensor bicomplex of any two complexes existing, the theorem `isKInjective_sheafHomComplex_of_curryIso` (Stacks 0A96) proves that SheafHom(L,I) is K-injective for L K-flat and I K-injective, provided an isomorphism of complexes SheafHom(K, SheafHom(L,I)) ≅ SheafHom(Tot(K⊗L), I) is supplied for every complex K, as the currying isomorphism of Stacks 0A90 would give. It does not construct this isomorphism.

Indeed, for acyclic K, maps from K into SheafHom(L,I) in the homotopy category are computed by degree-zero cohomology of global sections of the corresponding internal Hom. The given isomorphism identifies this group with homotopy-category maps Tot(K⊗L) → I. The total tensor is acyclic by K-flatness, and there is at most one such map by K-injectivity of I (`CochainComplex.subsingleton_homotopyCategory_hom_of_acyclic_of_isKInjective`). So there is at most one map K → SheafHom(L,I) in the homotopy category (`subsingleton_homotopyCategoryHom_sheafHomComplex`), which is the vanishing criterion used in the proof.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/FromKFlatIntoKInjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
