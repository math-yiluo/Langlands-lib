# Hypercohomology computed by a K-injective internal Hom

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedSectionsViaAKInjectiveModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Suppose I and the sheaf Hom complex from A to I are K-injective. The definitions `derivedSheafHomSectionsEquivOfKInjectiveHom` and `derivedSheafHomGlobalSectionsEquivOfKInjectiveHom` give additive equivalences from degree-zero hypercohomology of RSheafHom(A,I) to derived morphisms, on the slice over an object U and globally, respectively. They first compute the derived internal Hom using I, then compute derived sections using the K-injective internal Hom complex, and finally identify the resulting degree-zero cohomology with morphisms in the indicated derived category. The global form uses the stated sheafification and local-bijection conditions. K-injectivity of the internal Hom itself remains a hypothesis of these statements. The module docstring says that its proof for a K-flat `A` (Stacks 0A96) is not available; that statement is out of date, as the library proves it as `isKInjective_sheafHomComplex_of_isKFlat`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedSectionsViaAKInjectiveModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
