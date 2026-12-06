# Global derived Hom classes represented by a map and a postcomposition

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.StrictlyPerfectHomComparisonClass`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The ringed site `X` carries standing assumptions: sheafification of abelian sheaves with locally bijective weak equivalences, additivity of the sheaf tensor product in each variable, and existence of the tensor-product total complexes.

For K-flat `A` and K-injective `I`, `derivedSheafHomGlobalSectionsEquiv_apply_eq_ofKFlat` identifies the general equivalence from degree-zero derived global Hom cohomology to derived morphisms, `derivedSheafHomGlobalSectionsEquiv`, with its model-specific form `derivedSheafHomGlobalSectionsEquivOfKFlat`. It specializes the representative formula to identity isomorphisms.

For `f : A ⟶ J` with `A` K-flat and `J` K-injective, and a derived map `ψ : QJ ⟶ M`, `derivedGlobalSectionsClassOfHomComp` applies the target action of `ψ` to the class of `f`. `derivedSheafHomGlobalSectionsEquiv_derivedGlobalSectionsClassOfHomComp` says its image is `Q.map f ≫ ψ`, by target naturality and the model computation.

The module docstring announces the class corresponding to the strictly perfect comparison morphism and the results identifying it; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/StrictlyPerfectHomComparisonClass.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 3 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.derivedSheafHomGlobalSectionsEquiv_strictlyPerfectHomComparisonClass`, `AlgebraicGeometry.RingedSite.derivedSheafHomGlobalSectionsEquiv_strictlyPerfectHomComparisonClass_of_isStrictlyPerfect`, `AlgebraicGeometry.RingedSite.derivedSheafHomGlobalSectionsEquiv_symm_strictlyPerfectHomComparison`, `AlgebraicGeometry.RingedSite.strictlyPerfectHomComparisonClass`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
