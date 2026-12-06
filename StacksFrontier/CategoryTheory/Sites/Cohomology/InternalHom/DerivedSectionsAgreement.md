# Agreement of the global-sections comparison on different models

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedSectionsAgreement`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a ringed site (`RingedSite.{u, u, u}`) with sheafification and `WEqualsLocallyBijective` for abelian-group sheaves, a sheaf tensor product additive in each variable, and tensor bicomplexes of any two complexes. The comparison `derivedSheafHomGlobalSectionsEquiv` between zeroth cohomology of derived global sections of derived internal Hom and derived morphisms is constructed using chosen K-flat and K-injective representatives. `derivedSheafHomGlobalSectionsEquiv_apply_of_isKFlat` proves agreement with the computation `derivedSheafHomGlobalSectionsEquivOfKFlat` on any given K-flat complex `A` and K-injective complex `I` with isomorphisms `eA : Q A ≅ L`, `eI : Q I ≅ M`: the value on a class `x` is `eA⁻¹ ≫ (value at A, I of the transported class) ≫ eI`, the class being transported by `derivedSheafHomObjectsModelIso X eA eI`. The model changes compose as expected for a contravariant–covariant bifunctor (`derivedSheafHomObjectsModelIso_comp`, an instance of the abstract `bifunctorConj`). Applying naturality in the two representative variables, for arbitrary morphisms of `D(O)`, transports the cohomology class to the chosen pair and shows that its image is the stated derived morphism.

The module docstring also lists this agreement restated as an equality of the two bijections; that restatement is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedSectionsAgreement.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.derivedSheafHomGlobalSectionsEquiv_eq_of_isKFlat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
