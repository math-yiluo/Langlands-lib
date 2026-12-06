# Linearity of the global internal-Hom comparison

Module `StacksFrontier.AlgebraicGeometry.InternalHomCoherent.TopSectionsLinear`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X with a morphism f : X ⟶ Spec A, the additive identification of the morphisms G ⟶ M of modules on X with the global sections of their internal Hom respects the A-action induced by the map from A to the global functions of X. `Stacks.Algebraization.internalHomSectionsTopMapAddEquiv_smul` proves the scalar compatibility for any ring map A → Γ(X, ⊤) after evaluation on sections, where both sides act by multiplication by the same restricted scalar. Thus `internalHomSectionsTopLinearEquivGlobalSections` is an A-linear equivalence onto `(globalSectionsOver f).obj` of the internal Hom, and `finrank_hom_eq_finrank_globalSectionsOver_sheafHom` gives equality of their `Module.finrank` over A (which is 0 for a module of infinite rank).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/InternalHomCoherent/TopSectionsLinear.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
