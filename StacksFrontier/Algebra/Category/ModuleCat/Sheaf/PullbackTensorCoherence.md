# Coherence of the pullback–tensor comparison

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorCoherence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X → Y` be a morphism of ringed spaces. In `Stacks.PullbackTensorCoherence`, `pullbackTensorComparison` is the canonical isomorphism `c_(A, B) : f^*(A ⊗ B) → f^*A ⊗ f^*B` for sheaves of `𝒪_Y`-modules. `tmul` is the section of the tensor product sheaf given by a local pure tensor. By `pullbackTensorComparison_pullbackUnit`, `c_(A, B)` sends the pullback-unit image of `a ⊗ b` to the tensor of the respective unit images of `a, b`. The map `pullbackUnitComparison` from `f^*𝒪_Y` to `𝒪_X` sends the unit image of a scalar section r to `f^♯(r)`. Throughout, `⊗`, the associator and the unitors are those of `Stacks.PullbackGradedAlgebra.monoidalCategory`, made a local instance.

The theorems `pullbackTensorComparison_naturality_left` and `pullbackTensorComparison_naturality_right` give naturality in each variable. `pullbackTensorComparison_associator` identifies the two comparisons from `f^*((A ⊗ B) ⊗ D)` to `f^*A ⊗ (f^*B ⊗ f^*D)`. `pullbackTensorComparison_leftUnitor` and `pullbackTensorComparison_rightUnitor` give the two unit diagrams with the structure-sheaf comparison as the map on units.

The adjunction proves `pullback_hom_ext`: maps out of `f^*M` are determined by their values on the unit images of local sections of M. For tensor products and left-associated triple tensor products, `pullback_tensor_hom_ext` and `pullback_tensor_hom_ext₂` reduce these tests to pure tensors. The comparison equations then follow from the factorwise formulas for whiskering and tensor maps, rebracketing for the associator, and scalar multiplication for the unitors. This does not require the pullback-unit images to exhaust the sections of the pullback, and the coherence diagrams are not packaged here as a monoidal functor. The module docstring announces that monoidal functor, together with a morphism-level description of the multiplication and unit of a sheaf of graded algebras and a few auxiliary lemmas; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackTensorCoherence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 40 declarations of the source file 21 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
