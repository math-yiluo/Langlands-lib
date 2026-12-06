# Symmetry of the pullback–tensor comparison

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorComparisonBraided`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed space Z, `Stacks.PullbackTensorCoherence.braidedCategory` gives the braiding on its sheaves of modules for the sheaf tensor product. The formula `braiding_tmul` says that on each open the braiding sends the image of a local pure tensor `a ⊗ b` to the image of `b ⊗ a`.

Let `f : X → Y` be a morphism of ringed spaces, `A, B` sheaves of `𝒪_Y`-modules, and `c_(f, A, B) : f^*(A ⊗ B) → f^*A ⊗ f^*B` the map `pullbackTensorComparison`. The theorem `pullbackTensorComparison_braiding` gives
`c_(f, B, A) ∘ f^*(β_(A, B)) = β_(f^*A, f^*B) ∘ c_(f, A, B).`
The pullback and tensor extensionality lemma reduces equality to the images of local pure tensors under the pullback unit; naturality of that unit and the two section formulas send each such image to the tensor of the pulled-back sections in reversed order. The module docstring also announces braided monoidal functor structures on `f^*` and a symmetric structure; they are not in the file, which proves only this square.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackTensorComparisonBraided.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.PullbackTensorCoherence.pullbackComparisonBraided`, `Stacks.PullbackTensorCoherence.pullbackComparisonLaxBraided`, `Stacks.PullbackTensorCoherence.symmetricCategory`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
