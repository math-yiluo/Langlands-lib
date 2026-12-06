# Embedding an affine scheme over its base into a projective bundle

Module `StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.PushforwardEmbedding`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine morphism `f : X ⟶ S`, the module `structurePushforward f = f_*𝒪_X` is quasi-coherent. On an affine open `V ⊆ S` put `R = Γ(V, 𝒪_S)` and `A = Γ(f⁻¹(V), 𝒪_X)`. The map `symLift` extends the identity on degree-one generators of `Sym_R(A)` using multiplication in `A`. The affine comparison of homogeneous pieces with the sectionwise symmetric powers gives `sectionLift` from the graded ring of sections of the sheaf symmetric algebra over `V` to `A`. It sends `oneSection`, the degree-one generator associated to the function 1, to 1, and every element of `A` has a degree-one preimage.

For a ring map `μ` from a graded ring to a commutative ring with `μ(s) = 1`, where s is homogeneous, `awayEvalOfEqOne` sends a degree-zero fraction `a/sᵐ` to `μ(a)`. It is surjective if the elements of the degree of `s` already map onto the target (`awayEvalOfEqOne_surjective`). Applying this to the local section ring gives a closed immersion into the distinguished open of Proj at `oneSection`. Composing with that open inclusion gives `chartEmbedding`, an immersion into the whole Proj.

The multiplication maps and the distinguished degree-one sections commute with restriction. By `chartEmbedding_comp_projInclusionMap` the chart maps therefore glue to `embedding f : X ⟶ 𝐏(f_*𝒪_X)`. The equation `embedding_comp_toBase` puts the embedding over `S`; `isPullback_chart` identifies its base change to a Proj chart over `V` with the local construction. Target locality then gives `isImmersion_embedding`. If `f` is finite, `isClosedImmersion_embedding` uses finiteness of the composite with the separated bundle projection to make the immersion closed. The affine hypothesis alone gives an immersion, not necessarily a closed immersion.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteMorphismProjective/PushforwardEmbedding.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 57 declarations of the source file 56 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.FiniteMorphismProjective.symPieceAddEquiv_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
