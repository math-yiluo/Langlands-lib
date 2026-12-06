# Descending quasi-compact opens in inverse limits

Module `StacksFrontier.AlgebraicGeometry.LimitApprox.DescendOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file descends the intersection of two quasi-compact opens to an open at one stage of an inverse limit with affine transition maps, and identifies the intersection as the limit of the corresponding opens at the later stages. This is the first step of the one-affine-open argument for Noetherian approximation (Tag 07RN).

- `isLimitCompatibleOpensCone` takes a limiting cone c over a cofiltered diagram of schemes D, opens V j of the D.obj j compatible under inverse image along the transition maps, and an open U of the cone vertex with c.π.app j ⁻¹ᵁ V j = U for every j. The restricted cone `compatibleOpensCone` is then limiting. The proof uses that each square cut out by an open immersion is a pullback, together with connectedness of the index category.
- `exists_stage_preimage_eq_inf` assumes that U and W are opens of a quasi-separated scheme S, that U is compact and is the limit, through a cone p, of a system D indexed by the dual of a nonempty directed preorder with affine transition maps, and that W is quasi-compact. It gives a stage i and a quasi-compact open V there with p.app i ⁻¹ᵁ V = U.ι ⁻¹ᵁ W. Quasi-separatedness makes U ⊓ W quasi-compact, so Mathlib's `exists_preimage_eq` (Tag 01Z4, part (1)) applies.
- `laterStages` is the inclusion of the stages above i₀ into the index preorder, and `exists_le_laterStages` is its cofinality in a directed preorder. `laterDiagram` restricts D to those stages, `laterStageHom` is the transition map down to i₀, and `laterPreimage` pulls an open V₀ at i₀ back to each later stage. `laterPreimage_compatible` shows that this family is compatible, `isCompact_laterPreimage` that its members are quasi-compact when V₀ is and the transitions are affine, and `laterPreimage_preimage_eq` that every leg of the restricted cone cuts out the same open T of U when p.app i₀ ⁻¹ᵁ V₀ = T. `isLimitLaterCompatibleOpensCone` combines cofinal reindexing with `isLimitCompatibleOpensCone` to show that T is the limit of the `laterPreimage` family.
- `isLocallyNoetherian_of_locallyOfFiniteType_terminal` shows that a scheme locally of finite type over the terminal scheme is locally Noetherian, using that the terminal scheme is the spectrum of the lifted integers, and `quasiSeparatedSpace_of_locallyOfFiniteType_terminal` deduces that it is quasi-separated.
- `Stacks.Order.nonempty_Ici` and `Stacks.Order.isDirected_Ici` show that the stages above a given one form a nonempty type, directed when the preorder is.

The reindexing is onto a preorder in the universe of the schemes.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApprox/DescendOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
