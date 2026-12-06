# Induction along an ideal-pushforward filtration

Module `StacksFrontier.AlgebraicGeometry.CoherentDevissage.DevissageFiltration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a scheme; coherence is the root predicate `SheafOfModules.IsCoherent`.

`HasIdealFiltration F` (the conclusion of Tag 01YF for one module F) says: there are n ∈ ℕ, modules `G i` for i ∈ ℕ and maps `f i : G i ⟶ G (i + 1)` such that, for i < n, `f i` is a monomorphism and its cokernel is coherent; `G 0` is zero; `G i` is coherent for i ≤ n; `G n ≅ F`; and for each i < n, `cokernel (f i)` is isomorphic to `ι_* I` for some closed immersion `ι : Z ⟶ X` with Z integral and some quasi-coherent ideal I of `𝒪_Z`. Every clause is bounded by n.

- `hasIdealFiltration_of_chain`: the coherence of the cokernels need not be given; it follows from the coherence of `G i` and `G (i + 1)` (Tag 01BY (3), cokernels).
- `cokernel_ofLE_congr`: equal pairs of subobjects V ≤ W have isomorphic quotients.
- `hasIdealFiltration_of_subobjectFiltration`: a monotone chain `G : Fin (n + 1) → Subobject F` from ⊥ to ⊤ with coherent terms, whose successive quotients are direct images of nonzero coherent ideals on integral closed subschemes, gives `HasIdealFiltration F`. The chain is extended to ℕ by truncating the index at n.

Let P be a property of `𝒪_X`-modules that holds for `⊤_ X.Modules` and is stable under extensions of coherent modules.

- `property_of_monoChain_lt`: if P holds for every `cokernel (f i)` with i < n (with the bounded hypotheses above), then P holds for every `G m` with m ≤ n. The induction applies extension stability to `G i ⟶ G (i + 1) ⟶ cokernel (f i)`.
- `property_of_hasIdealFiltration`: if moreover P holds for every `ι_* I` as above, then P F for every F with `HasIdealFiltration F`; P is carried across isomorphisms by `property_of_iso`.
- `property_of_forall_hasIdealFiltration`: Tag 01YG under the extra hypothesis that every coherent module has such a filtration.

The existence of the filtration (Tag 01YF) is not proved here. The module docstring's results showing that the older predicate `HasIdealDevissage` fails on schemes with empty underlying space are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentDevissage/DevissageFiltration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 7 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.CoherentDevissage.hasIdealFiltration_of_hasIdealDevissage`, `Stacks.AlgebraicGeometry.CoherentDevissage.hasIdealFiltration_of_isZero`, `Stacks.AlgebraicGeometry.CoherentDevissage.hasIdealFiltration_terminal`, `Stacks.AlgebraicGeometry.CoherentDevissage.not_forall_hasIdealDevissage_of_isEmpty`, `Stacks.AlgebraicGeometry.CoherentDevissage.not_forall_isNoetherian_hasIdealDevissage`, `Stacks.AlgebraicGeometry.CoherentDevissage.not_hasIdealDevissage_of_isEmpty`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
