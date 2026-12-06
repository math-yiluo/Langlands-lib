# Pullback preserves finite local freeness of a given rank

Module `StacksFrontier.AlgebraicGeometry.ComponentDegrees.Rank`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ Y` be a continuous map of topological spaces, `S` a sheaf of rings on `Y`, `R` a sheaf of rings on `X`, and `φ : S ⟶ f_* R`. The file shows that the pullback along `φ` of a sheaf of modules that is finite locally free of rank `r` is again finite locally free of rank `r`. It serves as an input to the degree formula of Tag 0AYW, where a finite locally free sheaf is restricted to a one-dimensional component.

## Main results

- `opensMap_final` (an alias of `Stacks.Topology.final_opensMap`): the functor `Opens.map f` is final. `opensOverPost_final`: so is the induced functor from opens over `U` to opens over `f ⁻¹ U`.
- `exists_pullbackOver`: for a sheaf of `S`-modules `M` and an open `U` of `Y`, there is a colimit-preserving functor `G` from sheaves of modules over `S|_U` to sheaves of modules over the restriction of `R` to `f ⁻¹ U`, with `G(𝒪) ≅ 𝒪` and `G(M|_U)` isomorphic to the restriction of `pullback φ M` to `f ⁻¹ U`.
- `rankPullbackData`: if `M` satisfies `IsFiniteLocallyFreeOfRank M r`, so does `(SheafOfModules.pullback φ).obj M`, with the same index types for the local bases.

## Proofs

`G` is the pullback along the restricted morphism `φ|_U`; finality of the functor induced by `Opens.map f` on slices (`opensOverPost_final`) makes the pullback of the structure sheaf the structure sheaf (Mathlib's `pullbackObjUnitToUnit`), and the second isomorphism comes from comparing two composite adjunctions through conjugate isomorphisms. `rankPullbackData` then transports the local generating sections of `M` over each open `Uᵢ` of a cover to sections over `f ⁻¹ Uᵢ`. Mathlib's statement that the pullback of a free sheaf is free does not suffice, because the local data lives on the slice sites.

## Watch

- `exists_pullbackOver` and `rankPullbackData` take `(SheafOfModules.pushforward φ).IsRightAdjoint` as an instance hypothesis. It can be synthesized, but only slowly; being a proposition, it agrees with any instance supplied.
- `IsFiniteLocallyFreeOfRank` is the predicate of the library's module on locally free sheaves, not a Mathlib notion; its local data records generating sections over slice sites.
- Spaces, rings and modules all live in one universe `u`.
- `rankPullbackData` is a theorem despite its name.

References: Tags 0AYW, 01C6.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ComponentDegrees/Rank.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
