# Injectivity near a point of a morphism into a coherent module

Module `StacksFrontier.Topology.Sheaves.Modules.Generators.CoherentMonoNeighbourhood`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a topological space X, and φ : G → F a morphism of sheaves of R-modules with G of finite type and F coherent (`SheafOfModules.IsCoherent`). `Stacks.SheafOfModules.exists_isMono_over_of_stalk_injective` (Tag 01C0) proves: if the map of stalks φₓ : Gₓ → Fₓ of underlying abelian groups is injective, then there is an open U ∋ x such that the restriction `φ.over U` of φ to U is a monomorphism of sheaves of modules on U.

The proof: by coherence of F the kernel K of φ is of finite type, and Kₓ = 0 because stalks preserve monomorphisms and φₓ is injective. The library's form of Tag 01B8, applied to the zero map from the zero sheaf into K (surjective on the stalk at x), gives an open U ∋ x with K_y = 0 for every y ∈ U. Exactness of stalks of the kernel sequence then makes φ_y injective for y ∈ U, and a morphism of abelian sheaves injective on all stalks of an open V is injective on sections over V.

All declarations other than the theorem are private helpers. Tag 01B8 is stated for ringed spaces, so the file builds one on X with the constant sheaf ℤ as structure sheaf; it plays no role in the result. R need not be commutative, and the space, rings and modules lie in one universe.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01C0](https://stacks.math.columbia.edu/tag/01C0) | `exists_isMono_over_of_stalk_injective` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/Generators/CoherentMonoNeighbourhood.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
