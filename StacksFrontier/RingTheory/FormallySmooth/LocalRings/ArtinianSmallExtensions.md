# Factoring Artinian square-zero lifts through small extensions

Module `StacksFrontier.RingTheory.FormallySmooth.LocalRings.ArtinianSmallExtensions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `φ : R →+* S` be a local homomorphism of local rings. Suppose (`hsmall`) that lifts exist through small extensions: for every local ring `A` (in a fixed universe) with nilpotent maximal ideal and every ideal `J` with `J ^ 2 = ⊥` such that `A → A ⧸ J` is an `IsSmallExtension` and `A ⧸ J` is local, every local `f : R →+* A` and local `gbar : S →+* A ⧸ J` with `gbar ∘ φ = (A → A ⧸ J) ∘ f` and bijective map of residue fields lift to a local `g : S →+* A` with `g ∘ φ = f` and `(A → A ⧸ J) ∘ g = gbar`.

`lift_of_smallExtensions_artinian_squareZero_annihilated` then gives the same lifting for every ideal `J` with `J ^ 2 = ⊥` and `𝔪_A * J = ⊥`, with `A` local of nilpotent maximal ideal and `A ⧸ J` local Artinian; the extensions need not be small. This is a step in the proof of the local lifting criterion of Tag 0DYG.

The proof lifts `gbar` to `A ⧸ K` for every coatom `K` of `J`, a small extension of `A ⧸ J`. These lifts define a map from `S` to the fibre product `P` of all the `A ⧸ K` over `A ⧸ J`. Since `J` is a semisimple `A`-module, the intersection of its coatoms is zero, so `A → P` is injective. The kernel of `P → A ⧸ J` has square zero and is semisimple over `A`, which gives a retraction `P → A` compatible with `A ⧸ J`; composing it with `S → P` is the lift.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/FormallySmooth/LocalRings/ArtinianSmallExtensions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
