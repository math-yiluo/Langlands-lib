# Flat finitely presented models by spreading out

Module `StacksFrontier.RingTheory.SpreadingOut.FlatModel.FiniteTypeModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `S` be a finitely presented commutative `R`-algebra and `M` a finitely presented `S`-module flat over `R`. `Module.Flat.exists_finiteType_model` (Stacks 02JO (1)) gives a commutative ring `R₀` of finite type over `ℤ`, an `R₀`-algebra `S₀` of finite type and a finite `S₀`-module `M₀` flat over `R₀`, with comparisons exhibiting `S = R ⊗_{R₀} S₀` and `M = S ⊗_{S₀} M₀`.

Starting from a finite type model, in the namespace `Algebra.FiniteTypeSystem`, `flatLocus` and `isOpen_flatLocus` describe the open set of primes of a stage `S_λ` at which the localized module is flat over the stage base `R_λ`. These loci pull back to an increasing open cover of `Spec S`, using eventual flatness at each prime. Quasi-compactness makes one pullback cover, and `exists_map_ringMap_eq_top` makes the ideal of its closed complement the unit ideal at a later stage. `exists_flat_stage` thus gives a stage that is flat everywhere.

`Module.Flat.exists_finitePresentation_model_of_directed` (Stacks 02JO (2)) gives, for any directed colimit presentation `R = colim A_λ`, a finitely presented `A_λ`-algebra `T` and a finitely presented `T`-module `P` flat over `A_λ` at one stage, with `S = R ⊗_{A_λ} T` and `M = S ⊗_T P`. The finite type ring `R₀` is finitely presented over `ℤ`, so its map to `R` factors through a stage, and the model is base changed along it. `AlgHom.exists_comp_eq_of_finitePresentation` and `LinearMap.exists_comp_eq_of_finitePresentation` prove the needed factorization principles by lifting finitely many generators and enforcing finitely many relations at a later index.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02JO](https://stacks.math.columbia.edu/tag/02JO) | `Module.Flat.exists_finiteType_model` | (1) |
| [02JO](https://stacks.math.columbia.edu/tag/02JO) | `Module.Flat.exists_finitePresentation_model_of_directed` | (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 1.8.4.2 | `Module.Flat.exists_finitePresentation_model_of_directed` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/SpreadingOut/FlatModel/FiniteTypeModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
