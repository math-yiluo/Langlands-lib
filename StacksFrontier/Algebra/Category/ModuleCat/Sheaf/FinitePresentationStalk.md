# The nonvanishing locus of a section of an invertible sheaf is open

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FinitePresentationStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a ringed space with local stalk rings, `L` a sheaf of modules, and `s` a global section. The set `Stacks.SheafOfModules.nonvanishingLocus L s` is {x | sₓ ∉ 𝔪ₓ Lₓ}. Given an isomorphism ψ : L ⊗ N ≅ O_X, `mem_nonvanishingLocus_iff` says that a point belongs to this set exactly when some neighbourhood admits a section of `N` pairing with the restriction of `s` to give the unit section. For invertible `L`, `isOpen_nonvanishingLocus` obtains such a pairing and proves openness, and `nonvanishingOpen` packages the subset as an open.

Over a commutative local ring `R` with maximal ideal `𝔪`, `exists_tmul_eq_one` states that for `Θ : M ⊗[R] P ≃ₗ[R] R`, a vector s ∉ 𝔪M pairs to `1` with some `n : P`; `notMem_smul_of_tmul_eq_one` gives the converse. If all pairings lay in `𝔪`, the linear automorphism `pairingAut Θ`, obtained by contracting with `Θ.symm 1`, would send `s` into 𝔪M, forcing s ∈ 𝔪M. Applying this result to the stalk pairing and representing its second input by a germ gives the local unit equation after shrinking.

The algebraic lemma needs no finite generation. The local-ring condition is an instance hypothesis on every stalk, and the ringed space is a `RingedSpace.{u, u}`, so carrier, rings and modules share one universe. Invertibility is the library's `Stacks.SheafOfModules.IsInvertible`; the trivialization ψ comes from `isInvertible_iff_exists_tensor_iso_unit` of another file. Here nonvanishing is nonzero reduction modulo the maximal ideal, not merely a nonzero germ. The module docstring also lists a lemma transporting membership in 𝔪 • ⊤ across `stalkModule_eq`; it is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CY](https://stacks.math.columbia.edu/tag/01CY) | `isOpen_nonvanishingLocus` | openness |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.5.2 | `isOpen_nonvanishingLocus` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FinitePresentationStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 28 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.mem_smul_top_congr`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
