# Uniform vanishing for higher direct images

Module `StacksFrontier.AlgebraicGeometry.HigherDirectImageQcqs.UniformVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ S be quasi-compact and quasi-separated, with S quasi-compact (`CompactSpace S`). `Stacks.AlgebraicGeometry.HigherDirectImageQcoh.exists_isZero_rightDerived_pushforward` gives an integer N, depending on f alone, such that Rᵖ f_* F = 0 for every p ≥ N and every quasi-coherent module F on X, the higher direct images being `(Scheme.Modules.pushforward f).rightDerivedPlus p` at the standard model of the derived category. `exists_isZero_rightDerivedNat_pushforward` gives the natural-number version for `Functor.rightDerived`; `exists_isZero_rightDerivedPlus_pushforward` gives the integer version for arbitrary `HasDerivedCategory` instances on the two module categories.

The proof takes a finite affine cover Sⱼ of S and finite affine covers Uⱼᵢ of the preimages f⁻¹(Sⱼ). For each j it bounds the degrees by the maximum over subsets I of the fibre index set of |I| plus the affine covering number of ⋂_{i ∈ I} Uⱼᵢ; N is one more than the maximum over j. Above this bound the cohomology of every quasi-coherent module on f⁻¹(Sⱼ) vanishes. On each affine Sⱼ, the higher direct images are quasi-coherent, so their higher cohomology vanishes, and the Leray comparison identifies the global sections of Rᵠ(f ∣_ Sⱼ)_* with the cohomology of f⁻¹(Sⱼ); a quasi-coherent module on an affine scheme with zero global sections is zero. Compatibility of higher direct images with restriction to an open of the base, and the fact that a module whose restrictions to the members of an open cover vanish is zero, give vanishing on S.

The version over an affine base that the module docstring announces is not in this file. The 071N row of the table below is attached to `isQuasicoherent_higherDirectImage`, which is declared in another file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01XJ](https://stacks.math.columbia.edu/tag/01XJ) | `exists_isZero_rightDerived_pushforward` | uniform_vanishing |
| [01XJ](https://stacks.math.columbia.edu/tag/01XJ) | `exists_isZero_rightDerivedNat_pushforward` | uniform_vanishing |
| [01XJ](https://stacks.math.columbia.edu/tag/01XJ) | `exists_isZero_rightDerivedPlus_pushforward` | uniform_vanishing |
| [071N](https://stacks.math.columbia.edu/tag/071N) | `isQuasicoherent_higherDirectImage` | quasi-coherence of the higher direct images |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 1.7.21 | `exists_isZero_rightDerivedNat_pushforward` | vanishing bound |
| EGA | III 1.4.12 | `exists_isZero_rightDerivedNat_pushforward` | existence of r |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HigherDirectImageQcqs/UniformVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.HigherDirectImageQcoh.exists_isZero_rightDerived_of_isAffine_target`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
