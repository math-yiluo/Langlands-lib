# Local rings under degreewise localization

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.Twist.Fibre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `φ : 𝒜 →+*ᵍ ℬ` be a degreewise localization away from `g` (`IsAwayDegreewise φ g`), let `J` be a prime of `B` and `I = φ⁻¹ J`. `Stacks.GradedLocalization.IsAwayDegreewise.bijective_localRingHom` says that the induced map of local rings `A_I → B_J` (`Localization.localRingHom`) is bijective; it combines `injective_localRingHom` and `surjective_localRingHom`. Since `φ g` is a unit, it lies outside `J` (`map_mem_primeCompl`), and an element of `A` whose image is a power of `φ g` times an element outside `J` lies outside `I` (`mem_primeCompl_of_map_eq`). Surjectivity writes `φ g ^ k * b` and `φ g ^ m * t` as images of `a` and `s` and takes the fraction `a * g ^ m / (g ^ k * s)`. Injectivity lifts the witness of equality in `B_J` in the same way and kills the resulting element of the kernel of `φ` by a further power of `g`. These are localizations at prime complements, not homogeneous localizations, and no hypothesis that `g` has degree zero is used.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/Fibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.GradedLocalization.IsAwayDegreewise.mem_primeCompl`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
