# Čech cocycles and sections on the complement

Module `StacksFrontier.RingTheory.LocalCohomology.SectionsIso.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : Fin r → R` generate the ideal `I` (`Ideal.span (Set.range f) = I`), `U = Spec R ∖ V(I)` and `M` an `R`-module in a universe independent of that of `R`. `kerCechDOneEquivComplementGlobalSections` identifies the kernel of the degree-one Čech differential `Cech.cechD f M 1` with the global sections on `U` of `complementTilde R I M`, `R`-linearly: cocycles are compatible families of fractions on the `D(fᵢ)`, these are locally fractional sections on `U`, and these are transported to `ι ''ᵁ ⊤`. The last step is `complementGlobalSectionsEquiv`, from the sections `imageTopSections` over `ι ''ᵁ ⊤`; it is `R`-linear by `complementGlobalSections_smul`, since `a ∈ R` acts at each prime by `a/1` (`imageTopScalars_apply_coe`). The composite with the degree-zero cohomology of the Čech cone, named in the module docstring, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/SectionsIso/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.cechSectionsIso`, `Stacks.LocalCohomology.cechSectionsIso_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
