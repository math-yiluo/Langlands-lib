# Sections as compatible Čech families

Module `StacksFrontier.RingTheory.LocalCohomology.SectionsIso.Compatible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : Fin r → R` be a finite family in a commutative ring and `M` an `R`-module in a universe independent of that of `R`. `cechCompatible f M` is the `R`-submodule of families `(mᵢ)` with `mᵢ ∈ M_{fᵢ}` whose images in `M_{∏ i ∈ t, f i}` agree for every finite set `t` of indices containing the two indices compared. `cechFamilyEquiv` assembles the identifications `Γ(D(fᵢ), M̃) ≅ M_{fᵢ}`. Since restriction of sections is the Čech transition map and the identification is injective (`restrict_eq_iff_cechι_eq`), and a prime in `D(f a) ∩ D(f b)` lies in `D(f a f b)` (`mem_cechBasicOpen_pair`), `mem_cechCompatible_iff` shows that a family of sections on the `D(fᵢ)` agrees at every common point exactly when its family of fractions is Čech compatible. This gives the `R`-linear equivalence `compatibleSectionsEquivCechCompatible`. If `Ideal.span (Set.range f) = I`, the principal opens cover `Spec R ∖ V(I)` and the sheaf axiom gives `moduleSectionsComplementEquivCechCompatible`: the locally fractional sections of `M` on the complement are the Čech compatible families.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/SectionsIso/Compatible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
