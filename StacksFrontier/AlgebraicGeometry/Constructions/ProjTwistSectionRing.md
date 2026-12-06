# Homogeneous elements as sections of twists

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjTwistSectionRing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an `ℕ`-graded commutative ring `S` with pieces `𝒮 n`, `twistGlobalSections 𝒮 n` is the group `Γ(Proj 𝒮, 𝒪(n))` for `n : ℕ`. `degreeSection 𝒮 n a` sends `a ∈ 𝒮 n` to the corresponding global section of `𝒪(n)`: `a` has degree zero in the shifted module `S(n)`, so the degree-zero global-section map applies. The construction is degree by degree; the file defines no multiplication on the direct sum of these groups and no ring homomorphism into it, which the module docstring announces.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjTwistSectionRing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 2 are kept. The 29 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
