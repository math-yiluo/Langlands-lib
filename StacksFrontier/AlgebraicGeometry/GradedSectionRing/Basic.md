# Associative multiplication for a tensor-power system

Module `StacksFrontier.AlgebraicGeometry.GradedSectionRing.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a monoidal category, a `PowerSystem` consists of a generator L, objects `P_n`, an isomorphism `P₀ ≅ 𝟙`, and isomorphisms `P_n ⊗ L ≅ P_(n + 1)`. The comparison `mulIso` constructs `P_a ⊗ P_b ≅ P_(a + b)` by recursion on b: at zero use the chosen comparison with the unit and the right unitor, and at the successor reassociate and use the preceding multiplication and the successor isomorphism. The identity `mulIso_assoc` follows by induction using monoidal coherence and transport along associativity of addition.

The construction `sectionMul` takes the product `sectionTensor` of two maps from the unit (their tensor product, precomposed with the inverse of the left unitor of the unit) and applies the comparison. For an invertible module on a ringed site with additive weak sheafification and locally bijective weak equivalences, `tensorPowerSystem` supplies this system in nonnegative degrees, and `tensorPowerMulIso_assoc` gives the resulting associativity identity for its powers. The isomorphism `tensorSheafPowerMulIso` transports the comparison to the sheafified tensor product. The unit section, the associativity, unit and commutativity laws for the multiplication of sections, the graded-monoid structures and the multiplication of sections of the tensor powers, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GradedSectionRing/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 60 declarations of the source file 22 are kept. The 38 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
