# Additivity of maps in cohomology over a field

Module `StacksFrontier.AlgebraicGeometry.TwistedCohomologyLocalization.OverFieldAction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field k and a scheme X with structure map f : X ⟶ Spec k, `baseRingHom` is the ring map k → Γ(X, 𝒪_X). `Sec` is module-valued evaluation on the whole open, whose right derived functors are additive (`additive_derived`).

For any two morphisms φ, ψ : A ⟶ B of 𝒪_X-modules and any degree p, `cohomologyOverFieldMap_add` identifies the map of φ + ψ on Hᵖ over k with the sum of the induced maps. It applies additivity of the derived evaluation functor and then additivity of restriction of scalars. No properness or coherence is required.

The module docstring announces the k-linear action of the global sections of a tensor power on the cohomology of the twists; that action and its properties are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistedCohomologyLocalization/OverFieldAction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 4 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
