# Affine base change of associated sheaves

Module `StacksFrontier.AlgebraicGeometry.SectionsColimit.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let φ : R → T be a map of commutative rings and f : Spec T ⟶ Spec R. In `Stacks.AlgebraicGeometry.SectionsColimit`, `pullbackSectionsIso` identifies global sections of f_*N with global sections of N with scalars restricted along φ, naturally for every module sheaf N on Spec T. Its underlying linear equivalence is the identity, with equality of scalar actions from naturality of the affine global-sections ring identification.

`tildePullbackIso` gives f* M̃ ≅ (T ⊗ᵣ M)̃ for every R-module M: both functors are left adjoint to the same functor via the preceding comparison. `tildeSectionsPullbackIso` then identifies the global sections with T ⊗ᵣ M. For a quasi-coherent F on Spec R, the affine tilde–sections counit is invertible, so `sectionsPullbackIso` gives Γ(f*F) ≅ T ⊗ᵣ Γ(F), and `isQuasicoherent_pullback_specMap` shows f*F is quasi-coherent. Quasi-coherence is used to recover F from its sections, not in the comparison for an already associated sheaf.

Stacks Project, Tag 01BG.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionsColimit/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
