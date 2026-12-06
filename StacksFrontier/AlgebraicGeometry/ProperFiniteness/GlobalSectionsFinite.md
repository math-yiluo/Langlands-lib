# Finiteness of global functions on a proper scheme over a Noetherian ring

Module `StacksFrontier.AlgebraicGeometry.ProperFiniteness.GlobalSectionsFinite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`finiteGlobalSectionsOfProper` proves `FiniteGlobalSectionsOfProper`: if A is a Noetherian ring and g : V → Spec A is proper, then the ring map Γ(Spec A, ⊤) → Γ(V, ⊤) is finite (the degree-zero case of Stacks, Tag 02O6 for the structure sheaf). Properness over the Noetherian affine base makes V Noetherian (`ProperCoherentImage.isNoetherian_of_isProper_of_isAffine`), so 𝒪_V is coherent; `ProperCoherenceWitness.isCoherent_pushforward` makes g_*𝒪_V coherent, and `CoherentFinite.finite_sections` makes its sections over the affine open ⊤ a finite Γ(Spec A, ⊤)-module. Those sections are Γ(V, ⊤) with scalars restricted along `g.appTop`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperFiniteness/GlobalSectionsFinite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
