# Surjectivity on sections from vanishing first Čech cohomology

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechElementChase.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a topological space X (X and the modules in a universe u, the rings in u₂), and 0 → F₁ → F₂ → F₃ → 0 a short exact sequence of sheaves of R-modules. `epi_secF_map_g` (Tag 01EU) proves that F₂(W) → F₃(W), the map of `secF R W`, is surjective for an open W, given a set Cov of open covers (`OpenCover`, indexed by types in universe u) such that F₁ has vanishing higher Čech cohomology for every cover in Cov (`HasVanishingHigherCech`) and every open cover of W is refined by a cover of W in Cov. Only the vanishing of Ȟ¹ is used. The sheaves of abelian groups on X are assumed to have sheafification and the `WEqualsLocallyBijective` property.

## The element chase

`exists_preimage_of_cech` works with presheaves of abelian groups P₁ → P₂ → P₃ on X with zero composite, P₂ and P₃ sheaves, and 0 → P₁(O) → P₂(O) → P₃(O) exact on every open O. Let (U_i) be a family of opens contained in W and covering W with Ȟ¹((U_i), P₁) = 0 for Mathlib's `cechComplexFunctor`. Then a section s of P₃ over W that lifts to P₂ over each U_i lifts over W. The local lifts form a Čech 0-cochain T of P₂. Its coboundary maps to zero in P₃, so it comes from a 1-cochain C of P₁, which is a cocycle because P₁ → P₂ is injective. Then C = dB, and T − φ(B) is a 0-cocycle, which glues to a section of P₂ over W mapping to s.

## The other lemmas

`exists_cover_lift` turns the local surjectivity of the epimorphism F₂ → F₃ into an open cover of W on whose members a given section of F₃ lifts. `injective_app_map_f` and `exists_app_map_f_eq` give the left exactness of sections over every open, `presheafOf_map_f_comp_map_g` the zero composite, and `obj_le_of_carrier_eq` that the members of a cover of W lie in W. `epi_secF_map_g` refines the cover of `exists_cover_lift` by one in Cov and applies `exists_preimage_of_cech`.

The module docstring also announces a proof of the hypothesis of a dévissage theorem and a form of Tag 01EW; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechElementChase/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 8 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.CechElementChase.h01EU`, `Stacks.CechElementChase.higherCohomology_isZero_of_01EP`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
