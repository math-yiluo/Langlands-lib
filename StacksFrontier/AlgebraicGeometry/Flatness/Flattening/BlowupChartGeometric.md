# Reading freeness on a base-changed blowup chart

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.BlowupChartGeometric`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Steps toward a geometric reading of Tag 0810 on the base change of a blowup chart. Throughout, f : X → S, ℐ is an ideal sheaf on S, U an affine open of S and a ∈ ℐ(U).

- `Stacks.Blowup.chartBaseChangeSectionAlgEquiv_includeRight`: for an affine open U_X ⊆ f⁻¹U, the isomorphism `chartBaseChangeSectionAlgEquiv` from Γ(X, U_X) ⊗ (chart ring) to the sections of the base change over the chart sends 1 ⊗ t to the image of t under the second projection, so it is compatible with the chart ring as well as with Γ(X, U_X).
- `Stacks.Blowup.nonempty_free_sections_chartBaseChange`: for X affine with f(X) ⊆ U and F quasi-coherent on X, if the quotient of (Γ(X) ⊗ chart ring) ⊗ Γ(F) by its torsion for powers of a becomes free of rank r after inverting g, then the sections of the strict transform of F over the base-changed chart become free of rank r after inverting the image of g. The proof identifies these sections with the torsion quotient over the section ring and transports freeness with `nonempty_free_quotient_torsion_of_algEquiv`, which moves rank-r freeness of such a localized torsion quotient along an isomorphism of A-algebras B ≃ B₀.
- `AlgebraicGeometry.exists_restrict_iso_free_of_mem`: for an open immersion g : Y → X, an isomorphism from the restriction of F to an open W ∋ y of Y to a free module gives an open V ∋ g(y) of X on which F is free on the same index type (V is the image of W).
- `exists_restrict_iso_free_of_basis_away`: for G quasi-coherent, V affine, g ∈ Γ(V) and a point y of Spec Γ(V) with g ∉ y, if Γ(G, V)_g is free of rank r over Γ(V)_g, then G restricted to some open containing the image of y is free of rank r.
- `Stacks.ModuleStalkSpecialization.nonempty_linearEquiv_pi_of_basis_stalk`: for F quasi-coherent and x in an affine open U, a rank-r basis of the stalk of F at x makes the localization of Γ(F, U) at the prime of x free of rank r.
- `Ideal.isPrime_map_comap_includeRight`: for A flat over R with every fibre geometrically integral and any R-algebra T, the extension of a prime p' of T to A ⊗[R] T is prime and contracts to p'; the fibres of T → A ⊗[R] T are domains and the map is flat.
- `exists_prime_comap_of_ringEquiv` reads such an extended prime through a ring isomorphism B ≃ B₀, giving a prime of B₀ that avoids the image of a given element and contracts to a given prime p₀ along a compatible map φ.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 6.5.1 | `Ideal.isPrime_map_comap_includeRight` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/BlowupChartGeometric.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
