# Functions on a punctured spectrum at depth at least two

Module `StacksFrontier.AlgebraicGeometry.FundamentalGroup.PuncturedSpectrumSectionsDepthTwo`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a Noetherian ring and I ⊆ R an ideal, and write U = Spec R ∖ V(I).

- `subsingleton_localCohomologyModule_of_lt_depth`: for a finitely generated ideal I and a finite R-module M with IM ≠ M, the local cohomology module H^i_I(M) (`localCohomologyModule`) is zero for every i < depth_I(M). This is the vanishing below the depth, known for the derived-supported-sections model, transported along the degreewise comparison of the two models of local cohomology.
- `bijective_complementTopScalars_of_depth_ge_two`: if I is proper and depth_I(R) ≥ 2, the restriction map R → Γ(U, 𝒪_U) (`complementTopScalars I`) is bijective. In the four-term exact sequence 0 → H⁰_I(R) → R → Γ(U, 𝒪_U) → H¹_I(R) → 0 of Tag 0DWR both outer terms vanish by the previous result.
- `bijective_appTop_of_punctured_of_depth_ge_two`: if R is local with depth_𝔪(R) ≥ 2 and f : X → Spec R is an open immersion whose image is the punctured spectrum, then R ≅ Γ(Spec R, 𝒪) → Γ(X, 𝒪_X) is bijective. The private lemma `complementZeroLocus_maximalIdeal` identifies the punctured spectrum with the complement of V(𝔪); f and the inclusion of that open differ by an isomorphism of sources, whose map on global sections is invertible.

The statements concern functions only; nothing is said about extending covers.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 XII 1.5 | `subsingleton_localCohomologyModule_of_lt_depth` | more general |
| EGA | IV 19.9.8 | `bijective_complementTopScalars_of_depth_ge_two` | special case |
| SGA | 2 III 3.4 | `bijective_complementTopScalars_of_depth_ge_two` | (1)⇒(2) |
| SGA | 2 III 3.5 | `bijective_complementTopScalars_of_depth_ge_two` | (1) ⇒ (2), special case |
| EGA | I 2.4.1 | `complementZeroLocus_maximalIdeal` | partial |
| SGA | 2 III 3.4 | `bijective_appTop_of_punctured_of_depth_ge_two` | (1)⇒(2) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FundamentalGroup/PuncturedSpectrumSectionsDepthTwo.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
