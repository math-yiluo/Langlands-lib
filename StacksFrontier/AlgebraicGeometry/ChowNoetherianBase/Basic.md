# Proper surjectivity and proper charts of a scheme-theoretic image

Module `StacksFrontier.AlgebraicGeometry.ChowNoetherianBase.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If π : Y → X is proper and the inclusion of a dense open U ⊆ X factors through π, `surjective_of_proper_of_dense_open` shows that π is surjective: it is dominant, and proper.

Let U ⊆ V be opens of X over S, a : U → P a quasi-compact immersion into a proper S-scheme, j : V → ℙⁿ_S a quasi-compact immersion over S, and r : P → ℙⁿ_S an S-morphism with r ∘ a = j|_U. `exists_chart_of_image` gives an open immersion W → Im(a) into the scheme-theoretic image of a and a proper W → V through which the maps from U factor, compatibly over S. Since U → Im(a) is scheme-theoretically dominant, r restricted to Im(a) factors through the scheme-theoretic image of j, properly because Im(a) is proper over S; W is its pullback along V → Im(j).

The module docstring also announces Chow's lemma over a Noetherian base (Stacks 0200) from the existence of projective immersions of affine schemes, with the diagram packaging its conclusion; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ChowNoetherianBase/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 2 are kept. The 24 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
