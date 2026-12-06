# Local bases and the nonvanishing open of a section

Module `StacksFrontier.AlgebraicGeometry.NonvanishingTrivialize.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of modules `L` on a ringed space whose stalks are all local rings and a global section `s`, `nonvanishingLocus` consists of the `x` with `s_x ∉ 𝔪_x L_x`. A sectionwise trivialization on `V` writes sections uniquely as a function times its basis (`eq_triv_smul_basis`); the coordinate construction is compatible with restriction and scalar multiplication. `trivEval` is the local coefficient of `s`, and `mem_nonvanishingLocus_iff_isUnit` turns the stalk test into invertibility of its germ. Thus the intersection with `V` is the basic open of that coefficient (`nonvanishingLocus_inter`). For `L` invertible, a cover by trivializations (clause 2 of Tag 0B8M, `exists_cover_trivialization`) proves openness (`isOpen_nonvanishingLocus`) and defines `nonvanishingOpen`.

For `L` invertible, on every `W` contained in this open, `bijective_smul` says that `a ↦ a • s|_W` is a bijection from the functions on `W` to the sections of `L` over `W`. Locally one divides the coordinate by the unit coefficient. Injectivity makes the resulting functions agree on overlaps, so they glue by the sheaf property, which also makes the global coefficient unique. Nonvanishing means nonzero in the residue fibre, not simply a nonzero germ. The isomorphism `𝒪_X ⟶ L` over the nonvanishing open that the module docstring announces as the trivialization clause of Tag 01CY is not in the file; only its sectionwise form `bijective_smul` is.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.5.2 | `isOpen_nonvanishingLocus` | openness of X_f |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NonvanishingTrivialize/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 49 declarations of the source file 44 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.NonvanishingTrivialize.isIso_over_nonvanishingOpen`, `Stacks.NonvanishingTrivialize.isIso_over_of_le`, `Stacks.NonvanishingTrivialize.isIso_toPresheaf_app_of_bijective`, `Stacks.NonvanishingTrivialize.mem_nonvanishingOpen`, `Stacks.NonvanishingTrivialize.unitHomEquiv_symm_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
