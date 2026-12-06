# Lifting maps out of K-projective complexes

Module `StacksFrontier.Algebra.Homology.Resolution.ProjectiveResolution.KProjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In an abelian category `A`, let `P` be a K-projective integer-indexed cochain complex and let `α : L ⟶ K` be a quasi-isomorphism. `bijective_postcomp_quotient_map` says that composition with `α` gives a bijection from maps `P ⟶ L` to maps `P ⟶ K` in the homotopy category. This is Mathlib's left orthogonality of `P` to the acyclic complexes, read through the identification of the quasi-isomorphisms of the homotopy category with the morphisms whose cone is acyclic.

`CochainComplex.IsKProjective.exists_lift_of_quasiIso` gives a lift `β : P ⟶ L` of a given `γ : P ⟶ K` up to homotopy. If the terms of `P` are projective and the components of `α` are epimorphisms, the lift can be chosen to satisfy `β ≫ α = γ`. Projectivity lifts the components of the homotopy through those epimorphisms, and subtracting the resulting null-homotopic map corrects the initial lift.

A strictly bounded-above complex of projectives is K-projective by Mathlib; strict boundedness is not a hypothesis of either result. The bijection is in the homotopy category, not a claim of uniqueness for strict lifts.

The module docstring also announces a separate statement of uniqueness of the lift up to homotopy (Tag 064A; it follows from the injectivity in `bijective_postcomp_quotient_map`), the comparison of morphisms out of `P` in the homotopy and derived categories (Tag 064B), a vanishing theorem (Tag 064D) and a horseshoe lemma for projective resolutions (Tag 064C); none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0648](https://stacks.math.columbia.edu/tag/0648) | `bijective_postcomp_quotient_map` |  |
| [0649](https://stacks.math.columbia.edu/tag/0649) | `CochainComplex.IsKProjective.exists_lift_of_quasiIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/Resolution/ProjectiveResolution/KProjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 6 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
