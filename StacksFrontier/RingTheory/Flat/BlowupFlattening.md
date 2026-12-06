# Local freeness of strict transforms on blowup charts

Module `StacksFrontier.RingTheory.Flat.BlowupFlattening`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_fg_ideal_forall_blowup_chart_exists_away_basis` (Tag 0810): let `R → S` be flat and of finite presentation with geometrically integral fibres `p.Fiber S`, let `f ∈ R`, and let `M` be a finite `S`-module such that `M_f` is finitely presented over `S_f` and, for every prime `p` of `R` with `f ∉ p` and `pS` prime, `M_{pS}` is free of rank `r`. Then there is a finitely generated ideal `I` with `V(I) = V(f)` such that for every `a ∈ I`, with `R' = Blowup I a`, `S' = S ⊗[R] R'` and `M'` the quotient of `S' ⊗[S] M` by its `a`-power torsion, every prime `p'` of `R'` has some `g ∈ S'` outside `p'S'` with `M'_g` free of rank `r`.

The proof obtains `Module.Projective R S` from `Algebra.projective_of_geometricallyIntegral_fibres` (Tag 05FT), after identifying the fibre with `S ⊗[R] κ(p)`, and then applies `exists_fg_ideal_forall_blowup_chart_exists_away_basis_of_projective` from `BlowupGeometricallyIntegralFibres`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0810](https://stacks.math.columbia.edu/tag/0810) | `exists_fg_ideal_forall_blowup_chart_exists_away_basis` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/BlowupFlattening.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
