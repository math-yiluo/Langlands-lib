# Universal injectivity of a free map after localizing on the base

Module `StacksFrontier.AlgebraicGeometry.Flatness.FinitelyPresented.FreeMapSpreadingOut`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Ideal.isPrime_map_of_geometricallyIntegral`: for R → S flat with geometrically integral fibres (R and S in one universe u) and a prime r of R, the extension rS is prime. It is the kernel of S → S ⊗[R] κ(r), whose target is a domain.

`Module.universallyInjective_localizedMap_of_flat_localizedModule` (Tag 05IA, the implication (1) ⟹ (3)): let R → S be flat, of finite presentation, with geometrically integral fibres, let q be a prime of S over r = q ∩ R, and let N be a finite S-module that is also an R-module compatibly. Let `alpha : (Fin n → S) →ₗ[S] N` become injective after tensoring with the residue field of the prime rS. If the localization N_q is flat over R, then the localization of `alpha` at the complement of r, `LocalizedModule.map r.primeCompl alpha` as a map of R-modules, stays injective after tensoring with every R-module Q in the universe `max u w`, where w is the universe of N.

The proof: S is projective over R because its fibres are geometrically integral, so S_r^n is projective over R_r, and N_q is flat over R_r. The map S_r^n → N_q induced by `alpha` is injective modulo the maximal ideal of R_r: the private lemma `mapQ_aux` checks this through N_q → κ(rS) ⊗ N, using rS ⊆ q and the injectivity of `alpha` over κ(rS). The criterion for a map from a projective to a flat module over a local ring then makes S_r^n → N_q universally injective, and it factors through the localized `alpha` followed by N_r → N_q.

`Ideal.stacks_mem_map_smul_top_iff` compares membership in I·M and in the extension of I times M for an R-algebra R' acting on M, and the instance `isScalarTower_localizationAtPrime_under` lets R_{q ∩ R} act on N_q compatibly with R.

The six-way equivalence of conditions and the spreading out to a basic open, announced in the module docstring, are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05IA](https://stacks.math.columbia.edu/tag/05IA) | `Module.universallyInjective_localizedMap_of_flat_localizedModule` | the implication (1) ⟹ (3), the universal injectivity of `α_𝔯` over `R_𝔯` |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/FinitelyPresented/FreeMapSpreadingOut.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 42 declarations of the source file 5 are kept. The 37 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `Ideal.mem_map_smul_top_iff` is `Ideal.stacks_mem_map_smul_top_iff` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
