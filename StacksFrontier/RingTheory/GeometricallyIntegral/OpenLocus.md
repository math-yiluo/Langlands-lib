# From constructible fibre loci to projectivity

Module `StacksFrontier.RingTheory.GeometricallyIntegral.OpenLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an `A`-algebra `C`, `Algebra.geometricallyReducedFibreLocus A C` (resp. `Algebra.geometricallyIrreducibleFibreLocus A C`) is the set of primes `p` of `A` such that `C ⊗[A] K` is reduced (resp. has irreducible spectrum) for every field `K` over `A` with `ker (A → K) = p`.

## Main results

- `Algebra.geometricallyIntegralFibreLocus_eq_inter`: the geometrically integral fibre locus is the intersection of these two, because a ring is a domain exactly when it is reduced with irreducible spectrum; so `Algebra.isConstructible_geometricallyIntegralFibreLocus` gives its constructibility from theirs.
- `Algebra.FiniteTypeSystem.exists_geometricallyIntegral_stage_of_isConstructible`: let `A → B` be the base change of `R₀ → S₀` with `R₀ ⊆ A` a subring, and suppose `Spec B ⟶ Spec A` is geometrically integral. If the geometrically integral fibre locus of the stage `S_λ` over `R_λ` is constructible, then `Spec S_μ ⟶ Spec R_μ` is geometrically integral for some `μ ≥ λ`. The locus contains the image of `Spec A`, so the limit lemma `Algebra.FiniteTypeSystem.exists_range_comap_baseMap_subset` applies.
- `Algebra.projective_of_flat_of_geometricallyIntegral_of_isConstructible`: assume that the geometrically integral fibre locus of every flat finite-type algebra over a Noetherian ring is constructible. If `R → S` is flat, of finite presentation and `Spec S ⟶ Spec R` is geometrically integral, then `S` is a projective `R`-module. The proof writes `R → S` as a base change from a subring of finite type over `ℤ`, reaches a flat stage, moves to a geometrically integral stage by the previous result, applies the Noetherian case `Module.Flat.projective_of_finiteType_of_geometricallyIntegral_fibres` there and base changes back.
- `Algebra.projective_of_geometricallyIntegral_fibres_of_isConstructible`: the same, with the fibre hypothesis written as geometric integrality of `S ⊗[R] κ(p)` over `κ(p)` for every prime `p`.

## Watch for

The two projectivity results take the constructibility of the locus as a hypothesis. The module docstring also announces `Algebra.projective_of_flat_of_geometricallyIntegral_of_isOpen`, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyIntegral/OpenLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Algebra.projective_of_flat_of_geometricallyIntegral_of_isOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
