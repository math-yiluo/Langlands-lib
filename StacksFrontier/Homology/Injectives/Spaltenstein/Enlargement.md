# Functorial injective enlargement by a mapping cocone

Module `StacksFrontier.Homology.Injectives.Spaltenstein.Enlargement`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Grothendieck abelian category `C`, `exists_functorialInjectiveResolution` constructs a `FunctorialInjectiveResolution C`: an endofunctor of `CochainComplex C ℤ` with a natural inclusion `M ⟶ E(M)` that is a monomorphism in every degree, a quasi-isomorphism, and in each degree factors through an injective object included by a monomorphism into `E(M)ⁿ`. The complexes are unbounded.

With `J` the functorial injective embedding of objects and `η : A ⟶ J A` its unit, the intermediate complex has terms `J(Mⁿ) ⊞ J(Mⁿ⁺¹)` and differential `(a, b) ↦ (b, 0)`; the inclusion of `Mⁿ` is `biprod.lift ηₙ (d ≫ ηₙ₊₁)`, a degreewise monomorphism, and the terms are injective. `E(M)` is the mapping cocone of the projection of this intermediate complex onto its cokernel `Q(M)`. The inclusion `M ⟶ E(M)` sits in a degreewise short exact sequence whose third term is the mapping cocone of `𝟙 Q(M)`, which is contractible and so acyclic; this gives the quasi-isomorphism. The intermediate construction does not use additivity of `J`.

`exists_functorial_quasiIso_isKInjective` feeds this datum to `exists_functorial_quasiIso_isKInjective_of_functorialInjectiveResolution` and obtains a `FunctorialKInjectiveResolution C`: a natural degreewise monomorphic quasi-isomorphism into a K-injective complex with injective terms. The one-step enlargement and the final K-injective resolution are distinct.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [079N](https://stacks.math.columbia.edu/tag/079N) | `exists_functorialInjectiveResolution` |  |
| [079P](https://stacks.math.columbia.edu/tag/079P) | `exists_functorial_quasiIso_isKInjective` | existence and functoriality |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 VIII 1.4 | `exists_functorial_quasiIso_isKInjective` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Injectives/Spaltenstein/Enlargement.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
