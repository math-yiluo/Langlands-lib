# Functorial K-injective resolutions

Module `StacksFrontier.Homology.Injectives.KInjective.FunctorialResolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a Grothendieck abelian category, `exists_functorial_quasiIso_isKInjective` gives an endofunctor `T` on unbounded cochain complexes and a natural transformation `𝟭 → T` whose components are quasi-isomorphisms and monomorphisms in every degree, with `T(M)` termwise injective and K-injective. `kInjectiveResolutionFunctor` and `kInjectiveResolutionInclusion` select this functor and natural map. The individual injectivity, K-injectivity, and quasi-isomorphism declarations refer to this chosen pair. `exists_quasiIso_isKInjective_of_isGrothendieckAbelian` is the plain existence of a quasi-isomorphism `K → I` with `I` K-injective. The termwise monomorphism property is a field of `FunctorialKInjectiveResolution` but, unlike what the module docstring says, has no separate instance for the chosen pair.

Take a set of representatives of the bounded-above acyclic complexes with the uniform term size bound. At each successor stage, the construction attaches mapping cones of identities along maps from these test complexes, making those maps null-homotopic at the next step, and then applies functorial injective enlargement. Iterate to a large regular cardinal; the size and presentability bounds make maps from the tests factor through earlier stages and ensure the resulting terms are injective. Exact filtered colimits preserve the monomorphism and quasi-isomorphism properties at limit steps, and the bounded test criterion gives K-injectivity.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [079P](https://stacks.math.columbia.edu/tag/079P) | `exists_functorial_quasiIso_isKInjective` | existence and functoriality |
| [079P](https://stacks.math.columbia.edu/tag/079P) | `kInjectiveResolutionInclusion_quasiIso` | quasi-isomorphism |
| [079P](https://stacks.math.columbia.edu/tag/079P) | `kInjectiveResolutionFunctor_obj_X_injective` | injective terms |
| [079P](https://stacks.math.columbia.edu/tag/079P) | `kInjectiveResolutionFunctor_obj_isKInjective` | K-injective target |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Injectives/KInjective/FunctorialResolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 70 declarations of the source file 69 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Injectives.kInjectiveResolutionInclusion_f_mono`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
