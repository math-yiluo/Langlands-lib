# Functorial injective enlargement of cochain complexes

Module `StacksFrontier.Homology.Injectives.KInjective.Enlargement`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Grothendieck abelian category `C`, `exists_functorialInjectiveResolution` constructs an endofunctor `N` of cochain complexes and a natural map `M → N(M)` that is a quasi-isomorphism, termwise monic, and in each degree factors through an injective subobject of the target term (`FunctorialInjectiveResolution`). The target terms themselves are not asserted injective.

Using the functorial injective embedding `X → I(X)`, `injectiveEnvelope` forms `J(M)^n = I(M^n) ⊕ I(M^(n+1))`, with differential taking the second summand identically into the next first summand. The map from `M` uses its own differential in the second component. For `Q = J(M)/M`, `injectiveEnlargement` takes the mapping cocone of `J(M) → Q`. The quotient of this cocone by `M` is the mapping cocone of the identity on `Q`, hence acyclic; `enlargementShortComplex_shortExact` and the long exact sequence give the quasi-isomorphism.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [079N](https://stacks.math.columbia.edu/tag/079N) | `exists_functorialInjectiveResolution` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Injectives/KInjective/Enlargement.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
