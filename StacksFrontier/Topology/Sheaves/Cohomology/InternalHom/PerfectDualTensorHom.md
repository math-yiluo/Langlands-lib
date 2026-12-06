# The map M ⊗^L K^∨ → RSheafHom(K, M) for a perfect K

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.PerfectDualTensorHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space with a sheaf of commutative rings 𝒪_X (`Rc`). `isIso_derivedTensorDualToSheafHom_of_isPerfect` (the third assertion of Tag 08DQ) proves: if K in D(𝒪_X) is perfect, then for every M in D(𝒪_X) the canonical map of Tag 08I1

Φ : M ⊗^L K^∨ → RSheafHom(K, M), with K^∨ = RSheafHom(K, 𝒪_X)

(`derivedTensorDualToSheafHom Rc K M`) is an isomorphism. Nothing is assumed of M.

Perfectness is `(ringedSite Rc).IsPerfect K`, the site-level notion of Tag 08G5 on the site of opens: a complex representing K and a covering on whose members its restriction to the slice site receives a quasi-isomorphism from a strictly perfect complex. It is not the ringed-space notion of Tag 08CM, which restricts to open subspaces.

The theorem is `RingedSite.isIso_derivedTensorDualToSheafHom_of_isPerfect` applied to the site of opens and the canonical derived tensor product. As the module docstring outlines, the ringed-site proof writes Φ as the composition morphism at intermediate object 𝒪_X, reduces its invertibility to a quasi-isomorphism of complexes at chosen models, which is local, and settles it over the members of the covering, where K has a strictly perfect model.

## Watch for

The statement carries instance hypotheses: sheafification and `WEqualsLocallyBijective` for abelian sheaves on the opens of X, the same and `HasWeakSheafify` on every slice over an open V, additivity of the tensor product of 𝒪_X-modules in each variable, and existence of total tensor complexes. The module docstring states that all of them hold for every X and `Rc`. Everything is in one universe u. Perfectness is required of the dualized variable: the docstring notes that K ⊗^L M^∨ → RSheafHom(M, K) for perfect K and arbitrary M is false in general.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08DQ](https://stacks.math.columbia.edu/tag/08DQ) | `isIso_derivedTensorDualToSheafHom_of_isPerfect` | the third assertion: the canonical map `M ⊗^L K^∨ ⟶ RSheafHom(K, M)` of Stacks 08I1 is an isomorphism for a perfect `K` |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 7.7 | `isIso_derivedTensorDualToSheafHom_of_isPerfect` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/PerfectDualTensorHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
