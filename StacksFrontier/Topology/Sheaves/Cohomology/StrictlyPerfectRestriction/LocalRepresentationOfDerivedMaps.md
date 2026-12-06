# Local representation of a derived morphism out of a strictly perfect complex

Module `StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfectRestriction.LocalRepresentationOfDerivedMaps`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space with all universes equal, with derived categories of modules on X and on every open subspace X|_U (`HasDerivedCategory` instances). Write E|_U for the degreewise restriction of a complex by `restrictModules X U`.

`exists_local_complex_map` (the surjectivity half of Tag 08C9): let E be a strictly perfect complex of 𝒪_X-modules, F any complex, and α : E → F a morphism in D(𝒪_X). Then every point x has an open neighbourhood U and a morphism of complexes β : E|_U → F|_U such that the restriction of α to D(𝒪_U), composed with the canonical comparison isomorphisms between restricting a complex and restricting its image in the derived category, is the image of β. The conclusion also packages the additivity and exactness of restriction to U; these always hold, as the two lemmas below show.

`restrictModules_preservesFiniteColimits` holds because restriction is a left adjoint, and `restrictModules_preservesFiniteLimits` because limits of sheaves of modules are computed on sections, a section of the restriction over an open V being a section of the module over the image of V.

The proof writes α as a left fraction Q(γ) ≫ Q(f)⁻¹ with f a quasi-isomorphism. Tag 08C8, applied with a lower bound of E, gives over a neighbourhood of x a morphism β with β ≫ f|_U homotopic to γ|_U, restriction being to the slice sheaf of rings, which `overFunctorIsoRestrictModules` identifies with `restrictModules`. Homotopic maps become equal in the derived category, and f|_U is again a quasi-isomorphism because restriction is exact, so it can be cancelled. The two formal steps are proved for abstract abelian categories in private lemmas.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 5 IIIB 5.7 | `exists_local_complex_map` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/StrictlyPerfectRestriction/LocalRepresentationOfDerivedMaps.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
