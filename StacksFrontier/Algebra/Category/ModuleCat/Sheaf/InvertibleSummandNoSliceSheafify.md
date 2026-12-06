# Invertible modules are locally direct summands of finite free modules, without slice hypotheses

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleSummandNoSliceSheafify`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a site `(C,J)`, `Stacks.Sites.W_of_isLocallyBijective` shows that any locally bijective map `f : X ⟶ Y` of presheaves of abelian groups belongs to `J.W`: precomposition with `f` gives a bijection from maps `Y ⟶ N` to maps `X ⟶ N` for every sheaf `N`. Local surjectivity and separatedness give uniqueness. Existence follows by applying the given map to local preimages and gluing; local injectivity ensures compatibility, and separatedness verifies additivity and naturality. The same construction, with linearity checked locally, gives `Stacks.Sites.homEquivOfIsLocallyBijective` for module presheaves.

For the sheaf of rings underlying a commutative ring presheaf `O`, let `L_p` be a module presheaf which is a sheaf, and `ψ : L_p ⊗ N_p ⟶ O` a locally bijective pairing. If finitely many pairs of global sections have pairings which sum to the unit on every object, `Stacks.SheafOfModules.isSplitMono_of_dualBasis'` constructs a split monomorphism into the finite product of copies of the structure sheaf. The component maps are given by pairing against the second sections; the retraction components descend from the first sections through `ψ` using the hom-set bijection. The sum of the component composites is the identity. The theorem `exists_isSplitMono_over'` applies this to a finite sum of pairings equal to the unit over a single object, by restriction to its slice.

With weak abelian-group sheafification and locally bijective weak equivalences on `J`, `Stacks.SheafOfModules.exists_cover_isDirectSummand_finiteFree` gives such a splitting for an invertible module sheaf on a covering family over every object. Invertibility gives a locally bijective pairing. On the covering image sieve of the unit, lift the unit and write each lift as a finite sum of pure tensors. The base sheafification hypotheses supply local injectivity of the universal pairing; no such hypotheses are required on the slices. The target in Lean is a finite product of structure sheaves, and the size may vary across the cover. Rings and modules share one universe `w`; the covering family is indexed by a type in `max u v`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B8N](https://stacks.math.columbia.edu/tag/0B8N) | `exists_cover_isDirectSummand_finiteFree` | (b), invertible_local_summand |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleSummandNoSliceSheafify.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
