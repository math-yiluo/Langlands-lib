# Local images and contraction maps for module presheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleLocalSummand`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Local images

For a sheaf of rings R, a presheaf of R-modules K, and a sheaf of R-modules A, let ψ : K ⟶ A.val. In `Stacks.SheafOfModules`, the sieve `imgSieve` of a section s of A consists of the arrows along which s restricts into the image of ψ. It pulls back compatibly with restriction (`imgSieve_pullback`). The subsheaf `localImage` of A takes the sections for which this sieve covers; the topology axioms give stability under restriction and locality, while intersecting covering sieves gives closure under addition. The map `toLocalImage` factors ψ through this subsheaf (`toLocalImage_ι`).

The theorem `isLocallySurjective_of_universal` assumes precomposition with ψ gives a bijection from maps A ⟶ S of sheaves of modules to maps K ⟶ S.val for every S. Applying this bijection to the local image gives a right inverse to its inclusion in A, so every section is locally in the image of ψ. No sheafification instance is assumed. Throughout, ring and module sections share one universe, independent of the site's.

## Pairing maps

For presheaves Lp and Np of modules over a presheaf of commutative rings, and a pairing ψ : Lp ⊗ Np ⟶ 𝒪, `coev` tensors by a global section t of Np, `contract` pairs against a global section s of Lp, and `proj` applies this contraction to the second tensor factor. The lemma `coev_proj_app` computes the composite on sections as multiplication by ψ(s ⊗ t), using the evaluation-on-1 formula for a map from the unit (`unitHomEquiv_symm_app_one`) and the formula z ↦ ψ(s ⊗ z) for `contract` (`contract_app`). The functor `sliceFunctor` restricts module presheaves along the forgetful functor from a slice site. These are presheaf tensor constructions; the splitting theorem announced by the module docstring is not proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleLocalSummand.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 13 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.coev_app`, `Stacks.SheafOfModules.imgSieve_eq`, `Stacks.SheafOfModules.isSplitMono_of_dualBasis`, `Stacks.SheafOfModules.over_val`, `Stacks.SheafOfModules.sliceFunctor_unit`, `Stacks.SheafOfModules.structureRingPresheaf_comp_forget`, `Stacks.SheafOfModules.structureSheaf_comp_forget`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
