# Sheaf-hom, the dual sheaf, the evaluation pairing, and invertibility from rank-one dual bases

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `𝒪` be a presheaf of commutative rings on a site `(C, J)` whose underlying presheaf of rings is a sheaf. For sheaves of `𝒪`-modules `F`, `G`, the file packages the internal hom (sections over `U` are the linear maps `F|_U ⟶ G|_U`) as a sheaf of modules `SheafHom(F, G)`, defines the dual `F^∨ = SheafHom(F, 𝒪)` and the evaluation pairing, and shows that a sheaf with rank-one dual bases on a covering family is invertible.

## Main definitions and results

- `evalSection`: evaluation of a section of the internal hom over `U` on a section of `F` over `U`, taken at `Over.mk (𝟙 U)` in the slice site `C/U`; `evalSection_naturality`: it commutes with restriction. The section pairing is linear in both inputs.
- `sheafHom`, `dualSheaf`: the sheaf-hom and the dual as objects of `SheafOfModules`; the sheaf condition is the library's `internalHom_isSheaf`.
- `evalPresheaf`, `evaluationPresheaf`: the pairings `λ ⊗ f ↦ λ(f)` out of the pointwise tensor product. `evaluation`: the pairing `F^∨ ⊗ F ⟶ 𝒪` of sheaves of modules, through the sheafification adjunction.
- `DualBasisOne 𝒪 h𝒪 L U`: sections `e` of `L` and `lam` of `L^∨` over `U` with `lam(e) = 1` and every section of `L|_U` equal to its coordinate times `e`. `DualBasisOne.restrict`: it restricts along any morphism.
- `bijective_evaluationPresheaf_app_of_dualBasisOne`: a rank-one dual basis over `U` makes the pairing bijective on sections over `U`.
- `isLocallyInjective_evaluationPresheaf`, `isLocallySurjective_evaluationPresheaf`, `isIso_sheafify_map_evaluationPresheaf`: with dual bases on a family covering the final object, the pairing is locally bijective, hence an isomorphism after sheafification.
- `isInvertible_of_dualBasisOne`: such an `L` is invertible.

## Proofs

Given a rank-one dual basis over `U`, every element of `L^∨(U) ⊗ L(U)` has the form `μ ⊗ e`; if it evaluates to zero then μ kills the generator and vanishes. Pairing a scalar multiple of the dual coordinate with e gives any prescribed scalar. Invertibility follows from `isInvertible_of_pairing`, using the braiding for the opposite pairing.

## Watch for

- `isInvertible_of_dualBasisOne` is one direction of the characterization of invertible modules as locally free of rank one, with local freeness given as explicit dual-basis data; deriving that data from the library's local-generator data is not done, so the file attributes nothing to Tag 0B8M. The converse, on a ringed space with local stalks, is `Stacks.SheafOfModules.isFiniteLocallyFreeOfRank_one_of_isInvertible` in another file.
- Ring and module universes are both forced to `max u v` for `C : Type u` with `Category.{v} C`.
- `IsInvertible` is the library's notion. The sheafification results need `WEqualsLocallyBijective` and `HasWeakSheafify` for abelian groups, and `evaluation` also `J.HasSheafCompose (forget₂ CommRingCat RingCat)`.
- The library's structure `SheafHom` attached to Tag 01CO, tied to topological spaces, is not used.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FNV](https://stacks.math.columbia.edu/tag/0FNV) | `dualSheaf` | dual_sheaf |
| [0FNY](https://stacks.math.columbia.edu/tag/0FNY) | `dualSheaf` | the dual `SheafHom(ℱ, 𝒪)` whose left-dual property is the content of the tag; the construction is for an arbitrary site, so the ringed-space and the ringed-site tags name the same object |
| [0FNV](https://stacks.math.columbia.edu/tag/0FNV) | `evaluation` | evaluation |
| [0FNY](https://stacks.math.columbia.edu/tag/0FNY) | `evaluation` | the evaluation map `ε : ℱ^∨ ⊗ ℱ ⟶ 𝒪` |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 III 0.6 | `dualSheaf` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 48 declarations of the source file 46 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.evalBilinear`, `Stacks.SheafOfModules.evalBilinear_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
