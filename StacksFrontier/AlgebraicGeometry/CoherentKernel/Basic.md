# Coherent modules on a locally Noetherian scheme

Module `StacksFrontier.AlgebraicGeometry.CoherentKernel.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module F on a locally Noetherian scheme X, `isFiniteType_kernel` proves that for every open U, finite index type I and map φ : free I ⟶ F.over U on the slice site over U, the kernel of φ is of finite type; no finite-type hypothesis on F is needed. This is the kernel condition of coherence (Tag 01BV), so `isCoherent_of_isQuasicoherent_isFiniteType` gives the implication (2) ⇒ (1) of Tag 01XZ: a quasi-coherent module of finite type on X is coherent.

The affine case is on Spec A with A Noetherian. `freeSectionsIso` identifies the global sections of free I with I →₀ A, and `isQuasicoherent_free` shows that free I is quasi-coherent. For I finite and any module N, `finite_moduleSpecΓ_kernel` shows that the global sections of the kernel of ζ : free I ⟶ N form a finite A-module, since they embed in the Noetherian module I →₀ A. When N is quasi-coherent the kernel is quasi-coherent, hence associated with that finite module, and `exists_finite_generatingSections_kernel_spec` gives it finitely many generating sections.

To reach this case, `affineSlice` reads an affine open contained in U as an object of the slice over U, and `coversTop_affineSlice` shows that these objects cover the slice site. For W over U whose open W.left is affine, `toSpec` restricts to the slice over W.left (`sliceRestrict`, built with `sliceEquiv`), reads the result on the open subscheme W.left and then on Spec Γ(X, W.left). It preserves finite limits, zero morphisms and coproducts (`preservesFiniteLimits_toSpec`, `preservesZeroMorphisms_toSpec`, `preservesColimitsOfShape_toSpec`), and `toSpecUnitIso` and `toSpecObjIso` identify the images of the structure sheaf and of F.over U. `kernelMapFreeIso` then identifies the image of kernel φ with the kernel of the transported map `mapFreeHom`. `exists_finite_generatingSections_overKernel` carries the generating sections back by `generatingSectionsOfMap`, which keeps the index type, and `isFiniteType_of_coversTop` concludes. `restrictEquiv` is restriction along an isomorphism of schemes, as an equivalence.

`coherent_tfae` proves five equivalent conditions on a module F: coherence; quasi-coherence and finite type; finite presentation; `IsFiniteTildeOn F U hU`, that is F on U is associated with a finite Γ(X, U)-module, for every affine open U; and the same on the members of some open cover by affine opens. The implication (2) ⇒ (3) goes through (1); the others, except (2) ⇒ (1), come from other files.

`structureSheaf_isCoherent`, `isCoherent_of_isFiniteLocallyFree` and `isCoherent_of_isInvertible` are theorems on a locally Noetherian scheme, not instances. The second uses `isQuasicoherent_isFiniteType_of_isFiniteLocallyFree`; the third uses that an invertible module on a scheme is finite locally free of rank one. On a ringed site with binary products and the stated sheafification and local-bijectivity hypotheses on the site and its slices, `unitGeneratingSections` generates the structure sheaf by one global section, and the instance `isFiniteType_unit` makes it of finite type.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01XZ](https://stacks.math.columbia.edu/tag/01XZ) | `coherent_tfae` | five equivalent conditions |
| [01XZ](https://stacks.math.columbia.edu/tag/01XZ) | `structureSheaf_isCoherent` | the structure sheaf is coherent |
| [01XZ](https://stacks.math.columbia.edu/tag/01XZ) | `isCoherent_of_isFiniteLocallyFree` | finite locally free modules are coherent |
| [01XZ](https://stacks.math.columbia.edu/tag/01XZ) | `isCoherent_of_isInvertible` | invertible modules are coherent |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentKernel/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 39 declarations of the source file 38 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.CoherentKernel.sliceRestrictUnitIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
