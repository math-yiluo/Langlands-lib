module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Coherent
public import StacksFrontier.AlgebraicGeometry.CoherentFinite.Basic
public import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic
public import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Local
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentLocal
public import StacksFrontier.AlgebraicGeometry.Modules.TildeFiniteness
public import StacksFrontier.Topology.Sheaves.Modules.FiniteType

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Restriction of modules to opens: the dictionary, and locality of finite type

Let `X` be a scheme and `M` an `𝒪_X`-module. Restricting `M` to an open `Z` and then to the
part of `Z` lying over a smaller open `W` gives the same module as restricting `M` to `W`
directly — but on a *different* scheme, the open subscheme `Z.ι ⁻¹ᵁ W` of `Z` rather than `W`
itself. This file records the isomorphism between the two schemes and the resulting natural
isomorphism of restriction functors, and uses them to move `SheafOfModules.IsFiniteType` and
`SheafOfModules.IsQuasicoherent` between the two readings.

With that dictionary in place, finite type is shown to be local on a scheme for quasi-coherent
modules, which is the finite type counterpart of
`Stacks.Modules.isQuasicoherent_of_restrict`. The route is through affine charts: on an affine
open a quasi-coherent module of finite type is the `tilde` of a finite module, which is the
hypothesis of
`Stacks.AlgebraicGeometry.CoherentTFAE.isFiniteType_of_cover_isFiniteTildeOn`. Going through
generating sections instead is not possible from `IsFiniteType` alone, which provides local
generators on an unspecified refinement rather than global ones.

The two statements are then specialized to a cover by two opens, the shape in which the gluing
step of [Stacks, Tag 01PF] consumes them.

## Main results

* `AlgebraicGeometry.isFiniteType_restrict`: restriction along an open immersion preserves
  finite type.
* `AlgebraicGeometry.preimageIsoOfLeOpensRange`: for an open immersion `f` and an open `W`
  inside its image, `f ⁻¹ᵁ W` is isomorphic to `W`.
* `AlgebraicGeometry.restrictFunctorPreimageIso`: the two readings of "restrict to `W`" agree.
* `AlgebraicGeometry.isCompact_preimage_of_le_opensRange`: and they agree topologically.
* `AlgebraicGeometry.isFiniteType_restrict_of_le`,
  `AlgebraicGeometry.isFiniteType_restrict_preimage_of_le`,
  `AlgebraicGeometry.isQuasicoherent_restrict_preimage_of_le`: the resulting transports.
* `AlgebraicGeometry.finite_specModule_of_isFiniteType`: on an affine open, a quasi-coherent
  module of finite type has a finite module of sections. This is [Stacks, Tag 01PB] for an
  affine open of an arbitrary scheme.
* `AlgebraicGeometry.isFiniteType_of_restrict_of_isQuasicoherent`: **finite type is local on a
  scheme** for a quasi-coherent module.
* `AlgebraicGeometry.isQuasicoherent_restrict_sup` and
  `AlgebraicGeometry.isFiniteType_restrict_sup`: the two-open case.
* `AlgebraicGeometry.isFiniteType_of_iSup_eq_top` and
  `AlgebraicGeometry.isQuasicoherent_of_iSup_eq_top`: the same two localities stated for a family
  of opens covering `⊤`, which is the shape the consumers of this file use. The finite type one
  is assembled from the local generators of each restriction instead of from affine charts, so it
  needs no quasi-coherence hypothesis; `AlgebraicGeometry.generatingSectionsRestrictImage` and
  `AlgebraicGeometry.restrictTopRestrictIso` are the two transports it rests on.
* `AlgebraicGeometry.isFiniteType_restrict_top_iff`: the restriction of `M` to `⊤` is of finite
  type exactly when `M` is.

## Implementation notes

`AlgebraicGeometry.Scheme.Modules` is a non-reducible definition wrapping `SheafOfModules`, and
instance synthesis works only up to reducible transparency, so a hypothesis about
`(F ⋙ G).obj M` is not found when the goal mentions `(G.obj (F.obj M))` and conversely. Every
such step below is therefore a named `have` whose statement is spelled the way the next lemma
wants it; the casts are definitional and the `have`s carry no proof obligation.

## References

* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

@[expose] public section

open CategoryTheory Limits SheafOfModules TopologicalSpace

universe u w

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-! ### Restriction along an open immersion -/

/-- **Restriction along an open immersion preserves finite type.** Restriction is isomorphic to
the pullback functor, and pullback preserves finite type on any ringed space. -/
theorem isFiniteType_restrict (f : Y ⟶ X) [IsOpenImmersion f] (M : X.Modules)
    [M.IsFiniteType] : (M.restrict f).IsFiniteType :=
  have h : ((Scheme.Modules.pullback f).obj M).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType f.toLRSHom.toShHom M
  have : ((Scheme.Modules.pullback f).obj M).IsFiniteType := h
  Stacks.SheafOfModules.isFiniteType_of_iso.{u}
    ((Scheme.Modules.restrictFunctorIsoPullback f).app M).symm

/-! ### An open inside the image of an open immersion -/

/-! ### Transport along an isomorphism of schemes -/

/-! ### Passing between two opens, one inside the other -/

/-! ### Finite type is local on a scheme -/

/-! ### The two-open case -/

/-! ### Locality on a family of opens covering the whole scheme -/

/-- **Generating sections of `(M|_U)|_W`, for `W` an open of the open subscheme `U`, give
generating sections of `M|_{U.ι ''ᵁ W}`.** The two restrictions differ by the isomorphism
`AlgebraicGeometry.Scheme.Hom.isoImage` between `W` and its image in `X`; this is the
generating-sections analogue of `Stacks.Modules.presentationRestrictImage`. -/
noncomputable def generatingSectionsRestrictImage {M : X.Modules} (U : X.Opens)
    (W : U.toScheme.Opens) (σ : ((M.restrict U.ι).restrict W.ι).GeneratingSections) :
    (M.restrict (U.ι ''ᵁ W).ι).GeneratingSections :=
  let e := U.ι.isoImage W
  let iso₁ : Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.restrictFunctor W.ι ≅
      Scheme.Modules.restrictFunctor (U.ι ''ᵁ W).ι ⋙ Scheme.Modules.restrictFunctor e.hom :=
    (Scheme.Modules.restrictFunctorComp W.ι U.ι).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr (Scheme.Hom.isoImage_hom_ι U.ι W)).symm ≪≫
      Scheme.Modules.restrictFunctorComp e.hom (U.ι ''ᵁ W).ι
  let iso₂ : Scheme.Modules.restrictFunctor e.hom ⋙
      Scheme.Modules.restrictFunctor e.inv ≅ 𝟭 _ :=
    (Scheme.Modules.restrictFunctorComp e.inv e.hom).symm ≪≫
      Scheme.Modules.restrictFunctorCongr e.inv_hom_id ≪≫ Scheme.Modules.restrictFunctorId
  GeneratingSections.equivOfIso (iso₂.app (M.restrict (U.ι ''ᵁ W).ι))
    (Stacks.AlgebraicGeometry.CoherentTFAE.generatingSectionsRestrict e.inv
      (GeneratingSections.equivOfIso (iso₁.app M) σ))

/-- The index type of `generatingSectionsRestrictImage U W σ` is that of `σ`. -/
@[simp]
theorem generatingSectionsRestrictImage_I {M : X.Modules} (U : X.Opens) (W : U.toScheme.Opens)
    (σ : ((M.restrict U.ι).restrict W.ι).GeneratingSections) :
    (generatingSectionsRestrictImage U W σ).I = σ.I :=
  rfl

/-- **Finite type is local on an open cover**, for a cover indexed in the universe of the
scheme. -/
private theorem isFiniteType_of_iSup_eq_top_aux (M : X.Modules) {I : Type u} (W : I → X.Opens)
    (hW : ⨆ i, W i = ⊤) (h : ∀ i, (M.restrict (W i).ι).IsFiniteType) : M.IsFiniteType := by
  choose D hD using fun i ↦ (h i).exists_localGeneratorsData
  have hcov (i : I) : ⨆ k, (D i).X k = ⊤ :=
    (Opens.coversTop_iff (T := (W i).toScheme.carrier) (D i).X).mp (D i).coversTop
  have key (i : I) : ⨆ k, (W i).ι ''ᵁ (D i).X k = W i :=
    (Scheme.Hom.image_iSup (W i).ι (D i).X).symm.trans <| by
      rw [hcov i]; exact (W i).ι_image_top
  have hcover : ⨆ j : Σ i, (D i).I, (W j.1).ι ''ᵁ (D j.1).X j.2 = ⊤ := by
    rw [iSup_sigma]
    exact (iSup_congr key).trans hW
  refine Stacks.AlgebraicGeometry.CoherentTFAE.isFiniteType_of_restrict_generatingSections M
    (I := Σ i, (D i).I) (fun j ↦ (W j.1).ι ''ᵁ (D j.1).X j.2) hcover
    (fun j ↦ generatingSectionsRestrictImage (W j.1) ((D j.1).X j.2)
      (Stacks.AlgebraicGeometry.CoherentFinite.generatingSectionsOfOver ((D j.1).X j.2)
        (M.restrict (W j.1).ι) ((D j.1).generators j.2)))
    fun j ↦ ((hD j.1).isFiniteType j.2).finite

/-- **Finite type is local on an open cover.** If `X` is covered by opens `W i` such that every
restriction `M|_{W i}` is of finite type, then `M` is of finite type.

Unlike `AlgebraicGeometry.isFiniteType_of_restrict_of_isQuasicoherent` this takes no
quasi-coherence hypothesis: the
generators are assembled from the local generators the hypothesis already provides, moved first
to the open subscheme and then to its image in `X`. -/
theorem isFiniteType_of_iSup_eq_top (M : X.Modules) {I : Type*} (W : I → X.Opens)
    (hW : ⨆ i, W i = ⊤) (h : ∀ i, (M.restrict (W i).ι).IsFiniteType) : M.IsFiniteType := by
  refine isFiniteType_of_iSup_eq_top_aux M (I := (Set.range W : Set X.Opens))
    (fun V ↦ (V : X.Opens)) ?_ ?_
  · rw [← hW]; exact (sSup_eq_iSup' (Set.range W)).symm
  · rintro ⟨V, i, rfl⟩
    exact h i

/-- **Quasi-coherence is local on an open cover.** If `X` is covered by opens `W i` such that
every restriction `M|_{W i}` is quasi-coherent, then `M` is quasi-coherent. -/
theorem isQuasicoherent_of_iSup_eq_top (M : X.Modules) {I : Type*} (W : I → X.Opens)
    (hW : ⨆ i, W i = ⊤) (h : ∀ i, (M.restrict (W i).ι).IsQuasicoherent) : M.IsQuasicoherent :=
  Stacks.Modules.isQuasicoherent_of_restrict M W hW h

/-! ### Restriction to the top open -/

/-- **Restricting to `⊤` and back is the identity.** The open immersion `(⊤ : X.Opens).ι` is the
isomorphism `AlgebraicGeometry.Scheme.topIso`, so restricting along it and along its inverse
returns `M`. -/
noncomputable def restrictTopRestrictIso (M : X.Modules) :
    (M.restrict (⊤ : X.Opens).ι).restrict X.topIso.inv ≅ M :=
  Stacks.AlgebraicGeometry.CoherentTFAE.restrictIsoSelf X.topIso.symm M

/-- **The restriction of `M` to `⊤` is of finite type exactly when `M` is.** -/
theorem isFiniteType_restrict_top_iff (M : X.Modules) :
    (M.restrict (⊤ : X.Opens).ι).IsFiniteType ↔ M.IsFiniteType := by
  refine ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
  · have := hM
    have := isFiniteType_restrict X.topIso.inv (M.restrict (⊤ : X.Opens).ι)
    exact Stacks.SheafOfModules.isFiniteType_of_iso.{u} (restrictTopRestrictIso M)
  · have := hM
    exact isFiniteType_restrict (⊤ : X.Opens).ι M

end AlgebraicGeometry

end
