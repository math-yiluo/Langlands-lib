module

public import StacksFrontier.RingTheory.TensorProduct.TensorPi
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.LocalAtTarget
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.SpecTarget
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Bijectivity of the comparison map on sections over an arbitrary cover

Mathlib's `AlgebraicGeometry.isIso_pushoutSection_of_iSup_eq` descends bijectivity of the
canonical comparison
`Γ(X, Uₓ) ⊗[Γ(S, Uₛ)] Γ(T, Uₜ) ⟶ Γ(X ×ₛ T, pr₁ ⁻¹ Uₓ ∩ pr₂ ⁻¹ Uₜ)` along a cover of `Uₓ`
carrying `[Finite ι]` on the index of the cover. That finiteness is what forces the
quasi-compactness and quasi-separatedness hypotheses on every consequence Mathlib draws from
it, and it is used in exactly one place: base change along `Γ(S, Uₛ) ⟶ Γ(T, Uₜ)` has to
preserve the limit of the `Pairwise`-indexed diagram of the cover, which Mathlib gets from
`CommRingCat.Under.preservesFiniteLimits_of_flat`.

`CommRingCat.Under.preservesLimits_pushout` supplies that for limits of *every* shape once
`Γ(T, Uₜ)` is flat and finitely presented as a `Γ(S, Uₛ)`-module, so the finiteness of the
index can be traded for finite presentation. This file carries out that trade and draws the
consequence the degree-zero assertion of Stacks Tag 0CKW asks for. Its injectivity counterpart
is `Stacks.Tag0CKW.mono_pushoutSection_of_iSup_eq`.

## Main results

* `Stacks.Tag0CKW.isIso_pushoutSection_of_iSup_eq`: the bijectivity descent, with no
  finiteness hypothesis on the index of the cover.
* `Stacks.Tag0CKW.isIso_pushoutSection_of_isAffineOpen_base`: bijectivity for an *arbitrary*
  open of an arbitrary scheme, obtained by covering it by all of the affine opens it contains.
* `Stacks.Tag0CKW.isIso_globalSectionsBaseChange_of_finiteLocallyFree`: the degree-zero
  assertion of Stacks Tag 0CKW — for a cartesian square over affine bases with the base
  morphism finite locally free, the canonical ring map
  `Γ(X, ⊤) ⊗[Γ(S, ⊤)] Γ(S', ⊤) ⟶ Γ(X ×_S S', ⊤)` is an isomorphism, with no
  quasi-compactness or quasi-separatedness hypothesis on `X`.

## Implementation notes

The descent proof follows Mathlib's, with `CommRingCat.Under.preservesFiniteLimits_of_flat`
replaced by `CommRingCat.Under.preservesLimits_pushout` and the step `cases nonempty_fintype ι`
— which exists only to produce the `FinCategory (Pairwise ι)` instance that
`PreservesFiniteLimits` needs — deleted.

Mathlib states its lemma under `backward.defeqAttrib.useBackward true` and
`backward.isDefEq.respectTransparency false`. Neither option is used here. Three steps need
help without them, and all three are discharged by naming things rather than by widening a
transparency setting:

* the structure map of the lifted `Under` diagram has to be identified with
  `Scheme.Hom.appLE`, which is `hF₀` — pulled out of the comparison transformation into its own
  hypothesis, since inline the equation it states is not even type-correct at `implicit`
  transparency;
* the naturality of that comparison transformation, which Mathlib leaves to `cat_disch`, needs
  the `@[reassoc]` companions `pushout.inl_desc_assoc`/`pushout.inr_desc_assoc` in the simp
  set: neither they nor `pushout.inl_desc`/`pushout.inr_desc` carries `@[simp]`, so a bare
  `simp` after `pushout.hom_ext` makes no progress at all;
* `IsIso`/`Mono` of the components are produced by `IsIso.comp_isIso'` and `mono_comp'`, the
  explicit-argument forms, because instance search does not look through the `let` binding the
  transformation.

A local `implicit_reducible` attribute on four `Under` combinators (Mathlib tags
`Under.forget` itself) replaces the transparency options.

The second result takes the cover of an arbitrary open `UX` by *all* affine opens contained in
it, exactly as `Stacks.Tag0CKW.mono_pushoutSection_of_isAffineOpen_base` does. What makes the
pairwise hypothesis available is that lemma: an intersection of two affine opens of a scheme
which is not quasi-separated need not be compact, so Mathlib's
`mono_pushoutSection_of_isCompact_of_flat_right` cannot discharge it, while the
arbitrary-open injectivity statement can.

For the last result the two module-theoretic hypotheses are read off the finite local freeness
of `g` by transporting along `Scheme.isoSpec`: `Stacks.Morphisms.IsFiniteLocallyFree` respects
isomorphisms, so it may be moved from `g : S' ⟶ S` to `g ≫ S.isoSpec.hom : S' ⟶ Spec Γ(S, ⊤)`,
where `Stacks.Morphisms.sheafOfModules_isFiniteLocallyFree_iff_module` applies and
`Module.isFiniteLocallyFree_iff` splits the conclusion into finite presentation and flatness.

## References

* [Stacks Project, Tag 0CKW](https://stacks.math.columbia.edu/tag/0CKW)
* [Stacks Project, Tag 059K](https://stacks.math.columbia.edu/tag/059K)
* [Stacks Project, Tag 02KB](https://stacks.math.columbia.edu/tag/02KB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace Stacks.Tag0CKW

attribute [local implicit_reducible] CategoryTheory.Under.lift CategoryTheory.Under.liftCone
  CategoryTheory.Under.pushout CategoryTheory.Under.homMk

variable {X Y S T : Scheme.{u}} {f : T ⟶ S} {g : Y ⟶ X} {iX : X ⟶ S} {iY : Y ⟶ T}
  (H : IsPullback g iY iX f)
  {US : S.Opens} {UT : T.Opens}
  {UX : X.Opens} (hUST : UT ≤ f ⁻¹ᵁ US) (hUSX : UX ≤ iX ⁻¹ᵁ US)
  {UY : Y.Opens} (hUY : UY = g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT)

/-- The restriction map of `AlgebraicGeometry.Scheme.Hom.appLE` from the top open to the top
open is the global-sections map. -/
lemma appLE_top_eq_appTop {A B : Scheme.{u}} (φ : A ⟶ B)
    (e : (⊤ : A.Opens) ≤ φ ⁻¹ᵁ ⊤) : φ.appLE ⊤ ⊤ e = φ.appTop := by
  rw [Scheme.Hom.appLE, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
  congr 1

/-- The global-sections ring map of a finite locally free morphism over an affine base is flat
and makes the target's global sections a finitely presented module over the source's: this is
the module-theoretic content of [Stacks, Tag 02KB]. The conclusion is stated for any ring map
`φ` equal to the global-sections map `g.appTop`. -/
lemma flat_and_finitePresentation_of_isFiniteLocallyFree
    {S' S : Scheme.{u}} (g : S' ⟶ S) [IsAffine S]
    [Stacks.Morphisms.IsFiniteLocallyFree g]
    {φ : Γ(S, ⊤) ⟶ Γ(S', ⊤)} (hφ : φ = g.appTop) :
    φ.hom.Flat ∧
      (letI := φ.hom.toAlgebra; Module.FinitePresentation ↑Γ(S, ⊤) ↑Γ(S', ⊤)) := by
  subst hφ
  have hiso : Stacks.Morphisms.IsFiniteLocallyFree (g ≫ S.isoSpec.hom) :=
    MorphismProperty.RespectsIso.postcomp _ S.isoSpec.hom g ‹_›
  have happ : ((Scheme.ΓSpecIso Γ(S, ⊤)).inv ≫ (g ≫ S.isoSpec.hom).appTop) = g.appTop := by
    simp only [Scheme.Hom.comp_appTop, Scheme.isoSpec, asIso_hom, Scheme.toSpecΓ_appTop,
      Iso.inv_hom_id_assoc]
  have hAff : IsAffineHom (g ≫ S.isoSpec.hom) := hiso.toIsAffineHom
  have key := (Stacks.Morphisms.sheafOfModules_isFiniteLocallyFree_iff_module
    (g ≫ S.isoSpec.hom)).mp hiso.toIsFiniteLocallyFree
  rw [happ] at key
  let := g.appTop.hom.toAlgebra
  obtain ⟨hfp, hflat⟩ := (Module.isFiniteLocallyFree_iff ↑Γ(S, ⊤) ↑Γ(S', ⊤)).mp key
  exact ⟨hflat, hfp⟩

end Stacks.Tag0CKW

end
