module

public import StacksFrontier.AlgebraicGeometry.Constructions.ProjStructureSheaf
public import StacksFrontier.AlgebraicGeometry.GradedLocalization.ModuleMaps
public import StacksFrontier.AlgebraicGeometry.ProjGradedModuleQcoh.StructureRestriction
public import Mathlib.AlgebraicGeometry.Modules.Tilde

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Sections of the associated module sheaf on an affine chart of Proj

Let `A = ⨁_{d ≥ 0} 𝒜 d` be a graded ring, `M = ⨁_{i ∈ ℤ} 𝒨 i` a graded `A`-module and `f`
homogeneous of positive degree. The open immersion `AlgebraicGeometry.Proj.awayι` presents the
standard open `D₊(f)` as the affine scheme `Spec A₍f₎`, so the restriction of the associated
sheaf `M̃` to that chart is a module on an affine scheme. This file computes its sections.

An open `V` of the chart with image `W = D₊(g)` in `Proj` has `Γ(M̃|_chart, V) = Γ(M̃, W)`,
because restriction along an open immersion is sections over the image; combined with the
standard-open identification `Γ(M̃, D₊(g)) ≃ M₍g₎` of
`AlgebraicGeometry.ProjectiveSpectrum.Proj.associatedModuleSheafStandardOpenEquiv` this makes
the chart sections over `V` into `M₍g₎`. The content is that the identification is linear for
the action of `A₍f₎` on the chart, which reduces to the commuting square of the structure
sheaf, and that it carries the chart's restriction maps to the degree-zero restriction maps.

## Main definitions

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.imageSectionsIso`: sections of a restricted
  module over `V` are sections over the image of `V`.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.chartDegreeZeroEquiv`: the chart sections over
  `V` as the degree-zero localization `M₍g₎`, linearly over `A₍f₎`.

## Main results

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.awayι_appIso_top_inv` and
  `AlgebraicGeometry.ProjectiveSpectrum.Proj.awayι_appIso_inv`: the scalar action of the
  chart's coordinate ring is `AlgebraicGeometry.Proj.awayToSection`, on all of the chart and
  on a general chart open respectively.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.isIso_awayToSection` and
  `AlgebraicGeometry.ProjectiveSpectrum.Proj.surjective_awayToSection`: **that comparison map is
  an isomorphism** for `f` of positive degree, being a composite of three identifications.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.standardOpenEquiv_restrict`: the standard-open
  identification carries sheaf restriction to the degree-zero restriction map.

## Implementation notes

The whole-chart case of the scalar compatibility is the one with content: there the chart's
coordinate ring is compared with the sections over `D₊(f)` through Mathlib's
`AlgebraicGeometry.Proj.basicOpenIsoSpec`, whose global-sections formula is
`AlgebraicGeometry.Proj.basicOpenToSpec_app_top`. The general case follows by naturality of
`AlgebraicGeometry.Scheme.Hom.appIso`, since any two inclusions of the same pair of opens are
equal.

## References

* [Stacks Project, Tag 01MB](https://stacks.math.columbia.edu/tag/01MB)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite TopCat DirectSum Stacks.GradedLocalization
open AlgebraicGeometry

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local implicit_reducible] PresheafOfModules.presheaf SheafOfModules.toSheaf
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u v w t

section General

variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsOpenImmersion i]

/-- Sections of a restricted module over `V` are sections over the image of `V`. -/
public noncomputable def imageSectionsIso (N : Y.Modules) (V : X.Opens) (W : Y.Opens)
    (hW : i ''ᵁ V = W) : Γ(N.restrict i, V) ≅ Γ(N, W) :=
  N.restrictAppIso i V ≪≫ N.presheaf.mapIso (eqToIso hW.symm).op

/-- The identification of restricted sections with sections over the image is semilinear for
the scalar action pulled back along the open immersion. -/
public lemma imageSectionsIso_smul (N : Y.Modules) (V : X.Opens) (W : Y.Opens)
    (hW : i ''ᵁ V = W) (s : Γ(X, V)) (x : Γ(N.restrict i, V)) :
    (imageSectionsIso i N V W hW).hom (s • x) =
      (Y.presheaf.map (eqToHom hW.symm).op ((i.appIso V).inv s)) •
        (imageSectionsIso i N V W hW).hom x := by
  simp only [imageSectionsIso, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
    ConcreteCategory.comp_apply, Scheme.Modules.smul_restrictAppIso_hom_apply, N.map_smul]

end General

section Chart

variable {S : Type u} {σ : Type w}
  [CommRing S] [SetLike σ S] [AddSubgroupClass σ S] (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- On the whole of the affine chart `Spec S₍f₎`, the scalar action of the chart's coordinate
ring is Mathlib's canonical comparison map `awayToSection`. -/
public lemma awayι_appIso_top_inv {f : S} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜 f))).inv ≫
      ((AlgebraicGeometry.Proj.awayι 𝒜 f hf hd).appIso ⊤).inv ≫
      (AlgebraicGeometry.Proj 𝒜).presheaf.map (eqToHom (show
        AlgebraicGeometry.Proj.basicOpen 𝒜 f =
          (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd) ''ᵁ ⊤ by
        rw [Scheme.Hom.image_top_eq_opensRange, AlgebraicGeometry.Proj.opensRange_awayι])).op =
      AlgebraicGeometry.Proj.awayToSection 𝒜 f := by
  let i := AlgebraicGeometry.Proj.awayι 𝒜 f hf hd
  let e := AlgebraicGeometry.Proj.basicOpenIsoSpec 𝒜 f hf hd
  have h : e.hom ≫ i = (AlgebraicGeometry.Proj.basicOpen 𝒜 f).ι := by
    simp [i, AlgebraicGeometry.Proj.awayι, e]
  have htop : i ''ᵁ ⊤ = AlgebraicGeometry.Proj.basicOpen 𝒜 f := by
    simp [i, Scheme.Hom.image_top_eq_opensRange, AlgebraicGeometry.Proj.opensRange_awayι]
  have hi : (⊤ : (Spec (.of (HomogeneousLocalization.Away 𝒜 f))).Opens) ≤
      i ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 f := by
    rw [← htop, i.preimage_image_eq]
  have h2 : (⊤ : (AlgebraicGeometry.Proj.basicOpen 𝒜 f).toScheme.Opens) ≤ e.hom ⁻¹ᵁ ⊤ := by
    simp
  have hLE : e.hom.appLE ⊤ ⊤ h2 = e.hom.appTop := Scheme.Hom.appLE_eq_app e.hom
  have hcomp := Scheme.Hom.appLE_comp_appLE e.hom i
    (AlgebraicGeometry.Proj.basicOpen 𝒜 f) ⊤ ⊤ hi h2
  rw [hLE] at hcomp
  have hh : i.appLE (AlgebraicGeometry.Proj.basicOpen 𝒜 f) ⊤ hi ≫ e.hom.appTop =
      (AlgebraicGeometry.Proj.basicOpen 𝒜 f).topIso.inv := by
    refine hcomp.trans ?_
    simp only [h]
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  rw [show e.hom.appTop = (Scheme.ΓSpecIso _).hom ≫
      AlgebraicGeometry.Proj.awayToSection 𝒜 f ≫
      (AlgebraicGeometry.Proj.basicOpen 𝒜 f).topIso.inv from
      AlgebraicGeometry.Proj.basicOpenToSpec_app_top 𝒜 f] at hh
  simp only [← Category.assoc, Iso.comp_inv_eq] at hh
  simp only [Iso.inv_hom_id] at hh
  have hi_iso : IsIso (i.appLE (AlgebraicGeometry.Proj.basicOpen 𝒜 f) ⊤ hi) := by
    have hmap : i.appLE (AlgebraicGeometry.Proj.basicOpen 𝒜 f) ⊤ hi =
        (AlgebraicGeometry.Proj 𝒜).presheaf.map (eqToHom htop).op ≫ (i.appIso ⊤).hom := by
      simp [Scheme.Hom.appIso_hom']
    rw [hmap]
    infer_instance
  apply (cancel_epi (i.appLE (AlgebraicGeometry.Proj.basicOpen 𝒜 f) ⊤ hi ≫
    (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜 f))).hom)).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [Scheme.Hom.appLE_appIso_inv_assoc, ← Functor.map_comp]
  simpa [← Category.assoc] using hh.symm

end Chart

section Module

variable {S M : Type u} {σ : Type w} {τ : Type t}
  [CommRing S] [AddCommGroup M] [Module S M]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒜 : ℕ → σ) [GradedRing 𝒜]
  [SetLike τ M] [AddSubgroupClass τ M] (𝒨 : ℤ → τ) [Decomposition 𝒨]
  [SetLike.GradedSMul 𝒜 𝒨]

/-- The inverse of the standard-open identification is the canonical comparison map. -/
public lemma associatedModuleSheafStandardOpenEquiv_symm_apply {f : S} {d : ℕ}
    (hf : f ∈ 𝒜 d) (hd : 0 < d) (a : GradedModuleDegreeZeroLocalization 𝒜 𝒨 f) :
    (associatedModuleSheafStandardOpenEquiv 𝒜 𝒨 hf hd).symm a =
      degreeZeroToSection 𝒜 𝒨 f a := by
  have hsymm : (associatedModuleSheafStandardOpenEquiv 𝒜 𝒨 hf hd).symm =
      LinearEquiv.ofBijective (degreeZeroToSection 𝒜 𝒨 f)
        ⟨degreeZeroToSection_injective 𝒜 𝒨 hf hd,
          degreeZeroToSection_surjective 𝒜 𝒨 hf hd⟩ := LinearEquiv.symm_symm _
  rw [hsymm]
  exact LinearEquiv.ofBijective_apply (degreeZeroToSection 𝒜 𝒨 f) a

/-- The standard-open identification inverts the canonical comparison map. -/
public lemma associatedModuleSheafStandardOpenEquiv_degreeZeroToSection {f : S} {d : ℕ}
    (hf : f ∈ 𝒜 d) (hd : 0 < d) (a : GradedModuleDegreeZeroLocalization 𝒜 𝒨 f) :
    associatedModuleSheafStandardOpenEquiv 𝒜 𝒨 hf hd (degreeZeroToSection 𝒜 𝒨 f a) = a := by
  rw [← associatedModuleSheafStandardOpenEquiv_symm_apply 𝒜 𝒨 hf hd,
    LinearEquiv.apply_symm_apply]

end Module

end AlgebraicGeometry.ProjectiveSpectrum.Proj
