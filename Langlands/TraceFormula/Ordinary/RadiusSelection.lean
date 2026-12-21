import Langlands.TraceFormula.Ordinary.Radius
import Langlands.TraceFormula.Ordinary.UnitaryClass
import Langlands.Global.AdelicNormOneCanonicalTranslate
import Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

/-! # Infinitesimal selection on the norm-one unitary dual -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete

private theorem trivial_spherical {B E : Type} [Group B] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : Representation ℂ B E) (W : Submodule ℂ E) :
    HasSphericalCharacter ρ ⊥ ⊥ 1 W := by
  intro g hg s hs x _ _
  have hg' : g = 1 := hg
  subst g
  obtain ⟨a, ⟨ha, -⟩, -⟩ := hs.2 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
  have he : ∀ b ∈ s, b = 1 := by
    intro b hb
    obtain ⟨k, hk, l, hl, rfl⟩ := hs.1 b hb
    rw [show k = 1 from hk, show l = 1 from hl, one_mul, one_mul]
  have hs' : s = {1} := by
    ext b
    rw [Finset.mem_singleton]
    exact ⟨he b, fun h => (h.trans (he a ha).symm) ▸ ha⟩
  simp [hs']

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    {d : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}

local notation "Ad" => AdelicGroupPoints F G
local notation "N" => normOneSubgroup F G
local notation "pr" => canonicalNormOneProjection hG

namespace UnitaryModel

variable (M M' : UnitaryModel.{0,0} (normOneSubgroup F G))

/-- Inflation by the projection along the positive split centre. -/
def inflated : Representation ℂ Ad M.E := M.ρ.comp pr

theorem inflated_norm (g : Ad) (x : M.E) : ‖M.inflated hG g x‖ = ‖x‖ :=
  M.isometry (pr g) x

theorem inflated_irreducible : IsIrreducibleSubrepresentation (M.inflated hG) M.P.space := by
  obtain ⟨hc, hn, hi, hm⟩ := M.P.irreducible
  refine ⟨hc, hn, fun g => hi (pr g), fun W hw hwc hwi => hm W hw hwc ?_⟩
  intro g x hx
  have h : M.ρ (pr g.val) x ∈ W := hwi g.val x hx
  rwa [canonicalNormOneProjection_coe] at h

/-- Joint selection on an irreducible copy using the full adelic action. -/
def Selected (ν : CanonicalInfinitesimalCharacter F G hsmooth) (K B : Subgroup Ad)
    (c : Ad → ℂ) : Prop :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  letI := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  IsSelectedIrreducible 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
    (M.inflated hG) (M.inflated_norm hG) (ofInfinite F G).toMonoidHom ν K B c M.P.space

variable {M M' hG} {ν ν' : CanonicalInfinitesimalCharacter F G hsmooth}
    {K B : Subgroup (AdelicGroupPoints F G)} {c : AdelicGroupPoints F G → ℂ}

theorem Equivalent.selected (h : M.Equivalent M') (hs : M.Selected hG ν K B c) :
    M'.Selected hG ν K B c := by
  obtain ⟨e, he⟩ := h
  let : CompleteSpace M.P.space := M.P.irreducible.1.completeSpace_coe
  let : CompleteSpace M'.P.space := M'.P.irreducible.1.completeSpace_coe
  let T := M'.P.space.subtypeL ∘L (e.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    M.P.space.orthogonalProjectionOnto)
  let S := M.P.space.subtypeL ∘L (e.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    M'.P.space.orthogonalProjectionOnto)
  have hT (x : M.E) : T x = e (M.P.space.orthogonalProjectionOnto x) := rfl
  have hS (x : M'.E) : S x = e.symm (M'.P.space.orthogonalProjectionOnto x) := rfl
  have hP (A : UnitaryModel.{0,0} N) [CompleteSpace A.P.space] (g : N) (x : A.E) :
      A.P.space.orthogonalProjectionOnto (A.ρ g x) =
        A.act g (A.P.space.orthogonalProjectionOnto x) :=
    Subtype.ext (starProjection_map_comm A.ρ A.isometry A.P.irreducible.2.2.1 g x)
  have hes (g : N) (x : M'.P.space) : e.symm (M'.act g x) = M.act g (e.symm x) := by
    apply e.injective
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  let := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  unfold Selected at hs ⊢
  refine IsSelectedIrreducible.of_intertwining T S ?_ ?_ (fun x _ => (e _).property)
    (fun y _ => (e.symm _).property) ?_ ?_ (M'.inflated_irreducible hG) hs
  · intro g x
    change T (M.ρ (pr g) x) = M'.ρ (pr g) (T x)
    rw [hT, hT, hP, he]
    rfl
  · intro g y
    change S (M'.ρ (pr g) y) = M.ρ (pr g) (S y)
    rw [hS, hS, hP, hes]
    rfl
  · intro y hy
    rw [hT, hS, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, e.apply_symm_apply]
    exact (Submodule.starProjection_eq_self_iff (K := M'.P.space)).mpr hy
  · intro x hx
    rw [hS, hT, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, e.symm_apply_apply]
    exact (Submodule.starProjection_eq_self_iff (K := M.P.space)).mpr hx

theorem Selected.forget (h : M.Selected hG ν K B c) : M.Selected hG ν ⊥ ⊥ 1 := by
  obtain ⟨hi, ⟨x, hx, hn, -, hs⟩, hν, -⟩ := h
  refine ⟨hi, ⟨x, hx, hn, ?_, hs⟩, hν, trivial_spherical _ _⟩
  intro k hk
  rw [show k = 1 from hk, map_one]
  rfl

theorem Selected.unique (h : M.Selected hG ν K B c)
    {K' B' : Subgroup Ad} {c' : Ad → ℂ} (h' : M.Selected hG ν' K' B' c') : ν = ν' := by
  obtain ⟨-, ⟨x, hx, hn, -, hs⟩, hν, -⟩ := h
  exact AlgHom.ext fun z => smul_left_injective ℂ hn
    ((hν z ⟨x, hs⟩ hx).symm.trans (h'.2.2.1 z ⟨x, hs⟩ hx))

end UnitaryModel

namespace UnitaryClass

variable (π : UnitaryClass.{0,0} (normOneSubgroup F G))
    (ν : CanonicalInfinitesimalCharacter F G hsmooth)

/-- The infinitesimal character of the inflated action on smooth vectors. The
trivial subgroups impose no finite-place restriction. -/
def HasInfinitesimal : Prop := π.model.Selected hG ν ⊥ ⊥ 1

theorem ofModel_selected (M : UnitaryModel.{0,0} N) (K B : Subgroup Ad) (c : Ad → ℂ) :
    (ofModel M).model.Selected hG ν K B c ↔ M.Selected hG ν K B c :=
  ⟨((UnitaryModel.setoid N).symm (equivalent_model M) :
    (ofModel M).model.Equivalent M).selected, (equivalent_model M).selected⟩

@[simp] theorem ofModel_hasInfinitesimal (M : UnitaryModel.{0,0} N) :
    (ofModel M).HasInfinitesimal hG ν ↔ M.Selected hG ν ⊥ ⊥ 1 :=
  ofModel_selected hG ν M _ _ _

theorem HasInfinitesimal.unique {π : UnitaryClass.{0,0} N}
    {ν ν' : CanonicalInfinitesimalCharacter F G hsmooth} (h : π.HasInfinitesimal hG ν)
    (h' : π.HasInfinitesimal hG ν') : ν = ν' := UnitaryModel.Selected.unique h h'

variable (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (V : Finset (Langlands.Global.FinitePlace F)) (s : Label F G hsmooth)

/-- The normalized spectral label on a norm-one class, before height translation. -/
def HasLabel : Prop :=
  π.model.Selected hG s.ν (CanonicalSelectedTrace.outside (G := G) L V) (awayPoints F G V) s.c

theorem ofModel_hasLabel (M : UnitaryModel.{0,0} N) :
    (ofModel M).HasLabel hG L V s ↔
      (⟨isotypicPart (M.inflated hG) (M.inflated_norm hG) M.P.space,
        M.P.space, M.inflated_irreducible hG, rfl⟩ : isotypicParts _ _) ∈
        s.parts L V (M.inflated hG) (M.inflated_norm hG) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  let := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  unfold HasLabel
  rw [ofModel_selected]
  exact (isotypicPart_mem_selectedParts_iff (M.inflated_irreducible hG)).symm

theorem HasLabel.infinitesimal (h : π.HasLabel hG L V s) : π.HasInfinitesimal hG s.ν :=
  UnitaryModel.Selected.forget h

end UnitaryClass

variable (C : ArchCartanFrame F G hsmooth)

/-- The intrinsic radius fibre on the unitary dual, without a choice of level. -/
def radiusSet (t : ℝ) : Set (UnitaryClass.{0,0} N) :=
  {π | ∃ ν, π.HasInfinitesimal hG ν ∧ infinitesimalRadius F G hsmooth C ν = t}

theorem radiusSet_unique {t u : ℝ} {π : UnitaryClass.{0,0} N}
    (h : π ∈ radiusSet hG C t) (h' : π ∈ radiusSet hG C u) : t = u := by
  obtain ⟨ν, hν, rfl⟩ := h
  obtain ⟨ν', hν', rfl⟩ := h'
  rw [UnitaryClass.HasInfinitesimal.unique hG hν hν']

theorem radiusSet_neg {t : ℝ} (ht : t < 0) : radiusSet hG C t = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro π ⟨ν, -, rfl⟩
  exact ht.not_ge (infinitesimalRadius_nonneg F G hsmooth C ν)

end Langlands.TraceFormula.Ordinary
