import Langlands.TraceFormula.Ordinary.InducingWeights
import Langlands.TraceFormula.Ordinary.TwistRestriction
import Langlands.LinearAlgebra.GMFamilyRootGeometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Orthogonal splitting of the relative twist axes -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

open MeasureTheory Langlands.GMFamily
open scoped Classical RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level

namespace RelativeAxes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U V W : Submodule ℝ E} (h : V ≤ U) (k : W ≤ V)

/-- Addition with the Hilbert product norm on the two relative spaces. -/
def add (h : V ≤ U) (k : W ≤ V) :
    WithLp 2 (↥(U ⊓ Vᗮ) × ↥(V ⊓ Wᗮ)) →ₗᵢ[ℝ] ↥(U ⊓ Wᗮ) where
  toFun p := ⟨p.fst.val + p.snd.val, U.add_mem p.fst.property.1 (h p.snd.property.1),
    Wᗮ.add_mem (Submodule.orthogonal_le k p.fst.property.2) p.snd.property.2⟩
  map_add' p q := Subtype.ext (add_add_add_comm p.fst.val q.fst.val p.snd.val q.snd.val)
  map_smul' r p := Subtype.ext (smul_add r p.fst.val p.snd.val).symm
  norm_map' p := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
    have ho : ⟪p.fst.val, p.snd.val⟫ = 0 :=
      (V.mem_orthogonal' _).mp p.fst.property.2 _ p.snd.property.1
    simp only [pow_two]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_real ho

variable [FiniteDimensional ℝ E]

theorem add_surjective : Function.Surjective (add h k) := by
  intro x
  have hv := V.starProjection_apply_mem x.val
  have ha : x.val - V.starProjection x.val ∈ (U ⊓ Vᗮ : Submodule ℝ E) :=
    ⟨U.sub_mem x.property.1 (h hv), Submodule.sub_starProjection_mem_orthogonal x.val⟩
  have hb : V.starProjection x.val ∈ (V ⊓ Wᗮ : Submodule ℝ E) := by
    refine ⟨hv, ?_⟩
    have hm := Wᗮ.sub_mem x.property.2 (Submodule.orthogonal_le k ha.2)
    rwa [sub_sub_cancel] at hm
  exact ⟨WithLp.toLp 2 (⟨_, ha⟩, ⟨_, hb⟩), Subtype.ext (sub_add_cancel _ _)⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- Orthogonal addition with the ordinary measurable product as source. -/
def join (h : V ≤ U) (k : W ≤ V) :
    (↥(U ⊓ Vᗮ) × ↥(V ⊓ Wᗮ)) ≃ᵐ ↥(U ⊓ Wᗮ) :=
  (MeasurableEquiv.toLp 2 _).trans
    (LinearIsometryEquiv.ofSurjective (add h k) (add_surjective h k)).toMeasurableEquiv

theorem join_apply (x : ↥(U ⊓ Vᗮ)) (y : ↥(V ⊓ Wᗮ)) :
    (join h k (x, y)).val = x.val + y.val := rfl

theorem volume_join : MeasurePreserving (join h k) volume volume :=
  (LinearIsometryEquiv.ofSurjective (add h k) (add_surjective h k)).measurePreserving.comp
    (WithLp.volume_preserving_toLp _ _)

end RelativeAxes

namespace OutsideData

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  normed inner finite measurable borel

universe w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} (D : OutsideData C) {M K N : S.Levi}

theorem antitone_a (h : M ≤ K) : D.a K ≤ D.a M :=
  ((mem_leviSpaces_iff D.roots (D.levi M) _).mp (D.above h)).1

/-- Combine the two relative twists in orthogonal coordinates. -/
def join (h : M ≤ K) (k : K ≤ N) :
    (L.RelativeTwists h × L.RelativeTwists k) ≃ᵐ L.RelativeTwists (h.trans k) :=
  ((D.parameter h).prodCongr (D.parameter k)).trans
    ((RelativeAxes.join (D.antitone_a h) (D.antitone_a k)).trans (D.parameter (h.trans k)).symm)

theorem parameter_join (h : M ≤ K) (k : K ≤ N) (ξ : L.RelativeTwists h)
    (ψ : L.RelativeTwists k) :
    (D.parameter (h.trans k) (D.join h k (ξ, ψ))).val =
      (D.parameter h ξ).val + (D.parameter k ψ).val := by
  simp only [join, MeasurableEquiv.trans_apply, MeasurableEquiv.apply_symm_apply]
  rfl

/-- Specify the scale of each Haar measure in the chosen vector coordinates. -/
def NormalizedAxes : Prop :=
  ∀ {M K : S.Levi} (h : M ≤ K), MeasurePreserving (D.parameter h) (P.axis h) volume

theorem measurePreserving_join (hn : D.NormalizedAxes) (h : M ≤ K) (k : K ≤ N) :
    MeasurePreserving (D.join h k) ((P.axis h).prod (P.axis k)) (P.axis (h.trans k)) := by
  have hm : MeasurePreserving (D.join h k).symm (P.axis (h.trans k))
      ((P.axis h).prod (P.axis k)) :=
    ((hn h).symm.prod (hn k).symm).comp
      ((RelativeAxes.volume_join (D.antitone_a h) (D.antitone_a k)).symm.comp (hn (h.trans k)))
  exact hm.symm

theorem axis_sFinite (hn : D.NormalizedAxes) (h : M ≤ K) : SFinite (P.axis h) := by
  rw [← (hn h).symm.map_eq]
  infer_instance

/-- Compatibility of the vector coordinates with the reduced heights.
The intermediate height is obtained by orthogonal projection. -/
structure HeightPairing where
  height : ∀ M, L.LocalPoints M → D.E
  relative : ∀ {M K : S.Levi} (h : M ≤ K) (x : L.relativeDomain h),
    height M x.val ∈ (D.a K)ᗮ
  between : ∀ {M K : S.Levi} (h : M ≤ K) (x : L.LocalPoints M),
    height K (L.betweenPlaces h x) = (D.a K).starProjection (height M x)
  eval : ∀ {M K : S.Levi} (h : M ≤ K) (ξ : L.RelativeTwists h) (x : L.relativeDomain h),
    L.relativeTwist h ξ x = Circle.exp ⟪(D.parameter h ξ).val, height M x.val⟫

variable {D} (H : D.HeightPairing)

include H in
theorem restrict_join (h : M ≤ K) (k : K ≤ N) (ξ : L.RelativeTwists h)
    (ψ : L.RelativeTwists k) : L.restrictTwist h k (D.join h k (ξ, ψ)) = ξ := by
  apply L.relativeTwist_injective
  apply ContinuousMonoidHom.ext
  intro x
  rw [L.relativeTwist_restrict, H.eval, D.parameter_join, inner_add_left, H.eval]
  have ho := (H.relative h x) _ (D.parameter k ψ).property.1
  change Circle.exp (⟪(D.parameter h ξ).val, H.height M x.val⟫ +
    ⟪(D.parameter k ψ).val, H.height M x.val⟫) = _
  rw [ho, add_zero]

include H in
theorem relativeTwist_join (h : M ≤ K) (k : K ≤ N) (ξ : L.RelativeTwists h)
    (ψ : L.RelativeTwists k) (x : L.relativeDomain (h.trans k)) :
    L.relativeTwist (h.trans k) (D.join h k (ξ, ψ)) x =
      Circle.exp ⟪(D.parameter h ξ).val, H.height M x.val⟫ *
        L.relativeTwist k ψ (L.relativeMap h k x) := by
  rw [H.eval, D.parameter_join, inner_add_left, Circle.exp_add, H.eval]
  change _ = _ * Circle.exp ⟪(D.parameter k ψ).val, H.height K (L.betweenPlaces h x.val)⟫
  rw [H.between, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (D.parameter k ψ).property.1]

include H in
theorem join_pullback (h : M ≤ K) (k : K ≤ N) (ξ : L.RelativeTwists h)
    (ψ : L.RelativeTwists k) (x : L.relativeDomain (h.trans k)) :
    L.relativeTwist (h.trans k) (D.join h k (ξ, ψ)) x =
      L.relativeTwist (h.trans k) (D.join h k (ξ, 1)) x *
        L.relativeTwist k ψ (L.relativeMap h k x) := by
  rw [relativeTwist_join H, relativeTwist_join H h k ξ 1]
  change _ = (_ * (1 : Circle)) * _
  rw [mul_one]

end OutsideData
end Langlands.TraceFormula.Ordinary.LeviInputs.Level
