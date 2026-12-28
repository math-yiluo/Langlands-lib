import Langlands.TraceFormula.TwistedDiscrete.SplitGradientBalance
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! # From a positive coroot gradient to the rank-one trace criterion -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj InnerProductSpace Topology
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces
open Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {n : ℕ}
  [IsAffineHom G.X.hom] {𝓓 : ProperLevi.InductionData F G}

open ProperLevi
open scoped TensorProduct Manifold ContDiff
open Langlands.Stabilization.Spectral
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "ιi" => ContinuousMonoidHom.toMonoidHom (ofInfinite F G)
local notation "K∞" => 𝓓.K.comap ιi
local notation "Z" => normOneTangent 𝓓.hsmooth 𝓓.hG

omit [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] in
/-- All smooth flows in projected directions remain in the norm-one subgroup. -/
theorem DirectionalFlow.mem_normOne {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
    {Y : smoothModel F d} {c : ℝ → M} (hc : DirectionalFlow hs Y c)
    (hY : NormOneDirection hs Y) (t : ℝ) : ofInfinite F G (c t) ∈ normOneSubgroup F G := by
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hs
  apply (characterLog_eq_zero_iff F G _).mp
  apply AddMonoidHom.ext
  intro χ
  change characterLog F G (ofInfinite F G (c t)) χ = 0
  rw [characterLog_of_smoothOneParameter F G hs c hc.1 hc.2.1 hc.2.2.1, hc.2.2.2, hY χ, mul_zero]

variable {X : Fin n → smoothModel F 𝓓.d}
section Gradient
variable {fam : StandardParabolicFamily F G} {Q : StandardIndex F G fam.i fam.ν}
  {hK : IsIwasawaCompact (fam.p Q) 𝓓.K}
local notation "H" => RealCharacterDual F (fam.P Q)
local notation "π" => AdelicGroupPoints.map F (fam.P Q) G (fam.p Q)

/-- Rescaling the functional and the split path by the same scalar preserves
    the gradient identity, with the same frame. -/
theorem HasSplitHeightGradient.smul {ℓ : H →ₗ[ℝ] ℝ} {v : H} {c : Fin n → ℝ → M}
    (h : HasSplitHeightGradient (𝓓 := 𝓓) fam Q hK ℓ v c) (u : ℝ) :
    HasSplitHeightGradient (𝓓 := 𝓓) fam Q hK (u • ℓ) (u • v) c := by
  obtain ⟨a, ha, hl, hg⟩ := h
  refine ⟨fun t => a (u * t), fun t => ha _, fun t => ?_, fun g φ hφ hi => ?_⟩
  · rw [hl, mul_comm, mul_smul]
  have he := hg g φ hφ hi
  simp only [realFlowDeriv] at he
  simp only [LinearMap.smul_apply, smul_eq_mul, realFlowDeriv, deriv_const_mul_field,
    Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum, he]
  rw [deriv_comp_mul_left u (fun s => φ (π (a s) * g)), mul_zero, Complex.real_smul]

/-- The projected directions of a frame realize a gradient along a positive
    multiple of the sum of relative coroots, with positive squared speed. -/
def HasPositiveCorootGradient (fam : StandardParabolicFamily F G)
    (Q : StandardIndex F G fam.i fam.ν) (hK : IsIwasawaCompact (fam.p Q) 𝓓.K)
    (X : Fin n → smoothModel F 𝓓.d) : Prop :=
  ∃ (c : Fin n → ℝ → M) (ℓ : RealCharacterDual F (fam.P Q) →ₗ[ℝ] ℝ) (r : ℝ),
    (∀ i, DirectionalFlow 𝓓.hsmooth (Z (X i)) (c i)) ∧ 0 < r ∧
    0 < ℓ (corootHeight fam Q (fun _ => r)) ∧
    HasSplitHeightGradient (𝓓 := 𝓓) fam Q hK ℓ (corootHeight fam Q (fun _ => r)) c

/-- There is a positive scale at which the radial part has unit leading coefficient. -/
theorem HasPositiveCorootGradient.radialPart
    (h : HasPositiveCorootGradient (𝓓 := 𝓓) fam Q hK X)
    (hr : Subsingleton ↥(fam.relativeSimpleRoots Q)) (ha : HeightSectionAutomorphyStatement)
    (hI : IsIwasawaCompact (fam.p fam.bot) 𝓓.K)
    (hM : ∀ J, IsMaximalCompactSubgroup F (fam.M J)
      (𝓓.K.comap (AdelicGroupPoints.map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom)) :
    ∃ w : ℝ, 0 < w ∧ ∀ b : H, HasEllipticRadialPart (𝓓 := 𝓓) fam Q hK (Z ∘ X)
      (fun t => b + t • corootHeight fam Q (fun _ => w)) := by
  obtain ⟨c, ℓ, r, hc, hrpos, hp, hg⟩ := h
  let v := corootHeight fam Q (fun _ => r)
  let u := (Real.sqrt (ℓ v))⁻¹
  have hu : 0 < u := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  have h1 : (u • ℓ) (u • v) = 1 := by
    rw [LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
    unfold u
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have he : u • v = corootHeight fam Q (fun _ => u * r) := by
    unfold v
    rw [← map_smul]
    rfl
  have hn (i) := (hc i).mem_normOne (normOneTangent_direction 𝓓.hsmooth 𝓓.hG (X i))
  have haxis : IsNormOneHeightAxis (𝓓 := 𝓓) fam Q hK (u • v) := by
    rw [he]
    exact isNormOneHeightAxis_corootHeight fam Q hK hI hr (mul_pos hu hrpos).ne'
  have hb := (hg.smul u).balanced hc hn haxis h1
  refine ⟨u * r, mul_pos hu hrpos, fun b => ?_⟩
  rw [← he]
  exact hb.radialPart (X := Z ∘ X) hc ha hI hM b

end Gradient
variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {hi : IsMaximalSplitTorus i} {hν : IsGenericCocharacter i ν}
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
local notation "Δ" => simpleRelativeRoots i ν
set_option quotPrecheck false in
local notation "B" => (𝓕).bot
variable
  {hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K}
  {α : characterLattice T}
local notation "hI" => isIwasawaCompact_familyBot 𝓓.hG hi hν hK
set_option quotPrecheck false in
local notation "hLevi" => (∀ Q : StandardIndex F G (𝓕).i (𝓕).ν,
  IsMaximalCompactSubgroup F ((𝓕).M Q)
    (𝓓.K.comap (AdelicGroupPoints.map F ((𝓕).M Q) G ((𝓕).l Q ≫ (𝓕).p Q)).toMonoidHom))

/-- In relative rank one, the positive split gradient on an adapted frame
    implies the canonical trace-class property at every finite level. -/
theorem canonicalTraceClass_of_positiveCorootGradient
    (hs : InducedFormSmoothStatement) (ha : HeightSectionAutomorphyStatement)
    (hr : Δ = {α}) (hM : hLevi)
    {J : Finset (Fin n)} (hX : AdaptedFrame 𝓓.hsmooth K∞ X J)
    (hg : HasPositiveCorootGradient (𝓓 := 𝓓) (𝓕) B hI X) :
    CanonicalDiscreteTraceClass 𝓓.hG := by
  have hb : Subsingleton ↥((𝓕).relativeSimpleRoots B) := by
    have he (β : (𝓕).relativeSimpleRoots B) : β.val = α := by
      have hh := β.property
      simp only [StandardParabolicFamily.relativeSimpleRoots, Finset.mem_filter, mem_simpleFinset,
        StandardParabolicFamily.bot, Set.notMem_empty, not_false_eq_true, and_true] at hh
      exact Set.mem_singleton_iff.mp (hr ▸ (show β.val ∈ Δ from hh))
    exact ⟨fun β β₂ => Subtype.ext ((he β).trans (he β₂).symm)⟩
  obtain ⟨r, hrpos, hrad⟩ := hg.radialPart hb ha hI hM
  let D : RelativeRootReflectionData i := (𝓕).coroots
  let w := ArthurRelative.weight 𝓓.hG hi ν D Δ α
  let v : V T := (1 : ℝ) ⊗ₜ[ℤ] ν
  have hv (β) (hβ : β ∈ Δ) : 0 < eval T β v := cocharacter_simple_pos hβ
  have hw : 0 < w v := fullWeight_pos_of_simple_pos 𝓓.hG hi hν D hv (hr.symm ▸ Set.mem_singleton α)
  let z := (r / w v) • v
  have hz (β) (hβ : β ∈ Δ) : 0 < eval T β z := by
    rw [show z = (r / w v) • v from rfl, map_smul, smul_eq_mul]
    exact mul_pos (div_pos hrpos hw) (hv β hβ)
  have he : w z = r := by
    unfold z
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw.ne']
  refine canonicalTraceClass_of_ellipticRadialPart (hi := hi) (hν := hν) (D := D) (hK := hK)
    hs ha hr hM hX 0 z hz ?_
  unfold w at he
  simp only [he, map_add, map_smul]
  exact hrad _

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
