import Langlands.TraceFormula.Ordinary.ResidualCompact
import Langlands.TraceFormula.TwistedDiscrete.ResidualEigenbasis

/-! # Compactness from the mass of individual residual basis vectors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.PositiveRealTorus

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete

/-- A finite set of coordinates separates points on a subspace orthogonal to
all the remaining members of a total family. -/
theorem finiteDimensional_of_finite_coordinates {A I : Type*} [NormedAddCommGroup A]
    [InnerProductSpace ℂ A] (W : Submodule ℂ A) (e : I → A) (p : I → Prop) [Finite {i // p i}]
    (hd : W ≤ (Submodule.span ℂ (Set.range e)).topologicalClosure)
    (ho : ∀ i, ¬p i → W ≤ (ℂ ∙ e i)ᗮ) : FiniteDimensional ℂ W := by
  let T : W →ₗ[ℂ] ({i // p i} → ℂ) :=
    LinearMap.pi fun i => (innerSL ℂ (e i.val)).toLinearMap.comp W.subtype
  refine FiniteDimensional.of_injective T ?_
  intro x y hxy
  have h : T (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  let z : A := (x - y : W)
  have hz : (Submodule.span ℂ (Set.range e)).topologicalClosure ≤ (ℂ ∙ z)ᗮ := by
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ?_
    by_cases hi : p i
    · exact congrFun h ⟨i, hi⟩
    · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (ho i hi (x - y).property)
  have hm : z ∈ (ℂ ∙ z)ᗮ := hz (hd (x - y).property)
  exact sub_eq_zero.mp (Subtype.ext (inner_self_eq_zero.mp
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hm)))

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {Y : Fin n → smoothModel F d}
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)} {L : ℝ} (hG : IsConnectedReductive G)

local notation "H" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "H∞" => InfiniteAdelicGroupPoints F G
local notation "dg" => (Measure.haar : Measure H)
local notation "Q₀" => CanonicalQuotient F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
  parabolicDynamic hG
local notation "Y₀" => normOneTangent hs hG ∘ Y

/-- Compact smoothing bounds the number of orthonormal eigenrows with a given
positive amount of mass on a compact region, even for an incomplete family. -/
theorem finite_eigenfamily_of_mass (hU : IsCompact (U : Set Hf))
    (hk : HasFrameKernels hs Y U) {I : Type*} {e : I → E} (he : Orthonormal ℂ e)
    (heig : ∀ i, ∃ s : ℂ, ‖s‖ ≤ L ∧ e i ∈ discreteEigenblock hs Y₀ π₀ U s)
    {S : Set Q₀} (hS : IsCompact S) {c : ℝ} (hc : 0 < c)
    (hmass : ∀ i, c ^ 2 ≤ localizedMass S (e i)) : Finite I := by
  let : T2Space Q₀ := canonicalQuotient_t2Space F G centralSplitTorusCharacter hG
  let : BorelSpace Q₀ := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  obtain ⟨_, -, _, -, _, hk⟩ := hk
  obtain ⟨δ, hδ, f, hp, hm, hsupp, -, -⟩ :=
    hk (max 1 ((Real.sqrt L / c) ^ 2)) (le_max_left _ _)
  have hd : Real.sqrt L * δ ≤ c / 2 := by
    by_cases h : 0 ≤ δ
    · have hle : Real.sqrt L / c ≤ Real.sqrt (max 1 ((Real.sqrt L / c) ^ 2)) :=
        (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
          (Real.sqrt_le_sqrt (le_max_right _ _)))
      have ht := (mul_le_mul_of_nonneg_right hle h).trans hδ
      rw [div_mul_eq_mul_div, div_le_iff₀ hc] at ht
      linarith
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (le_of_not_ge h)).trans
        (by positivity)
  have hi : Integrable f dg := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  let T := canonicalL2IntegratedAction hG (fun a => (f a : ℂ)) hi.ofReal
  have hsS := hS.isClosed.measurableSet
  let P : E →L[ℂ] E := quotientL2Indicator hsS
  have hT : IsCompactOperator (P.comp T) :=
    hilbertSchmidtCompact E E _ (localized_smoothing_hilbertSchmidt hG f hi hp hm hS hsS)
  have hP (x : E) : ‖P x‖ ≤ ‖x‖ := by
    have h : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := (norm_indicator_sq hsS x).trans_le (localizedMass_le S x)
    exact le_of_sq_le_sq h (norm_nonneg _)
  have ha : AgreesOnNormOne hG π₀ := fun _ _ _ => rfl
  refine finite_of_isCompactOperator_orthonormal hT he (half_pos hc) fun i => ?_
  obtain ⟨s, hsL, hrow⟩ := heig i
  have hlo : c ≤ ‖P (e i)‖ := le_of_sq_le_sq
    ((hmass i).trans_eq (norm_indicator_sq hsS _).symm) (norm_nonneg _)
  have hclose : ‖T (e i) - e i‖ ≤ c / 2 :=
    (ha.average_le (norm_canonicalL2RightAction hG) hU (he.1 i) hsL hrow f hi hp hm hsupp).trans hd
  have hdiff := (hP _).trans hclose
  rw [map_sub] at hdiff
  change c / 2 ≤ ‖P (T (e i))‖
  linarith [norm_sub_norm_le (P (e i)) (P (T (e i))), norm_sub_rev (P (e i)) (P (T (e i)))]

/-- At each compact open level a single total orthonormal system of residual
smooth eigenvectors has uniformly positive local mass in each bounded window. -/
def ResidualBasisMass : Prop :=
  ∃ (d : ℕ) (hs : SmoothOfRelativeDimension d G.X.hom) (K : Subgroup H∞)
    (n : ℕ) (Y : Fin n → smoothModel F d) (J : Finset (Fin n)),
    IsCompact (K : Set H∞) ∧ AdaptedFrame hs K Y J ∧
    ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) →
    ∃ (I : Type) (e : I → E) (s : I → ℝ), Orthonormal ℂ e ∧
      fixedIn π₀ (discretePart π₀) (NormalizedDiscrete.finiteLevel U : Set H) ⊓ (Cusp)ᗮ ≤
        (Submodule.span ℂ (Set.range e)).topologicalClosure ∧
      (∀ i, 1 ≤ s i ∧ e i ∈ residualEigenblock hG hs Y U (s i)) ∧
      ∀ L : ℝ, 1 ≤ L → ∃ S : Set Q₀, IsCompact S ∧ ∃ c : ℝ, 0 < c ∧
        ∀ i, ‖(s i : ℂ)‖ ≤ L → c ^ 2 ≤ localizedMass S (e i)

theorem canonicalCompactTests_iff_residualBasisMass :
    CanonicalCompactTests hG ↔ ResidualBasisMass hG := by
  constructor
  · intro h
    obtain ⟨d, hs, K, n, Y, J, hK, hY, hm⟩ :=
      (canonicalCompactTests_iff_residualWindowMass hG).mp h
    refine ⟨d, hs, K, n, Y, J, hK, hY, fun U hU => ?_⟩
    obtain ⟨I, e, s, he, hd, hv⟩ := exists_residualEigenbasis hG hY hK U
    refine ⟨I, e, s, he, hd, hv, fun L hL => ?_⟩
    obtain ⟨S, hS, c, hc, hb⟩ := hm U hU L hL
    exact ⟨S, hS, c, hc, fun i hi => hb (s i) hi _ (hv i).2.2 (hv i).2.1 (he.1 i)⟩
  · rintro ⟨d, hs, K, n, Y, J, hK, hY, hm⟩
    apply canonicalCompactTests_of_finiteResidualRows hG hY hK
    intro U hU L hL
    obtain ⟨I, e, s, he, hd, hv, hb⟩ := hm U hU
    obtain ⟨S, hS, c, hc, hl⟩ := hb L hL
    let p (i : I) := ‖(s i : ℂ)‖ ≤ L
    have : Finite {i // p i} := finite_eigenfamily_of_mass hG (L := L) hU
      (hasFrameKernels_of_span hs hY.1 hU) (he.comp _ (Subtype.val_injective (p := p)))
      (fun i => ⟨s i.val, i.property, (hv i.val).2.1⟩) hS hc (fun i => hl i.val i.property)
    refine finiteDimensional_of_finite_coordinates _ e p ?_ ?_
    · exact iSup_le fun _ _ hx => hd ⟨hx.2.1, hx.1⟩
    · intro i hi
      refine iSup_le fun t x hx => Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_
      have hr : SmoothEigenrow hs (normOneTangent hs hG ∘ Y) π₀ (e i) (s i) := (hv i).2.1.2
      exact hr.orthogonal (norm_canonicalL2RightAction hG) hx.2.2
        (fun hit => hi (show ‖(s i : ℂ)‖ ≤ L by rw [hit]; exact t.property))

end Langlands.TraceFormula.Ordinary
