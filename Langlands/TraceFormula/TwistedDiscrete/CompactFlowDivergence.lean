import Langlands.Analysis.Local.CompactFactorizationRightModular
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Divergence of a family of right flows in compact coordinates -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory MeasureTheory.Measure Topology Filter Set
open scoped ENNReal

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

section Flow
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Continuous functions representing a function and its derivative along
right translates by a fixed curve. -/
def HasRightFlowDerivative (c : ℝ → G) (f d : G → ℝ) : Prop :=
  Continuous f ∧ Continuous d ∧ ∀ (g : G) (s : ℝ),
    HasDerivAt (fun t => f (g * c t)) (d (g * c s)) s

theorem HasRightFlowDerivative.mul {c : ℝ → G} {f d u v : G → ℝ}
    (hf : HasRightFlowDerivative c f d) (hu : HasRightFlowDerivative c u v) :
    HasRightFlowDerivative c (fun g => f g * u g) (fun g => d g * u g + f g * v g) :=
  ⟨hf.1.mul hu.1, (hf.2.1.mul hu.1).add (hf.1.mul hu.2.1), fun g s =>
    (hf.2.2 g s).mul (hu.2.2 g s)⟩

end Flow

variable {G P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [LocallyCompactSpace P] [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P]
  {ι : P →* G} {K : Subgroup G}
  (hι : IsClosedEmbedding ι) (hK : IsCompact (K : Set G))
  (hPK : ∀ g : G, ∃ q : P, ∃ k ∈ K, ι q * k = g)
  (μ : Measure G) [IsHaarMeasure μ] [IsMulRightInvariant μ]
  (ν : Measure K) [IsHaarMeasure ν]
include hι hK hPK μ

/-- The signed version of right invariance of the compact modular integral. -/
theorem integral_compact_mul_right_modular {f : G → ℝ} (hf : Continuous f)
    (he : ∀ p g, f (ι p * g) = (modularCharacter p : ℝ) * f g) (x : G) :
    ∫ k : K, f (k.val * x) ∂ν = ∫ k : K, f k.val ∂ν := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : BorelSpace K := inferInstanceAs (BorelSpace (K : Set G))
  have hp (u : G → ℝ) (hu : Continuous u)
      (heq : ∀ p g, u (ι p * g) = (modularCharacter p : ℝ) * u g) :
      ∫⁻ k : K, ENNReal.ofReal (u (k.val * x)) ∂ν = ∫⁻ k : K, ENNReal.ofReal (u k.val) ∂ν := by
    refine CompactFactorization.lintegral_compact_mul_right_of_modular_hom ι hι K hK hPK μ ν
      (fun g => ENNReal.ofReal (u g)) hu.measurable.ennreal_ofReal ?_ x
    intro p g
    rw [heq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
  have h1 : Integrable (fun k : K => f k.val) ν :=
    (hf.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun k : K => f (k.val * x)) ν :=
    (hf.comp (continuous_subtype_val.mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part h2,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part h1, hp f hf he,
    hp (fun g => -f g) hf.neg (fun p g => by rw [he, mul_neg])]

/-- A right derivative of a modular function integrates to zero on the compact factor. -/
theorem HasRightFlowDerivative.integral_zero {f d : G → ℝ} {c : ℝ → G}
    (hf : HasRightFlowDerivative c f d) (hc : Continuous c) (hc0 : c 0 = 1)
    (he : ∀ p g, f (ι p * g) = (modularCharacter p : ℝ) * f g) (x : G) :
    ∫ k : K, d (k.val * x) ∂ν = 0 := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : BorelSpace K := inferInstanceAs (BorelSpace (K : Set G))
  let u (s : ℝ) (k : K) := f (k.val * x * c s)
  let v (s : ℝ) (k : K) := d (k.val * x * c s)
  have hu (s : ℝ) : Continuous (u s) :=
    hf.1.comp ((continuous_subtype_val.mul continuous_const).mul continuous_const)
  have hv : Continuous (fun p : ℝ × K => v p.1 p.2) := hf.2.1.comp
    (((continuous_subtype_val.comp continuous_snd).mul continuous_const).mul (hc.comp continuous_fst))
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := K))).exists_bound_of_continuousOn hv.continuousOn
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := u) (F' := v)
    (bound := fun _ => C) (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one)
    (Eventually.of_forall fun s => (hu s).aestronglyMeasurable)
    ((hu 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hv.comp (continuous_const.prodMk continuous_id) : Continuous (v 0)).aestronglyMeasurable
    (Eventually.of_forall fun k s hs => hC (s, k) ⟨hs, mem_univ _⟩) (integrable_const C)
    (Eventually.of_forall fun k s _ => hf.2.2 (k.val * x) s)).2
  have ht : (fun s => ∫ k, u s k ∂ν) = fun _ => ∫ k : K, f k.val ∂ν := by
    funext s
    simp only [u, mul_assoc]
    exact integral_compact_mul_right_modular hι hK hPK μ ν hf.1 he _
  rw [ht] at hd
  simpa only [v, hc0, mul_one] using hd.unique (hasDerivAt_const (0 : ℝ) _)

include ν in
/-- If a positive modular density times the divergence defect is an
eigenfunction of the vector field with the prescribed eigenvalue, the
defect vanishes everywhere. -/
theorem divergence_eq_neg_of_modular {I : Type*} [Fintype I] {c : I → ℝ → G}
    {b d w : I → G → ℝ} {W δ : G → ℝ} {a : ℝ}
    (hc : ∀ i, Continuous (c i)) (hc0 : ∀ i, c i 0 = 1)
    (hb : ∀ i, HasRightFlowDerivative (c i) (b i) (d i))
    (hw : ∀ i, HasRightFlowDerivative (c i) W (w i))
    (hinv : ∀ i p g, b i (ι p * g) = b i g)
    (hmod : ∀ p g, W (ι p * g) = (modularCharacter p : ℝ) * W g)
    (hpos : ∀ g, 0 < δ g) (hW : ∀ g, W g = δ g * ((∑ i, d i g) + a))
    (heig : ∀ g, (∑ i, b i g * w i g) = a * W g) (x : G) :
    (∑ i, d i x) = -a := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : BorelSpace K := inferInstanceAs (BorelSpace (K : Set G))
  let F (i : I) (k : K) := d i (k.val * x) * W (k.val * x) + b i (k.val * x) * w i (k.val * x)
  have hF (i : I) : Continuous (F i) :=
    ((hb i).mul (hw i)).2.1.comp (continuous_subtype_val.mul continuous_const)
  have hint (i : I) : ∫ k, F i k ∂ν = 0 := by
    refine ((hb i).mul (hw i)).integral_zero hι hK hPK μ ν (hc i) (hc0 i) ?_ x
    intro p g
    rw [hinv, hmod, mul_left_comm]
  have hsum : ∫ k, ∑ i, F i k ∂ν = 0 := by
    rw [integral_finsetSum _ (f := F) (fun i _ =>
      (hF i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact Finset.sum_eq_zero fun i _ => hint i
  have hsq (k : K) :
      (∑ i, F i k) = δ (k.val * x) * ((∑ i, d i (k.val * x)) + a) ^ 2 := by
    simp only [F, Finset.sum_add_distrib, ← Finset.sum_mul, heig, hW]
    ring
  have hnn : 0 ≤ fun k => ∑ i, F i k := fun k =>
    le_trans (mul_nonneg (hpos _).le (sq_nonneg _)) (hsq k).symm.le
  have hcont : Continuous (fun k => ∑ i, F i k) := continuous_finsetSum _ fun i _ => hF i
  have hae := (integral_eq_zero_iff_of_nonneg hnn
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := ν))).mp hsum
  have hz : (∑ i, F i 1) = 0 := congrFun (Measure.eq_of_ae_eq hae hcont continuous_const) 1
  rw [hsq, Subgroup.coe_one, one_mul] at hz
  exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (hpos x).ne'))

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
