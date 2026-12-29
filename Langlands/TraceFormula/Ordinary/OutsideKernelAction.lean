import Langlands.TraceFormula.Ordinary.OutsideKernel
import Langlands.Analysis.ContinuousKernelHilbertSchmidt
import Langlands.Analysis.TraceClassKernelDiagonalProof

/-! # Integrated right translation of a scalar inducing section -/

noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
open Local.ConstantTerm

variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group M] [TopologicalSpace M] [T2Space M]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [MeasurableSpace M] [BorelSpace M]
  (I : IwasawaChart G M) (f : C_c(G, ℂ))
  (dm : Measure M) (du : Measure I.U) (dk : Measure I.K)
  [IsFiniteMeasureOnCompacts dm] [IsFiniteMeasureOnCompacts du] [IsFiniteMeasure dk]
  [SFinite dm] [SFinite du]

/-- The scalar transformation law on the inducing parabolic. -/
def Covariant (w : C(M, ℂ)) (φ : C(G, ℂ)) : Prop :=
  ∀ (m : M) (u : I.U) (g : G), φ (I.i m * u.val * g) = w m * φ g

/-- The action of the kernel on the restriction of a continuous inducing section. -/
theorem integral_section (dg : Measure G) [Measure.IsMulLeftInvariant dg]
    (hi : I.IsIwasawaMeasure dg dm (du.prod dk))
    (w : C(M, ℂ)) (φ : C(G, ℂ)) (hφ : Covariant I w φ) (k : I.K) :
    (∫ l : I.K, kernel I f dm du w (k, l) * φ l.val ∂dk) =
      ∫ g, f g * φ (k.val * g) ∂dg := by
  let F : (M × I.U) × I.K → ℂ := fun ((m, u), l) =>
    w m * f (k.val⁻¹ * (I.i m * u.val) * l.val) * φ l.val
  have hc : Continuous F := by unfold F; fun_prop
  have hs : HasCompactSupport F := by
    obtain ⟨s, hs, hz⟩ := support_box I f
    apply HasCompactSupport.intro (hs.prod isCompact_univ)
    rintro ⟨⟨m,u⟩, l⟩ hp
    simp only [F, hz m u (by simpa using hp) k l, mul_zero, zero_mul]
  have h := hc.integrable_of_hasCompactSupport hs (μ := (dm.prod du).prod dk)
  have hm : Measurable I.iwasawaMap := by unfold IwasawaChart.iwasawaMap; fun_prop
  have hh : Continuous (fun x : G => f (k.val⁻¹ * x) * φ (k.val * (k.val⁻¹ * x))) := by
    fun_prop
  rw [← integral_mul_left_eq_self (μ := dg) (fun g => f g * φ (k.val * g)) k.val⁻¹,
    show dg = _ from hi, integral_map hm.aemeasurable hh.aestronglyMeasurable,
    ← (measurePreserving_prodAssoc dm du dk).integral_comp']
  refine Eq.trans ?_ ((integral_prod_symm F h).symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards with l
    exact (integral_mul_const (φ l.val)
      (fun p : M × I.U => w p.1 * f (k.val⁻¹ * (I.i p.1 * p.2.val) * l.val))
      (μ := dm.prod du)).symm
  apply integral_congr_ae
  filter_upwards with p
  change F p = f (k.val⁻¹ * (I.i p.1.1 * p.1.2.val * p.2.val)) *
    φ (k.val * (k.val⁻¹ * (I.i p.1.1 * p.1.2.val * p.2.val)))
  rw [mul_inv_cancel_left, hφ, ← mul_assoc k.val⁻¹]
  dsimp [F]
  ring

/-- The compact picture operator on the entire scalar `L²` space. -/
def operator (w : C(M, ℂ)) : Lp ℂ 2 dk →L[ℂ] Lp ℂ 2 dk :=
  (ContinuousMap.toLp 2 dk ℂ).comp
    (continuousKernelProfile dk (kernel I f dm du w).toContinuousMap)

omit [SFinite dm] [SFinite du] in
theorem operator_apply (w : C(M, ℂ)) (v : Lp ℂ 2 dk) :
    (operator I f dm du dk w v : I.K → ℂ) =ᵐ[dk]
      fun k => ∫ l : I.K, kernel I f dm du w (k,l) * v l ∂dk := by
  let B := (kernel I f dm du w).toContinuousMap
  exact (ContinuousMap.coeFn_toLp (p := 2) (μ := dk) (𝕜 := ℂ)
    (continuousKernelProfile dk B v)).trans
      (Filter.Eventually.of_forall (continuousKernelProfile_apply dk B v))

theorem operator_section (dg : Measure G) [Measure.IsMulLeftInvariant dg]
    (hi : I.IsIwasawaMeasure dg dm (du.prod dk))
    (w : C(M, ℂ)) (φ : C(G, ℂ)) (hφ : Covariant I w φ)
    (v : Lp ℂ 2 dk) (hv : (v : I.K → ℂ) =ᵐ[dk] fun l => φ l.val) :
    (operator I f dm du dk w v : I.K → ℂ) =ᵐ[dk]
      fun k => ∫ g, f g * φ (k.val * g) ∂dg := by
  filter_upwards [operator_apply I f dm du dk w v] with k hk
  rw [hk, ← integral_section I f dm du dk dg hi w φ hφ k]
  exact integral_congr_ae (hv.mono fun l hl => congrArg (_ * ·) hl)

theorem trace (δ χ : C(M, ℂ)) (ht : IsTraceClass (operator I f dm du dk (δ * χ))) :
    operatorTrace (operator I f dm du dk (δ * χ)) =
      ∫ m, descend I f du dk δ m * χ m ∂dm := by
  let B := (kernel I f dm du (δ * χ)).toContinuousMap
  have hd := traceClassContinuousKernelDiagonal I.K dk _ (fun x y => B (x,y)) ht
    (B.memLp (p := 2) (μ := dk.prod dk) ℂ) (operator_apply I f dm du dk (δ * χ))
    (Filter.Eventually.of_forall fun _ => B.continuous.continuousAt)
  exact hd.2.trans (diagonal I f dm du dk δ χ)

end Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
