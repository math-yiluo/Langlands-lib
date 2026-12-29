import Langlands.TraceFormula.Ordinary.SectionRank
import Langlands.Analysis.OperatorTraceFiniteCompression

/-! # Uniform trace pairing on unitary twists of a section model -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3200000

open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped Classical InnerProductSpace CompactlySupported

namespace Langlands.Analysis.OperatorIdeals

/-- A bound by rank times a bound on the operator norm. -/
theorem HasTracePairingBound.of_finrank_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (S : E →L[ℂ] E)
    [FiniteDimensional ℂ S.range] {n : ℕ} (hn : Module.finrank ℂ S.range ≤ n)
    {c : ℝ} (hc : 0 ≤ c) (hs : ∀ x, ‖S x‖ ≤ c * ‖x‖) :
    HasTracePairingBound S (n * c) := by
  let U := S.range
  let p : E →L[ℂ] U := S.codRestrict U (fun x => ⟨x,rfl⟩)
  let b := stdOrthonormalBasis ℂ U
  refine ⟨(operatorTrace_finite_compression U.subtypeL p).1, by positivity, fun T => ?_⟩
  let i := T.comp U.subtypeL
  change ‖operatorTrace (i.comp p)‖ ≤ _
  rw [(operatorTrace_finite_compression i p).2, operatorTrace_eq_sum_diagonal b]
  calc
    _ ≤ ∑ j, ‖⟪b j, (p.comp i) (b j)⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin (Module.finrank ℂ U), c * ‖T‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      apply (norm_inner_le_norm _ _).trans
      rw [b.orthonormal.1 j, one_mul]
      change ‖S (T (b j).val)‖ ≤ _
      apply (hs _).trans
      apply mul_le_mul_of_nonneg_left _ hc
      have he : ‖(b j).val‖ = 1 := b.orthonormal.1 j
      simpa only [he, mul_one] using T.le_opNorm (b j).val
    _ = ‖T‖ * ((Module.finrank ℂ U : ℝ) * c) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hc)
      (norm_nonneg _)

end Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary

universe v w

namespace InducingSections

variable {M H : Type} [Group M] [Group H] [TopologicalSpace M] [TopologicalSpace H]
  {i : M →* H} {π : UnitaryClass.{0,w} M} (R : InducingSections.{v,w} i π)
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  (dg : Measure H) [IsFiniteMeasureOnCompacts dg]

/-- The action estimate depends only on the test and its Haar measure. -/
theorem norm_action_le (f : C_c(H, ℂ)) (v : R.E) :
    ‖R.action dg f v‖ ≤ (∫ y, ‖f y‖ ∂dg) * ‖v‖ := by
  rw [R.action_apply]
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_smul, R.norm, integral_mul_const, le_refl]

end InducingSections

namespace LeviInputs.Level.SectionFamily.CompactModel

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {N M : S.Levi} {h : M ≤ N}
  {A : SectionFamily.{v,w} C N} (U : A.CompactModel M h)
  (π : (C.component M).unrestricted t) (g : (B.group N).A.D.normOne)

/-- Dimension of the sampling space times the integral of the absolute test. -/
def pairingBound : ℝ :=
  let n := ((B.group N).A.D.exists_samples g).choose
  let b := ((B.group N).A.D.exists_profileBound (B.between h) (C.component M) U.compatible g).choose
  (Module.finrank ℂ (Fin n → (C.component M).profileVectors b π) : ℝ) *
    ∫ y, ‖g.val y‖ ∂(C.component N).dg

/-- The same constant controls all trace pairings along the relative twist axis. -/
theorem uniform (hp : (C.component M).FiniteProfiles t) (η : L.RelativeTwists h) :
    HasTracePairingBound (((A.family M h).op π η).action g) (U.pairingBound π g) := by
  obtain ⟨p,hs⟩ := ((B.group N).A.D.exists_samples g).choose_spec
  have hb := ((B.group N).A.D.exists_profileBound (B.between h) (C.component M)
    U.compatible g).choose_spec
  let R := A.model M h π η
  obtain ⟨hf,hr⟩ := R.rank_bound (π := π) (C.component N).dg hs hb hp
    (U.smooth π η g) (U.determined π η)
  exact HasTracePairingBound.of_finrank_le (R.action (C.component N).dg g.val) hr
    (integral_nonneg fun _ => norm_nonneg _) (R.norm_action_le _ g.val)

/-- In particular one obtains a uniform bound for each differentiated level test. -/
theorem uniform_level (hp : (C.component M).FiniteProfiles t) (σ : C.Spherical M)
    (f : L.Tests N) (η : L.RelativeTwists h) :
    HasTracePairingBound ((A.system.atLevel M h σ.val η).action f)
      (U.pairingBound ⟨σ.val.val, σ.val.property.1⟩ ((L.atLevi N).lift f)) :=
  U.uniform _ _ hp η

end LeviInputs.Level.SectionFamily.CompactModel
end Langlands.TraceFormula.Ordinary
