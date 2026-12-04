import Langlands.Analysis.Local.QuotientFactorizationProduct
import Langlands.BaseChange.RegularTransferMeasures
import Langlands.TraceFormula.PositivePowerMeasure
import Langlands.TraceFormula.TwistedOrbital

/-! # Twisted orbital integration along an inverted central factor -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Topology
open scoped CompactlySupported ENNReal
open Langlands.QuotientIntegration

namespace Langlands.TraceFormula

variable {G N Z : Type*} [Group G] [Group N] [CommGroup Z]
  [TopologicalSpace G] [TopologicalSpace N] [TopologicalSpace Z]
  (d : Z × N ≃ₜ* G) (θ : G →* G) (θN : N →* N)
  (hθ : ∀ (a : Z) (n : N), θ (d (a, n)) = d (a⁻¹, θN n))
  (δ : N) (δG : G) (hδ : δG = d (1, δ))

include hθ in
private theorem twistedConj_centralProduct (a : Z) (n : N) :
    twistedConj θ (d (a, n)) (d (1, δ)) =
      d (a⁻¹ * a⁻¹, twistedConj θN n δ) := by
  calc
    _ = d ((a, n)⁻¹ * (1, δ) * (a⁻¹, θN n)) := by
      simp only [twistedConj_apply, map_mul, map_inv, hθ]
    _ = _ := by
      change d (a⁻¹ * 1 * a⁻¹, n⁻¹ * δ * θN n) = _
      simp only [mul_one, twistedConj_apply]

set_option hygiene false in
local notation "J" => twistedCentralizer θN δ
set_option hygiene false in
local notation "C" => twistedCentralizer θ δG
set_option hygiene false in
local notation "i" => d.toMonoidHom.comp (MonoidHom.inr Z N)

include hθ hδ in
private theorem centralProduct_mem_twistedCentralizer (c : J) : d (1, c.val) ∈ C := by
  change twistedConj θ (d (1, c.val)) δG = δG
  rw [hδ, twistedConj_centralProduct d θ θN hθ δ, inv_one, one_mul]
  exact congrArg (fun x : N => d (1, x)) c.property

include hθ hδ in
/-- The second-factor inclusion of twisted centralizers in a central product. -/
private def twistedCentralizerCentralProductHom : J →* C where
  toFun c := ⟨d (1, c.val), centralProduct_mem_twistedCentralizer d θ θN hθ δ δG hδ c⟩
  map_one' := by
    apply Subtype.ext
    change d (1, 1) = 1
    rw [Prod.mk_one_one, map_one]
  map_mul' x y := by
    apply Subtype.ext
    change d (1, x.val * y.val) = d (1, x.val) * d (1, y.val)
    rw [← map_mul, Prod.mk_mul_mk, one_mul]

include hθ hδ in
/-- In a central product with inversion on the torsion-free central factor, the
twisted centralizer is carried by the other factor alone. -/
def twistedCentralizerCentralProductEquiv
    (hZ : ∀ a : Z, a⁻¹ * a⁻¹ = 1 → a = 1) : J ≃* C := by
  refine MulEquiv.ofBijective (twistedCentralizerCentralProductHom d θ θN hθ δ δG hδ) ⟨?_, ?_⟩
  · intro x y he
    apply Subtype.ext
    have h : d (1, x.val) = d (1, y.val) := congrArg Subtype.val he
    exact congrArg Prod.snd (d.injective h)
  · intro c
    obtain ⟨⟨a, n⟩, hp⟩ := d.surjective c.val
    have hc : twistedConj θ (d (a, n)) (d (1, δ)) = d (1, δ) := by
      rw [hp, ← hδ]
      exact c.property
    rw [twistedConj_centralProduct d θ θN hθ δ] at hc
    have hh := d.injective hc
    have h1 : a = 1 := hZ a (congrArg Prod.fst hh)
    refine ⟨⟨n, congrArg Prod.snd hh⟩, Subtype.ext ?_⟩
    change d (1, n) = c.val
    rw [← h1]
    exact hp

@[simp] theorem twistedCentralizerCentralProductEquiv_val
    (hZ : ∀ a : Z, a⁻¹ * a⁻¹ = 1 → a = 1) (c : J) :
    (twistedCentralizerCentralProductEquiv d θ θN hθ δ δG hδ hZ c : G) = d (1, c.val) := rfl

section Measure

variable [IsTopologicalGroup G] [IsTopologicalGroup N] [IsTopologicalGroup Z]
  [T2Space G] [T2Space N]
  [LocallyCompactSpace G] [LocallyCompactSpace N]
  [SecondCountableTopology G] [SecondCountableTopology N] [SecondCountableTopology Z]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace N] [BorelSpace N]
  [MeasurableSpace Z] [BorelSpace Z]
  [MeasurableSpace (LeftQuotient C)] [BorelSpace (LeftQuotient C)]
  [MeasurableSpace (LeftQuotient J)] [BorelSpace (LeftQuotient J)]
  (μG : Measure G) [μG.IsHaarMeasure] (μN : Measure N) [μN.IsHaarMeasure]
  (μZ : Measure Z) [SigmaFinite μZ]
  (μC : Measure C) [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
  (μJ : Measure J) [μJ.IsHaarMeasure] [μJ.IsMulRightInvariant]
  (νG : Measure (LeftQuotient C)) (νN : Measure (LeftQuotient J))

set_option hygiene false in
local notation "E" => twistedCentralizerCentralProductEquiv d θ θN hθ δ δG hδ

/-- The full twisted orbital integral is the orbital integral on the second factor
of the central average with Haar pushed by `a ↦ a⁻¹ * a⁻¹`. The quotient measures
are compatible with the same centralizer measure under the centralizer isomorphism. -/
theorem twistedOrbitalIntegral_centralProduct
    (hZ : ∀ a : Z, a⁻¹ * a⁻¹ = 1 → a = 1) (hθc : Continuous θ) (hθNc : Continuous θN)
    (hd : MeasurePreserving d (μZ.prod μN) μG)
    (hE : MeasurePreserving (E hZ) μJ μC)
    (hνG : IsCompatible C μG μC νG) (hνN : IsCompatible J μN μJ νN)
    (f : C_c(G, ℂ)) (hf : Integrable (twistedOrbitFunction θ δG f) νG) :
    twistedOrbitalIntegral θ δG νG f =
      twistedOrbitalIntegral θN δ νN
        (fun n => ∫ a, f (d (a, n)) ∂Measure.map (fun a : Z => a⁻¹ * a⁻¹) μZ) := by
  let k : Z → G := fun a => d (a, 1)
  let e := E hZ
  have he (c : J) : (e c : G) = i c.val :=
    twistedCentralizerCentralProductEquiv_val d θ θN hθ δ δG hδ hZ c
  let q := quotientFactorizationProductMap C J i e he k
  have hi : Continuous (i : N → G) := d.continuous.comp (continuous_const.prodMk continuous_id)
  have hk : Continuous k := d.continuous.comp (continuous_id.prodMk continuous_const)
  have hq : Measurable q :=
    (continuous_quotientFactorizationProductMap C J i e he k hi hk).measurable
  have hmul (a : Z) (n : N) : i n * k a = d (a, n) := by
    change d (1, n) * d (a, 1) = _
    rw [← map_mul]
    simp
  have hprod :
      (μN.prod μZ).map (fun p : N × Z => i p.1 * k p.2) = (1 : ℝ≥0∞) • μG := by
    simp_rw [hmul]
    change (μN.prod μZ).map (d ∘ Prod.swap) = _
    rw [← Measure.map_map hd.measurable measurable_swap, Measure.prod_swap, hd.map_eq, one_smul]
  have hC := isClosed_twistedCentralizer θ hθc δG
  have hJ := isClosed_twistedCentralizer θN hθNc δ
  let : T2Space (LeftQuotient J) := leftQuotient_t2Space J hJ
  let : LocallyCompactSpace (LeftQuotient J) := leftQuotient_locallyCompactSpace J
  let : SecondCountableTopology (LeftQuotient J) :=
    (leftQuotient_isOpenQuotientMap J).secondCountableTopology
  let : νN.Regular := hνN.regular
  obtain ⟨ρ, -, hρ, -⟩ := exists_continuous_isNormalizingFunction C hC μC
  have hqMP : MeasurePreserving q (νN.prod μZ) νG := by
    refine ⟨hq, ?_⟩
    simpa only [one_smul] using IsCompatible.map_quotientFactorizationProduct C J i e he k
      hC hJ hi hk hE hνG hνN μZ 1 hprod (fun g => (ρ g : ℝ≥0∞)) hρ
  let g := twistedOrbitFunction θ δG f
  have hgInt : Integrable g (Measure.map q (νN.prod μZ)) := by
    rw [hqMP.map_eq]
    exact hf
  have hgi : Integrable (g ∘ q) (νN.prod μZ) :=
    (integrable_map_measure hgInt.aestronglyMeasurable hq.aemeasurable).mp hgInt
  change (∫ x, g x ∂νG) = _
  calc
    _ = ∫ p, g (q p) ∂νN.prod μZ := by
      rw [← hqMP.map_eq, integral_map hq.aemeasurable hgInt.aestronglyMeasurable]
    _ = ∫ y, ∫ a, g (q (y, a)) ∂μZ ∂νN := integral_prod _ hgi
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        induction y using Quotient.inductionOn with
        | h n =>
          change (∫ a, f (twistedConj θ (i n * k a) δG) ∂μZ) =
            ∫ a, f (d (a, twistedConj θN n δ)) ∂Measure.map (fun b : Z => b⁻¹ * b⁻¹) μZ
          simp_rw [hmul, hδ, twistedConj_centralProduct d θ θN hθ δ]
          have hcont : Continuous fun a : Z => f (d (a, twistedConj θN n δ)) :=
            f.continuous.comp (d.continuous.comp (continuous_id.prodMk continuous_const))
          have hφ : AEMeasurable (fun b : Z => b⁻¹ * b⁻¹) μZ :=
            (continuous_inv.mul continuous_inv).aemeasurable
          rw [integral_map hφ hcont.aestronglyMeasurable]

/-- In real logarithmic coordinates the full orbital integral is `2⁻ʳ` times the
orbital integral of the average in the original central Haar measure. -/
theorem twistedOrbitalIntegral_centralProduct_log
    {I : Type*} [Fintype I] [MeasurableSpace (Multiplicative (I → ℝ))]
    [BorelSpace (Multiplicative (I → ℝ))] [LocallyCompactSpace Z]
    (l : Z ≃ₜ* Multiplicative (I → ℝ))
    [μZ.IsHaarMeasure] [μZ.IsInvInvariant]
    (hZ : ∀ a : Z, a⁻¹ * a⁻¹ = 1 → a = 1) (hθc : Continuous θ) (hθNc : Continuous θN)
    (hd : MeasurePreserving d (μZ.prod μN) μG)
    (hE : MeasurePreserving (E hZ) μJ μC)
    (hνG : IsCompatible C μG μC νG) (hνN : IsCompatible J μN μJ νN)
    (f : C_c(G, ℂ)) (hf : Integrable (twistedOrbitFunction θ δG f) νG) :
    twistedOrbitalIntegral θ δG νG f =
      ((2 : ℝ) ^ Fintype.card I)⁻¹ •
        twistedOrbitalIntegral θN δ νN (fun n => ∫ a, f (d (a, n)) ∂μZ) := by
  rw [twistedOrbitalIntegral_centralProduct d θ θN hθ δ δG hδ μG μN μZ μC μJ νG νN
    hZ hθc hθNc hd hE hνG hνN f hf]
  let c : ℝ := ((2 : ℝ) ^ Fintype.card I)⁻¹
  have hpow : (fun a : Z => a⁻¹ * a⁻¹) = (fun a : Z => a ^ 2) ∘ Inv.inv := by
    funext a
    exact (pow_two a⁻¹).symm
  have hmap : Measure.map (fun a : Z => a⁻¹ * a⁻¹) μZ = ENNReal.ofReal c • μZ := by
    rw [hpow, ← Measure.map_map (continuous_pow 2).measurable measurable_inv, Measure.map_inv_eq_self,
      map_pow_haar l (l := 2) (by decide : (2 : ℕ) ≠ 0) μZ,
      Module.finrank_fintype_fun_eq_card]
    change ENNReal.ofReal |c| • μZ = ENNReal.ofReal c • μZ
    rw [abs_of_nonneg (by dsimp [c]; positivity)]
  let favg (n : N) := ∫ a, f (d (a, n)) ∂μZ
  have heq : (fun n => ∫ a, f (d (a, n)) ∂Measure.map (fun a : Z => a⁻¹ * a⁻¹) μZ) =
      fun n => c • favg n := by
    funext n
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (by dsimp [c]; positivity)]
  rw [heq]
  change (∫ x, twistedOrbitFunction θN δ (fun n => c • favg n) x ∂νN) =
    c • ∫ x, twistedOrbitFunction θN δ favg x ∂νN
  rw [← integral_smul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    induction x using Quotient.inductionOn
    rfl

end Measure
end Langlands.TraceFormula
