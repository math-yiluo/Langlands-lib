import Langlands.TraceFormula.Ordinary.OutsideKernelHecke
import Langlands.TraceFormula.Ordinary.OutsideSplitTrace
import Langlands.TraceFormula.Ordinary.OutsideSplitTotal

/-! # Compact picture traces induced from adelic split torus classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.GMFamily
open scoped CategoryTheory.MonObj CompactlySupported RealInnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
open Local.ConstantTerm InducingKernel OutsideSplitting

universe w

section NumberField

variable {K : Type} [Field K] [NumberField K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
local notation "A" => AdelicGroupPoints K (group K)
variable (I : IwasawaChart (AdelicGroupPoints K G) (AdelicGroupPoints K (group K)))
  (C : TestCompacts K G)
  (f : C.ordinary.space) (du : Measure I.U) (dk : Measure I.K)
  [IsFiniteMeasureOnCompacts du] [IsFiniteMeasure dk] [SFinite du]
  (δ : C(AdelicGroupPoints K (group K), ℂ))

/-- Full compact picture operator for the inducing character twisted by a norm power. -/
def inducedOp (χ : HeckeCharacter K) (x : ℝ) : Lp ℂ 2 dk →L[ℂ] Lp ℂ 2 dk :=
  InducingKernel.operator I (adelicTest C f) (Measure.haar : Measure A) du dk
    (δ * (⟨onAdeles (twist χ x), continuous_onAdeles _⟩ : C(A, ℂ)))

variable (hK : ∀ k : I.K, infinite K G k.val ∈ C.K)

include hK in
theorem inducedOp_trace (χ : HeckeCharacter K) (x : ℝ) :
    IsTraceClass (inducedOp I C f du dk δ χ x) ∧
    operatorTrace (inducedOp I C f du dk δ χ x) =
      testTransform χ (descend I (adelicTest C f) du dk δ) x :=
  trace_ordinary I C f (Measure.haar : Measure A) du dk hK δ
    ⟨onAdeles (twist χ x), continuous_onAdeles _⟩

variable (D : DiscreteComponent.{w} K (group K)) {t : ℝ}

include hK in
theorem inducedOp_character (π : D.support t) (x : ℝ) :
    operatorTrace (inducedOp I C f du dk δ (orbitCharacter D π) x) =
      (UnitaryClass.ofModel (twistedModel π.val x)).character Measure.haar
        (descend I (adelicTest C f) du dk δ) :=
  (inducedOp_trace I C f du dk δ hK _ x).2.trans
    (twistedModel_trace π.val (occurs_main D π.property) x _).2.symm

include hK in
theorem inducedOp_integrable (π : D.support t) (V : Finset (FinitePlace K))
    {L : Submodule ℝ ℝ} (hL : L ∈ leviSpaces roots axis)
    (hs : IsAdelicSmoothFunction K (group K) (descend I (adelicTest C f) du dk δ))
    (ν : Measure ↥(axis ⊓ Lᗮ)) [ν.IsAddHaarMeasure] :
    Integrable (fun x : ↥(axis ⊓ Lᗮ) => radiusWeight D t V L π x *
      operatorTrace (inducedOp I C f du dk δ (orbitCharacter D π) x.val)) ν := by
  simp_rw [fun x => (inducedOp_trace I C f du dk δ hK (orbitCharacter D π) x).2]
  exact integrable_outsideAt D π.property V hL hs (CompactlySupportedContinuousMap.hasCompactSupport _)
    ν

end NumberField

/-- A smooth compact test on this rational torus satisfies the ordinary Hecke bounds. -/
theorem rational_ordinary (D : TestCompacts ℚ (group ℚ))
    (g : C_c(AdelicGroupPoints ℚ (group ℚ), ℂ))
    (hg : IsAdelicSmoothFunction ℚ (group ℚ) g) : (⇑g) ∈ D.ordinary.space := by
  obtain ⟨U, hu, hr⟩ := hg.2.2
  let L : OpenSubgroup (FiniteAdelicGroupPoints ℚ (group ℚ)) := ⟨U,hu⟩
  let : Finite D.ordinary.K := finite_infinite_compact _ D.compact
  refine ⟨hg, ⟨tsupport g, g.hasCompactSupport, ?_⟩, ?_,
    ⟨⊤, inferInstance, L ⊓ D.Kf, inf_le_right⟩, fun _ => Submodule.mem_top,
    fun _ => Submodule.mem_top, ?_, ?_⟩
  · exact fun x hx => ⟨x, subset_tsupport g hx, 1, mul_one x⟩
  · intro x z
    have hz : z.val = 1 := z.property
    change g (x * z.val) = g x * ((1 : ℂˣ)⁻¹ : ℂˣ).val
    simp [hz]
  · intro l hl x
    have he : ofFinite ℚ (group ℚ) l * x = x * ofFinite ℚ (group ℚ) l :=
      (adelicCoordinate ℚ).injective (by rw [map_mul, map_mul, mul_comm])
    rw [he]
    exact hr l hl.1 x
  · exact fun l hl x => hr l hl.1 x

section Rational

variable {G : GroupScheme (Spec (CommRingCat.of ℚ))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (I : IwasawaChart (AdelicGroupPoints ℚ G) (AdelicGroupPoints ℚ (group ℚ)))
  (C : TestCompacts ℚ G) (f : C.ordinary.space) (du : Measure I.U) (dk : Measure I.K)
  [IsFiniteMeasureOnCompacts du] [IsFiniteMeasure dk] [SFinite du]
  (δ : C(AdelicGroupPoints ℚ (group ℚ), ℂ)) (D : DiscreteComponent.{w} ℚ (group ℚ))
  {L : Submodule ℝ ℝ} (ν : Measure ↥(axis ⊓ Lᗮ))
  (r : ∀ t : ℝ, D.support t → ↥(axis ⊓ Lᗮ) → ℂ)
  (hK : ∀ k : I.K, infinite ℚ G k.val ∈ C.K)
  (hs : IsAdelicSmoothFunction ℚ (group ℚ) (descend I (adelicTest C f) du dk δ))

/-- A term of the outside sum with the compact picture operator trace. -/
def inducedTerm (p : Σ t : ℝ, D.support t) (x : ↥(axis ⊓ Lᗮ)) : ℂ :=
  D.data.aDisc p.2.val * (r p.1 p.2 x *
    operatorTrace (inducedOp I C f du dk δ (orbitCharacter D p.2) x.val))

include hK in
theorem inducedTerm_eq :
    inducedTerm I C f du dk δ D r = totalTerm D
      ⟨_, rational_ordinary D.A.D _ hs⟩ r := by
  funext p x
  unfold inducedTerm
  rw [(inducedOp_trace I C f du dk δ hK _ _).2]
  rfl

variable [ν.IsAddHaarMeasure] {V T : Finset (FinitePlace ℚ)}

include hK hs in
theorem inducedTerm_absolute (V : Finset (FinitePlace ℚ)) (hL : L ∈ leviSpaces roots axis) :
    let a := inducedTerm I C f du dk δ D (fun t => radiusWeight D t V L)
    Summable (fun p => ∫ x, ‖a p x‖ ∂ν) ∧ Integrable (fun x => ∑' p, a p x) ν ∧
      (∫ x, ∑' p, a p x ∂ν) = ∑' p, ∫ x, a p x ∂ν := by
  rw [inducedTerm_eq I C f du dk δ D _ hK hs]
  exact totalWeight_absolute D _ ν V hL

include hK hs in
theorem inducedChange_absolute (i : V ⊆ T) (hL : L ∈ leviSpaces roots axis)
    {M B : Submodule ℝ ℝ} (hm : M ∈ leviSpaces (subsystem roots L) axis)
    (hb : B ∈ leviSpaces (subsystem roots L) axis) :
    let a := inducedTerm I C f du dk δ D (fun t => changeWeight D t V T L M B)
    Summable (fun p => ∫ x, ‖a p x‖ ∂ν) ∧ Integrable (fun x => ∑' p, a p x) ν ∧
      (∫ x, ∑' p, a p x ∂ν) = ∑' p, ∫ x, a p x ∂ν := by
  rw [inducedTerm_eq I C f du dk δ D _ hK hs]
  exact totalChange_absolute D _ ν i hL hm hb

include hK hs in
theorem inducedTerm_split (i : V ⊆ T) (hL : L ∈ leviSpaces roots axis) :
    (∑' p, ∫ x, inducedTerm I C f du dk δ D (fun t => radiusWeight D t V L) p x ∂ν) =
      ∑ M ∈ leviSpaces (subsystem roots L) axis, ∑ B ∈ leviSpaces (subsystem roots L) axis,
        ∑' p, ∫ x, inducedTerm I C f du dk δ D (fun t => changeWeight D t V T L M B) p x ∂ν := by
  simp_rw [fun r => inducedTerm_eq I C f du dk δ D r hK hs]
  exact totalPairing_split D _ ν i hL

end Rational

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
