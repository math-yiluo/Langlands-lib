import Langlands.TraceFormula.Ordinary.IsotypicExpansion
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.RealizedStandardTerms

/-! # Ordinary regular Weyl terms on the norm-one group -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 900000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi

universe w

private theorem trivial_of_realization {A E : Type*} [Group A] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ρ : Representation ℂ A E} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    {Δ : Subgroup A} (R : Realization ρ Δ) (z : A) (hz : z ∈ Subgroup.center A)
    (hΔ : z ∈ Δ) (x : E) : ρ z x = x := by
  have he : Set.EqOn (ρ z) id (R.forms : Set E) := by
    intro y hy
    let v : R.forms := ⟨y, hy⟩
    have h : R.eval ⟨ρ z y, R.invariant z y hy⟩ = R.eval v := by
      refine (R.equivariant z v).trans ?_
      apply Subtype.ext
      funext g
      change (R.eval v).val (g * z) = (R.eval v).val g
      rw [Subgroup.mem_center_iff.mp hz g]
      exact (R.eval v).property ⟨z, hΔ⟩ g
    exact congrArg Subtype.val (R.injective h)
  exact congrFun (Continuous.ext_on R.dense (continuous_of_norm_eq ρ hρ z) continuous_id he) x

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "Ad" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "Rat" => AdelicGroupPoints.rationalSubgroup F G
local notation "idAd" => MulEquiv.refl (AdelicGroupPoints F G)

variable {D : InductionData F G} {κ : Type w}
  {levi : κ → LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G)
    (MulEquiv.refl (AdelicGroupPoints F G))}
  (C : StandardTermsGeometry D (MulEquiv.refl (AdelicGroupPoints F G)) 1 1 levi)

/-- The specialization at the identity of the operators on geometric presentations.
The standard operator goes from the transported space back to the original one. -/
structure AtZero where
  conjugate : C.Conjugate
  source : C.Sources
  target : C.Targets
  transfer : ∀ i : Σ l, RegularClass (levi l), (C.P i.1).Space ≃ₗᵢ[ℂ] (C.Q i).Space
  realizes : ∀ i : Σ l, RegularClass (levi l),
    RealizesTransfer idAd 1 _ (C.trivial_ω i.1) i.2.rep 1 (source i.1).R (target i).R (transfer i)
  standard : ∀ i : Σ l, RegularClass (levi l), (C.Q i).Space ≃ₗᵢ[ℂ] (C.P i.1).Space
  intertwines : ∀ i, IsIntertwiner (characterTwist (target i).ρ 1)
    (characterTwist (source i.1).ρ 1) (standard i)
  atZero : ∀ i, (C.Q i).IsStandardAtZero (C.P i.1)
    (standard i).toContinuousLinearEquiv.toContinuousLinearMap

namespace AtZero

/-- Extract the ordinary choices from simultaneous realization, before making any selection. -/
theorem nonempty (h : RealizedStandardTermsStatement.{w}) : Nonempty (AtZero C) := by
  obtain ⟨hc, B, E, T, hT, I, hI, hs⟩ := h C
  exact ⟨⟨hc, B, E, T 1, hT 1, I, hI, fun i => (hs Measure.haar 1 (fun _ => ∅) i).1⟩⟩

def ofGeometry (h : RealizedStandardTermsStatement.{w}) : AtZero C :=
  Classical.choice (nonempty C h)

variable {C} (R : AtZero C)

/-- Assembly for comparison with the full adelic action. The selection is overwritten
when passing to a particular spectral label. -/
def full (dg : Measure Ad) : ProperTerms dg idAd 1 1 Rat levi
    (fun l => (C.P l).Space) (fun i => (C.Q i).Space) :=
  (C.data R.conjugate R.source R.target 1 R.transfer R.realizes (fun _ => ∅)).assemble
    dg R.standard R.intertwines

theorem commutes (i : Σ l, RegularClass (levi l)) (g : Ad) (x : (C.P i.1).Space) :
    (R.full Measure.haar).ρP i.1 g ((R.full Measure.haar).twistOp i x) =
      (R.full Measure.haar).twistOp i ((R.full Measure.haar).ρP i.1 g x) := by
  simpa only [adjoint_apply, MulEquiv.refl_apply, inv_one, one_mul, mul_one,
    MonoidHom.one_apply, Circle.coe_one, one_smul] using
    (R.full Measure.haar).twistCovariant_twistOp i g x

/-- The ordinary term with the unitary composite of transfer and standard intertwiner. -/
def properTerm (i : Σ l, RegularClass (levi l)) : TraceTerm.{0,0} H where
  E := (C.P i.1).Space
  ρ := ((R.full Measure.haar).ρP i.1).comp (H).subtype
  isometry g := (R.full Measure.haar).norm_ρP i.1 g.val
  continuous x := by
    change Continuous (fun g : H => characterTwist (R.source i.1).ρ 1 g.val x)
    simp only [characterTwist_apply, MonoidHom.one_apply, Circle.coe_one, one_smul]
    exact ((R.source i.1).right.continuous x).comp continuous_subtype_val
  U := (R.full Measure.haar).twistOp i
  commute g := R.commutes i g.val

theorem action (i : Σ l, RegularClass (levi l)) (g : H) (x : (C.P i.1).Space) :
    (R.properTerm i).ρ g x = (R.source i.1).ρ g.val x := by
  change characterTwist (R.source i.1).ρ 1 g.val x = _
  simp [characterTwist_apply]

theorem unitary (i : Σ l, RegularClass (levi l)) (x : (C.P i.1).Space) :
    (R.properTerm i).U x = R.standard i (R.transfer i x) := rfl

theorem central_rational (i : Σ l, RegularClass (levi l)) (z : H)
    (hz : z.val ∈ Subgroup.center Ad) (hr : z.val ∈ (levi i.1).MF)
    (x : (R.properTerm i).E) : (R.properTerm i).ρ z x = x :=
  trivial_of_realization ((R.full Measure.haar).norm_ρP i.1) ((R.full Measure.haar).RP i.1) z.val hz
    ((le_sup_left : (levi i.1).MF ≤ (levi i.1).MF ⊔ (levi i.1).UP) hr) x

theorem operator_apply (i : Σ l, RegularClass (levi l)) (dg : Measure H)
    [IsFiniteMeasureOnCompacts dg] (f : C_c(H, ℂ)) (x : (C.P i.1).Space) :
    (R.properTerm i).operator dg f x =
      ∫ g : H, f g • (R.source i.1).ρ g.val (R.standard i (R.transfer i x)) ∂dg := by
  change (∫ g : H, f g • (R.properTerm i).ρ g ((R.properTerm i).U x) ∂dg) = _
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  exact congrArg (f g • ·) (R.action i g (R.standard i (R.transfer i x)))

end AtZero

end Langlands.TraceFormula.Ordinary
