import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedTransferStatement
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedRealizationStatement
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedTransportNormStatement
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.DiscreteTransportStatement
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.LeviSplitCharacterStatement
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferExtensionStatement
import Langlands.GroupScheme.Rational.AffineGeometricUnipotentRadical
import Langlands.Global.AdelicIwasawaHeight
import Langlands.Global.AdelicIntertwiningAutomorphyReduction

/-! # Comparing the evaluation graphs at the rational normalizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open InducingParabolic

section
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M)

private theorem inducingSubgroup_le_normOne :
    parabolicQuotientSubgroup F X.p X.iU X.l ≤ normOneSubgroup F G := by
  apply sup_le
  · rintro _ ⟨u, rfl⟩
    apply (characterLog_eq_zero_iff F G _).mp
    change characterLog F G (AdelicGroupPoints.map F X.U G (X.iU ≫ X.p) u) = 0
    rw [characterLog_map, characterLog_eq_zero_of_isUnipotent
      X.hUR.isGeometricUnipotentRadical.2.2.2.1, map_zero]
  · rintro _ ⟨r, rfl⟩
    apply (characterLog_eq_zero_iff F G _).mp
    change characterLog F G (AdelicGroupPoints.map F M G (X.l ≫ X.p) (rational F M r)) = 0
    rw [map_rational_eq_rational, characterLog_rational]

private theorem realizedAction_nonempty (h : InducedRealizationStatement)
    (ξ : AdelicGroupPoints F G →* Circle) (hc : Continuous ξ)
    (hξ : ∀ g ∈ normOneSubgroup F G, ξ g = 1)
    (Γ : Subgroup (AdelicGroupPoints F G)) (hΓ : Γ = parabolicQuotientSubgroup F X.p X.iU X.l) :
    Nonempty (X.RealizedAction ξ Γ) := by
  obtain ⟨-, ⟨ρ, hρ⟩, model⟩ := h F G X
  have htriv : ∀ x ∈ Γ, ξ x = 1 := fun x hx => hξ x (inducingSubgroup_le_normOne X (hΓ ▸ hx))
  obtain ⟨⟨R, hR⟩, _, _, hm⟩ := model hρ ξ hc Γ hΓ htriv
  exact ⟨⟨ρ, hρ, R, hR, hm⟩⟩

private theorem evaluation_norm_iff {Γ : Subgroup (AdelicGroupPoints F G)}
    {ξ : AdelicGroupPoints F G →* Circle} (B : X.RealizedAction ξ Γ)
    (v : AdelicGroupPoints F G → ℂ) (t : ℝ) :
    (∃ x : B.R.forms, (B.R.eval x).val = (fun g => (ξ g : ℂ) * v g) ∧ ‖x.val‖ = t) ↔
    (∃ h : X.Space, X.IsSection h v ∧ ‖h‖ = t) := by
  constructor
  · rintro ⟨x, he, hn⟩
    exact ⟨x.val, (B.model.graph _ _).mp ⟨x, rfl, he⟩, hn⟩
  · rintro ⟨h, hv, hn⟩
    obtain ⟨x, hx, he⟩ := (B.model.graph _ _).mpr hv
    exact ⟨x, he, hx.symm ▸ hn⟩

end

set_option maxHeartbeats 1200000 in
/-- The two evaluation graphs determine the transfer at `d` with its norm.
The extension and the translation on the target then give every `a`. -/
theorem inducedTransfer_of_sections (model : InducedRealizationStatement)
    (transportNorm : InducedTransportNormStatement) (discrete : DiscreteTransportStatement)
    (levi : LeviSplitCharacterStatement) (extend : TransferExtensionStatement.{0, 0}) :
    InducedTransferStatement := by
  intro F _ _ G _ _ _ D M _ _ X Y θ d H Γ hΓ ω ξ hω hrat cω cξ hξ law
  let τ := adjoint θ d
  let χ := (ξ * ω) / ξ.comp τ.toMonoidHom
  have hχ (x) : χ x = (ξ x * ω x) / ξ (τ x) := rfl
  have ct : Continuous τ := by
    rw [show (⇑τ) = ⇑(AdelicGroupPoints.map F G G H.ambient.hom) from (funext H.adelic).symm]
    exact (AdelicGroupPoints.map F G G H.ambient.hom).continuous
  have cc : Continuous χ := (cξ.mul cω).div' (cξ.comp ct)
  have cA : ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G, χ z = 1 := by
    intro z hz
    exact div_eq_one.mpr (law z hz).symm
  have cR : ∀ z ∈ AdelicGroupPoints.rationalSubgroup F G, χ z = 1 := by
    intro z hz
    rw [hχ, hrat z hz, hξ z (rationalSubgroup_le_normOneSubgroup F G hz), one_mul]
    obtain ⟨r, rfl⟩ := hz
    rw [show τ _ = _ from (H.adelic _).symm, map_rational_eq_rational,
      hξ _ (rationalSubgroup_le_normOneSubgroup F G ⟨_, rfl⟩), div_one]
  have cAR : ∀ z ∈ RestrictionSplitCentre.canonicalRationalSubgroup F G, χ z = 1 := by
    have hk : RestrictionSplitCentre.canonicalRationalSubgroup F G ≤ χ.ker :=
      sup_le (fun z hz => cA z hz) (fun z hz => cR z hz)
    exact fun z hz => hk hz
  have cM : ∀ b ∈ RestrictionSplitCentre.canonicalSubgroup F M,
      χ (AdelicGroupPoints.map F M G (X.l ≫ X.p) b) = 1 :=
    levi F G X.P M X.A X.p X.l X.a X.r D.hG X.hA X.hT χ 1 cA
  have hQ : Γ.map τ.toMonoidHom = parabolicQuotientSubgroup F Y.p Y.iU Y.l := by
    rw [hΓ]; exact (transportNorm F G X Y τ H).2.1.symm
  have cP : ∀ g ∈ parabolicQuotientSubgroup F X.p X.iU X.l, χ g = 1 := by
    intro g hg
    have hg' : g ∈ Γ := hΓ.symm ▸ hg
    have ht : τ g ∈ Γ.map τ.toMonoidHom := ⟨g, hg', rfl⟩
    rw [hχ, hω _ hg', hξ _ (inducingSubgroup_le_normOne X hg),
      hξ _ (inducingSubgroup_le_normOne Y (hQ ▸ ht)), mul_one, div_one]
  refine ⟨realizedAction_nonempty X model ξ cξ hξ Γ hΓ,
    realizedAction_nonempty Y model ξ cξ hξ _ hQ, ?_⟩
  intro B C
  have graph (f : AdelicGroupPoints F G → ℂ) (t : ℝ) :
      (∃ x : B.R.forms, (B.R.eval x).val = f ∧ ‖x.val‖ = t) ↔
      (∃ y : C.R.forms, (C.R.eval y).val = (fun g => (ω (τ.symm g) : ℂ) * f (τ.symm g)) ∧
        ‖y.val‖ = t) := by
    let v := fun g => f g / (ξ g : ℂ)
    have hv : (fun g => (ξ g : ℂ) * v g) = f := by
      funext g
      exact mul_div_cancel₀ _ (Circle.coe_ne_zero _)
    have hw : (fun g => (ξ g : ℂ) * transportSection τ χ v g) =
        (fun g => (ω (τ.symm g) : ℂ) * f (τ.symm g)) := by
      funext g
      simp only [transportSection, hχ, τ.apply_symm_apply, Circle.coe_div, Circle.coe_mul, v]
      field_simp
    have h := (evaluation_norm_iff X B v t).trans ((discrete F G X Y τ H χ cc cAR cP cM v t).trans
      (evaluation_norm_iff Y C (transportSection τ χ v) t).symm)
    rw [hv, hw] at h
    exact h
  have base (x : B.R.forms) : (transfer θ ω Γ hω d d (B.R.eval x)).val =
      fun g => (ω (τ.symm g) : ℂ) * (B.R.eval x).val (τ.symm g) := by
    funext g
    have hp : point θ d d g = τ.symm g := by simp [point, τ, adjoint]
    refine (transfer_apply θ ω Γ hω d d (B.R.eval x) g).trans ?_
    rw [hp]
  have image (x : B.R.forms) : ∃ y : C.R.forms,
      C.R.eval y = transfer θ ω Γ hω d d (B.R.eval x) ∧ ‖y.val‖ = ‖x.val‖ := by
    obtain ⟨y, hy, hn⟩ := (graph (B.R.eval x).val ‖x.val‖).mp ⟨x, rfl, rfl⟩
    exact ⟨y, Subtype.ext (hy.trans (base x).symm), hn⟩
  apply extend θ ω Γ hω d B.R C.R (norm_characterTwist C.right.norm ξ)
  · apply Set.ext
    intro φ
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨y, hy, -⟩ := image x
      exact ⟨y, hy⟩
    · rintro ⟨y, rfl⟩
      let f := fun g => (C.R.eval y).val (τ g) / (ω g : ℂ)
      have hf : (C.R.eval y).val = (fun g => (ω (τ.symm g) : ℂ) * f (τ.symm g)) := by
        funext g
        simp only [f, τ.apply_symm_apply, mul_div_cancel₀ _ (Circle.coe_ne_zero _)]
      obtain ⟨x, hx, -⟩ := (graph f ‖y.val‖).mpr ⟨y, hf, rfl⟩
      refine ⟨x, Subtype.ext ?_⟩
      change (transfer θ ω Γ hω d d (B.R.eval x)).val = _
      rw [base, hx, ← hf]
  · intro x y hy
    obtain ⟨z, hz, hn⟩ := image x
    rw [C.R.injective (hy.trans hz.symm)]
    exact hn

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
