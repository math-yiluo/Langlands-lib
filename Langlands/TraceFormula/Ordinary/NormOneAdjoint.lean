import Langlands.TraceFormula.Ordinary.CompactFiniteConvolution
import Langlands.TraceFormula.Ordinary.SpectralMeasures

/-! # Conjugate inversion of norm-one tests and adjoints on sections -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj ComplexConjugate InnerProductSpace CompactlySupported

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete

universe v w

namespace TestCompacts

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left]
  (D : TestCompacts F G) (hG : IsConnectedReductive G)

private theorem adjoint_mem (f : D.ordinary.space) :
    (adjointCompactTest hG ⟨f.val, D.isTest f⟩).val ∈ D.ordinary.space := by
  let a := adjointCompactTest hG ⟨f.val, D.isTest f⟩
  obtain ⟨b,hl,hr,hfl,hfr⟩ := f.property.2.2.2
  let c : (D.ordinary.K → ℂ) ≃ₗ⋆[ℂ] (D.ordinary.K → ℂ) := starLinearEquiv ℂ
  have hc : FiniteDimensional ℂ (b.coeff.map c.toLinearMap) :=
    Module.Finite.of_fg ((Module.Finite.iff_fg.mp b.finite).map _)
  refine ⟨a.property.1, ⟨tsupport a.val, a.property.2.1, ?_⟩, ?_,
    ⟨b.coeff.map c.toLinearMap, hc, b.level, b.le⟩, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => ⟨x, subset_tsupport a.val hx, 1, mul_one _⟩
  · intro x z
    have hz : z.val = 1 := z.property
    have hχ : D.ordinary.χ z = 1 := rfl
    rw [hz, mul_one, hχ, inv_one, Units.val_one, mul_one]
  · intro x
    refine ⟨_, hr x⁻¹, ?_⟩
    funext k
    change conj (f.val (x⁻¹ * ofInfinite F G k.val)) =
      conj (f.val (((ofInfinite F G k.val)⁻¹ * x)⁻¹))
    rw [mul_inv_rev, inv_inv]
  · intro x
    refine ⟨_, hl x⁻¹, ?_⟩
    funext k
    change conj (f.val ((ofInfinite F G k.val)⁻¹ * x⁻¹)) =
      conj (f.val ((x * ofInfinite F G k.val)⁻¹))
    rw [mul_inv_rev]
  · intro k hk x
    change conj (f.val ((ofFinite F G k * x)⁻¹)) = conj (f.val x⁻¹)
    have he : f.val (x⁻¹ * ofFinite F G k⁻¹) = f.val x⁻¹ :=
      hfr k⁻¹ (b.level.inv_mem hk) x⁻¹
    rw [mul_inv_rev, ← map_inv, he]
  · intro k hk x
    change conj (f.val ((x * ofFinite F G k)⁻¹)) = conj (f.val x⁻¹)
    rw [mul_inv_rev, ← map_inv, hfl k⁻¹ (b.level.inv_mem hk)]

/-- The norm-one Hecke test with value `conj (g (x⁻¹))` at `x`. -/
def adjointTest (g : D.normOne) : D.normOne :=
  let f := (D.toNormOne_surjective g).choose
  D.toNormOne ⟨_, D.adjoint_mem hG f⟩

theorem adjointTest_apply (g : D.normOne) (x : normOneSubgroup F G) :
    (D.adjointTest hG g).val x = conj (g.val x⁻¹) := by
  let f := (D.toNormOne_surjective g).choose
  have he : D.toNormOne f = g := (D.toNormOne_surjective g).choose_spec
  change conj ((D.toNormOne f).val x⁻¹) = _
  rw [he]

end TestCompacts

namespace InducingSections

open private integrable from Langlands.TraceFormula.Ordinary.InducingSections

variable {M H : Type} [Group M] [Group H] [TopologicalSpace M] [TopologicalSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [IsTopologicalGroup H]
  {i : M →* H} {π : UnitaryClass.{0,w} M} (R : InducingSections.{v,w} i π)
  (dg : Measure H) [IsFiniteMeasureOnCompacts dg] [dg.IsInvInvariant]

theorem action_adjoint {f g : C_c(H, ℂ)} (h : ∀ x, g x = conj (f x⁻¹)) :
    R.action dg g = (R.action dg f).adjoint := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [R.action_apply, R.action_apply, ← inner_conj_symm,
    ← integral_inner (integrable R dg g x) y, ← integral_inner (integrable R dg f y) x,
    ← integral_conj]
  rw [← integral_inv_eq_self (fun a => ⟪x, f a • R.ρ a y⟫_ℂ) dg]
  congr 1
  funext a
  have he : ⟪R.ρ a x, y⟫_ℂ = ⟪x, R.ρ a⁻¹ y⟫_ℂ := by
    have hh := (R.isometry a).inner_map_map x (R.ρ a⁻¹ y)
    change ⟪R.ρ a x, R.ρ a (R.ρ a⁻¹ y)⟫_ℂ = _ at hh
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at hh
  rw [inner_conj_symm, h, inner_smul_left, inner_smul_right, Complex.conj_conj, he]

end InducingSections

namespace LeviInputs.Level.SectionFamily

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {N M : S.Levi}
  (A : SectionFamily.{v,w} C N) (h : M ≤ N) (π : (C.component M).unrestricted t)

theorem adjoint_action (ξ : L.RelativeTwists h) (g : (B.group N).A.D.normOne) :
    ((A.family M h).op π ξ).action
      ((B.group N).A.D.adjointTest (C.component N).data.induction.hG g) =
    (((A.family M h).op π ξ).action g).adjoint := by
  have := (C.component N).dg_right
  have : (C.component N).dg.IsInvInvariant :=
    Langlands.isInvInvariant_of_isMulRightInvariant (C.component N).dg
  exact (A.model M h π ξ).action_adjoint (C.component N).dg
    ((B.group N).A.D.adjointTest_apply (C.component N).data.induction.hG g)

end LeviInputs.Level.SectionFamily

end Langlands.TraceFormula.Ordinary
