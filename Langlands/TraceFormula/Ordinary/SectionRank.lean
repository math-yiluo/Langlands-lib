import Langlands.TraceFormula.Ordinary.ProfileVectors
import Langlands.TraceFormula.Ordinary.SectionSupport
import Langlands.TraceFormula.Ordinary.SectionOrbit

/-! # Uniform rank of a test on a family of induced representations -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3200000

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.Analysis
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open scoped Classical CompactlySupported CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.SelectedTrace

universe v w

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left]

namespace TestCompacts

open private SectionProfiles.translate_finite from Langlands.TraceFormula.Ordinary.SectionOrbit

variable (C : TestCompacts F G)

private theorem decompose (x : AdelicGroupPoints F G) (d : FiniteAdelicGroupPoints F G) :
    x⁻¹ = ofFinite F G ((d⁻¹ * finite F G x)⁻¹) *
      (ofInfinite F G (infinite F G x))⁻¹ * (ofFinite F G d)⁻¹ := by
  apply (split F G).injective
  rw [split_apply, split_apply]
  simp only [map_inv, map_mul, infinite_ofFinite, finite_ofInfinite, infinite_ofInfinite,
    finite_ofFinite, inv_one, mul_one, one_mul, mul_inv_rev, inv_inv, mul_inv_cancel_right]

/-- The left translates at the specified compact points span all left
translates by the ambient compact, as functions on the norm-one group. -/
def Samples (g : C.normOne) {n : ℕ} (p : Fin n → C.compactPoints) : Prop :=
  ∀ x : C.compactPoints, ∃ c : Fin n → ℂ, ∀ y,
    g.val (x.val⁻¹ * y) = ∑ j, c j * g.val ((p j).val⁻¹ * y)

/-- The points used for interpolation depend only on the test. -/
theorem exists_samples (g : C.normOne) : ∃ n, ∃ p : Fin n → C.compactPoints, C.Samples g p := by
  obtain ⟨f, hf⟩ := g.property
  obtain ⟨b, hb⟩ := f.property.2.2.2
  let _ : FiniteDimensional ℂ b.coeff := b.finite
  obtain ⟨t, ht⟩ := SectionProfiles.translate_finite _ C.compact_finite b.level.toSubgroup
    b.level.isOpen
  have hd (x : C.compactPoints) : ∃ d : t, d.val⁻¹ * finite F G x.val.val ∈ b.level := by
    obtain ⟨d,hd,hd'⟩ := ht _ x.property.2
    exact ⟨⟨d,hd⟩,hd'⟩
  choose d hd using hd
  let k (x : C.compactPoints) : C.ordinary.K := ⟨_, x.property.1⟩
  let T : (t → b.coeff) →ₗ[ℂ] (C.compactPoints → ℂ) :=
    { toFun := fun u x => (u (d x)).val (k x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hm (y : normOneSubgroup F G) : (fun x : C.compactPoints => g.val (x.val⁻¹ * y)) ∈ T.range := by
    refine ⟨fun a => ⟨_,hb.1 ((ofFinite F G a.val)⁻¹ * y.val)⟩, funext fun x => ?_⟩
    change f.val ((ofInfinite F G (infinite F G x.val.val))⁻¹ *
      ((ofFinite F G (d x).val)⁻¹ * y.val)) = g.val (x.val⁻¹ * y)
    rw [← hf, restrict_apply, Subgroup.coe_mul, Subgroup.coe_inv, decompose x.val.val (d x).val,
      mul_assoc, mul_assoc, hb.2.2.1 _ (b.level.inv_mem (hd x))]
  obtain ⟨n, p, c, _, hc⟩ := exists_interpolation T.range
  refine ⟨n, p, fun x => ⟨fun j => c j x, fun y => ?_⟩⟩
  exact (hc _ (hm y) x).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

end TestCompacts

namespace InducingSections

open private action_mem from Langlands.TraceFormula.Ordinary.InducingProfiles

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {D : DiscreteComponent.{w} F G} {t : ℝ} {π : D.unrestricted t} {b : D.A.D.ordinary.Bound}
  {Y : GroupScheme (Spec (CommRingCat.of F))} [IsAffine Y.X.left] {C : TestCompacts F Y}
  {i : ↥(normOneSubgroup F G) →* ↥(normOneSubgroup F Y)}
  (R : InducingSections.{v,0} i π.val) {g : C.normOne} {n : ℕ} {p : Fin n → C.compactPoints}

private theorem eval_zero (hp : C.Samples g p) (s : R.sections)
    (hr : s.val ∈ translateSpace R.ρ ⊤ g.val) (hz : ∀ j, R.eval s (p j).val = 0)
    (x : C.compactPoints) : R.eval s x.val = 0 := by
  obtain ⟨c,hc⟩ := hp x
  let u (a : C.compactPoints) : R.sections := ⟨_, R.stable a.val s⟩
  have hu : u x = ∑ j, c j • u (p j) := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, SetLike.val_smul]
    exact translateSpace_relation hr x.val (fun j => (p j).val) c hc
  let e := (LinearMap.proj 1).comp R.eval
  have he (a : C.compactPoints) : e (u a) = R.eval s a.val := by
    change R.eval ⟨_, R.stable a.val s⟩ 1 = _
    rw [R.translate, one_mul]
  rw [← he, hu, map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_smul, he, hz, smul_zero]

variable [LocallyOfFiniteType Y.X.hom] (dg : Measure (normOneSubgroup F Y))
  [IsFiniteMeasureOnCompacts dg] [dg.IsMulLeftInvariant]

/-- The action range embeds by evaluation into a finite power of the
inducing profile, independently of the relative twist. -/
theorem rank_bound (hp : C.Samples g p) (hb : ProfileBound D i C.compactPoints g.val b)
    (hf : D.FiniteProfiles t) (hs : ∀ v, R.action dg g.val v ∈ R.sections)
    (hd : ∀ s : R.sections, (∀ x ∈ C.compactPoints, R.eval s x = 0) → s = 0) :
    FiniteDimensional ℂ (R.action dg g.val).range ∧
      Module.finrank ℂ (R.action dg g.val).range ≤ Module.finrank ℂ (Fin n → D.profileVectors b π) := by
  let U := (R.action dg g.val).range
  let a : U →ₗ[ℂ] R.sections := Submodule.inclusion (by rintro _ ⟨v,rfl⟩; exact hs v)
  have hr (z : U) : (a z).val ∈ translateSpace R.ρ ⊤ g.val := by
    obtain ⟨_, v, rfl⟩ := z
    exact action_mem (π := π) R dg v
  let e (j : Fin n) := ((LinearMap.proj (p j).val).comp R.eval).comp a
  let T : U →ₗ[ℂ] (Fin n → D.profileVectors b π) := LinearMap.pi fun j =>
    (e j).codRestrict _ fun z => R.eval_mem_profileVectors (π := π) (a z) (hr z) hb _ (p j).property
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun z hz => ?_
    have he (j : Fin n) : R.eval (a z) (p j).val = 0 :=
      congrArg (fun f : Fin n → D.profileVectors b π => (f j).val) hz
    have h := hd (a z) fun x hx => R.eval_zero (π := π) hp _ (hr z) he ⟨x,hx⟩
    exact Subtype.ext (congrArg (fun s : R.sections => s.val) h)
  have := D.finite_profileVectors b π hf
  exact ⟨FiniteDimensional.of_injective T hT, LinearMap.finrank_le_finrank_of_injective hT⟩

end InducingSections
end Langlands.TraceFormula.Ordinary
