import Langlands.Stabilization.Spectral.SharpSupport
import Langlands.Stabilization.Spectral.SharpGlobalProof

/-! # Construction of the global character from a projected trace -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical RestrictedProduct

namespace Langlands.Stabilization.Spectral

open Global GroupScheme Sharp

universe w z

namespace Sharp.TraceAction

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {A : GlobalAction.{w} D}
  {M : Type z} [AddCommGroup M] [Module ℂ M] (T : TraceAction A M)
  {V : Finset (Place F)} {ξ : Characters D V} {f : M}

theorem integral_scalar (hp : T.Projected ξ f) (x : A.H)
    (hx : ∀ u ∉ V, x u ∈ A.K u) : ∃ c : ℂ, T.act x f = c • f := by
  refine A.integral_induction (U := V) (fun k => ∃ c : ℂ, T.act k f = c • f) ?_ ?_ x hx
  · intro k hk
    exact ⟨1, (hp.1 k hk).trans (one_smul ℂ f).symm⟩
  · intro u hu a k hk
    obtain ⟨c, hc⟩ := hk
    refine ⟨c * ((ξ ⟨u, hu⟩).val a : ℂ)⁻¹, ?_⟩
    rw [map_mul, Module.End.mul_apply, hc, map_smul, hp.2 ⟨u, hu⟩ a, mul_smul]

theorem translated (hv : A.Large V) (hp : T.Projected ξ f) (x : A.H) :
    ∃ c : ℂ, ∀ y, T.trace (T.act (x * y) f) = c * T.trace (T.act y f) := by
  obtain ⟨d, hd⟩ := hv x
  let k := (A.diagonal d)⁻¹ * x
  obtain ⟨c, hc⟩ := T.integral_scalar hp k hd
  have he : x = A.diagonal d * k := (mul_inv_cancel_left _ x).symm
  refine ⟨c, fun y => ?_⟩
  rw [he, map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply,
    T.invariant, T.commute k, hc, map_smul, map_smul, smul_eq_mul]

theorem character (hv : A.Large V) (hp : T.Projected ξ f) (hf : T.trace f ≠ 0) :
    ∃ χ : A.C V, GlobalAction.Extends χ ξ ∧
      ∀ x, T.trace (T.act x f) = (χ.val x : ℂ)⁻¹ * T.trace f := by
  let r : A.H →* ℂ :=
    { toFun := fun x => T.trace (T.act x f) / T.trace f
      map_one' := by rw [map_one, Module.End.one_apply, div_self hf]
      map_mul' := by
        intro x y
        obtain ⟨c, hc⟩ := T.translated hv hp x
        have hc' := hc 1
        rw [mul_one, map_one, Module.End.one_apply] at hc'
        rw [hc y, hc', mul_div_cancel_right₀ _ hf, mul_div_assoc] }
  let ψ := r.toHomUnits
  have val (x : A.H) : (ψ x : ℂ) = T.trace (T.act x f) / T.trace f := rfl
  have scalar (x : A.H) (a : ℂˣ) (h : T.act x f = (a : ℂ)⁻¹ • f) :
      ψ⁻¹ x = a := by
    apply inv_eq_iff_eq_inv.mpr
    apply Units.ext
    rw [val, h, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hf, Units.val_inv_eq_inv_val]
  have fixed (x : A.H) (h : T.trace (T.act x f) = T.trace f) : ψ⁻¹ x = 1 := by
    have hs : ψ x = 1 := Units.ext (by rw [val, h, div_self hf, Units.val_one])
    exact (congrArg Inv.inv hs).trans inv_one
  have cont : A.LocallyContinuous ψ⁻¹ := by
    intro u
    let _ := A.topology u
    have hu : Continuous (fun a => ψ (A.single u a)) :=
      Units.isEmbedding_val₀.continuous_iff.mpr ((T.continuous u f).div_const (T.trace f))
    exact hu.inv
  have ext : (ψ⁻¹).comp A.fromG = Circle.toUnits.comp D.omega := by
    apply MonoidHom.ext
    intro g
    exact scalar _ _ (T.scalar g f)
  let χ : A.C V := ⟨ψ⁻¹, cont, ext, fun d => fixed _ (T.invariant d f),
    fun k hk => fixed _ (congrArg T.trace (hp.1 k hk))⟩
  refine ⟨χ, ?_, ?_⟩
  · intro u
    apply MonoidHom.ext
    intro a
    exact scalar _ _ (hp.2 u a)
  · intro x
    change _ = (↑((ψ x)⁻¹) : ℂ)⁻¹ * T.trace f
    rw [Units.val_inv_eq_inv_val, inv_inv, val, div_mul_cancel₀ _ hf]

end Sharp.TraceAction

theorem sharpSupport : SharpSupportStatement.{w,z} := by
  intro F _ _ G _ _ D A M _ _ T V ξ f hv hp
  have unique (χ ψ : A.C V) (hχ : GlobalAction.Extends χ ξ)
      (hψ : GlobalAction.Extends ψ ξ) : χ = ψ :=
    A.unique_of_large Finset.Subset.rfl hv (funext fun u => (hχ u).trans (hψ u).symm)
  constructor
  · intro hf
    obtain ⟨χ, hχ, ht⟩ := T.character hv hp hf
    refine ⟨⟨χ, hχ, fun ψ hψ => unique ψ χ hψ hχ⟩, ?_⟩
    intro ψ hψ
    rw [unique ψ χ hψ hχ]
    exact ht
  · intro h
    by_contra hf
    obtain ⟨χ, hχ, _⟩ := T.character hv hp hf
    exact h ⟨χ, hχ⟩

end Langlands.Stabilization.Spectral
