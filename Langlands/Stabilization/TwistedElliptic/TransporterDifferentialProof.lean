import Langlands.Stabilization.TwistedElliptic.TransporterClassProof
import Langlands.Stabilization.TwistedElliptic.SpecialObstructionInputs

/-! # The three components of the transporter differential -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

universe u

namespace TransporterAlgebra.Frame.Fact

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {Φ : Frame Γ}
  {x y : Φ.H} (A : Φ.Fact x)

/-- The central term in the residual factor has no effect on conjugation. -/
theorem Ad_residual (σ : Γ) (a : Φ.CG) : Φ.Ad (A.ρ σ) a = Φ.Ad (A.θ σ) a := by
  have hz : Φ.tH (A.ζ σ)⁻¹ ∈ Φ.ZA := by
    rw [map_inv, A.tH_ζ]
    exact Φ.ZA.inv_mem (Φ.ZG_cP _ (A.central σ))
  rw [ρ, Ad_comp, Ad_central hz]

/-- Compose two residual conjugations by using the stable defect equation. -/
theorem Ad_residual_mul {d : Γ × Γ → Φ.Ssc} (hd : A.StableEquation d) (σ τ : Γ) (a : Φ.CG) :
    Φ.Ad (A.ρ σ * Φ.aT σ (A.ρ τ)) a =
      Φ.tT (Φ.f (d (σ, τ))) * Φ.Ad (A.ρ (σ * τ)) a * (Φ.tT (Φ.f (d (σ, τ))))⁻¹ := by
  obtain ⟨z, hz, he⟩ := hd σ τ
  have hζ : Φ.tH (Φ.aT σ (A.ζ τ)⁻¹) ∈ Φ.ZA := by
    rw [Φ.tH_act, map_inv, A.tH_ζ, map_inv, ← Φ.cP_act]
    exact Φ.ZA.inv_mem (Φ.ZG_cP _ (Φ.ZG_act σ _ (A.central τ)))
  have hθ : Φ.tH (A.θ σ * Φ.aT σ (A.θ τ)) =
      Φ.cP (Φ.ξ σ τ) * (Φ.π (Φ.tT (Φ.f (d (σ, τ)))) * Φ.tH (A.θ (σ * τ))) := by
    have h := eq_inv_mul_iff_mul_eq.mp (A.stable_image hz he)
    rw [map_mul, map_inv] at h
    rw [Φ.tT_f, Φ.π_lift, ← mul_assoc, h, inv_mul_cancel_right]
  rw [Ad_comp, A.Ad_residual, A.Ad_residual, ρ, map_mul, Ad_comp, Ad_central hζ, ← Ad_comp]
  apply Ad_eq
  rw [hθ]
  exact Φ.LA_neutral (Φ.ZG_cP _ (ξ_mem (Φ := Φ) σ τ))
    (Φ.LA_comp (Ad_spec _ _) (Φ.LA_inner _ _))

/-- Keep the value of the geometric factor in `ambient_cocycle` by computing
its image in the ambient simply connected group. -/
theorem ambient_differential {d : Γ × Γ → Φ.Ssc} {w : Γ → Φ.Tsc}
    (hd : A.StableEquation d) (hw : A.AmbientEquation w) (σ τ : Γ) :
    Φ.tT (Φ.aTsc σ (w τ) * w σ / (Φ.f (d (σ,τ)) * w (σ * τ))) =
      Φ.dCG ((A.U (σ * τ))⁻¹ * A.U σ * Φ.aCG0 σ (A.U τ)) := by
  have E := (A.ambient_iff w).mp hw
  obtain ⟨z, hz, h⟩ := hd σ τ
  have h₁ : Φ.Ad (A.ρ σ) (Φ.lift (Φ.aCI σ (A.k τ))) = Φ.lift z := by
    rw [A.Ad_residual, θ, Ad_comp, Ad_eq (Φ.LA_stable hz)]
    apply Ad_eq
    rw [A.tH_β]
    exact Φ.LA_ZJ _ (A.centerJ σ) z
  have h₂ : A.ρ σ * Φ.aT σ A.t = Φ.rr (w σ) * A.t := by
    rw [A.ambient_rr hw σ, inv_mul_cancel_right]
  have h₃ (s : Γ) : Φ.Ad (A.ρ s) (Φ.aCG s A.X) =
      (Φ.lift (A.k s))⁻¹ * (A.X * Φ.Ad A.t (Φ.dCG (A.U s))) * (Φ.tT (w s))⁻¹ := by
    rw [E s]
    group
  have h₄ : Φ.lift z = (Φ.lift (A.k σ))⁻¹ * Φ.lift (A.k (σ * τ)) *
      (Φ.tT (Φ.f (d (σ, τ))))⁻¹ := by
    rw [← h, Φ.tT_f, map_mul, map_mul]
    group
  have ht := congrArg (fun v => Φ.aCG σ v) (E τ)
  simp only [map_mul (Φ.aCG σ), Ad_act, ← Φ.dCG_act, ← Φ.lift_act, ← Φ.tT_act,
    ← act_mul_apply] at ht
  have e := congrArg (fun v => Φ.Ad (A.ρ σ) v) ht
  simp only [map_mul (Φ.Ad (A.ρ σ)), ← Ad_comp, Ad_tT] at e
  rw [h₁, h₂, Ad_comp, Ad_rr, A.Ad_residual_mul hd, h₃, h₃, h₄] at e
  have key := ambient_aux e
  obtain ⟨m, _, hm⟩ := Φ.ZG_lift _ (A.twist_defect σ τ)
  rw [hm, ← Ad_tT A.t m, ← hm]
  rw [div_eq_inv_mul]
  simp only [map_mul Φ.tT, map_inv Φ.tT, map_mul Φ.dCG, map_inv Φ.dCG, map_mul (Φ.Ad A.t),
    map_inv (Φ.Ad A.t), mul_inv_rev]
  rw [← mul_assoc]
  exact key.symm

/-- The last component is the quotient of the images of the two geometric
central lifts in the degree-zero torus. -/
theorem last_differential {w : Γ → Φ.Tsc} (hw : A.AmbientEquation w) (σ : Γ) :
    Φ.aV σ (Φ.v A.t) / (Φ.v (Φ.rr (w σ)) * Φ.v A.t) = Φ.v (A.ζ σ) / Φ.v (A.β σ) := by
  rw [← Φ.v_act, A.ambient_rr hw σ, ρ, θ]
  simp only [map_mul, map_inv, Φ.v_sT, mul_one, div_eq_mul_inv, mul_inv_rev]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

end TransporterAlgebra.Frame.Fact

open GroupScheme Adelic TransporterConcrete

theorem transporterDifferential : TransporterDifferentialStatement.{u} := by
  intro F _ _ G θ L D q M R P hq x y A B hU hz hb z z' ha ha'
  have hS : L.SemiSpecial q := by
    obtain ⟨Q, hQ, hsp⟩ := hq
    exact hQ ▸ hsp.1
  have hin := Inputs.of_statements enlargementCoverKernel enlargementToralLift
    enlargementStablePreimage enlargementCentre coverGaloisContinuity
    geometricCoverFactorization enlargementAdelicFactorization P
  let Φ := frame hin hS D
  let X := toFact hin hS A
  let Y := toFact hin hS B
  have hd := (stable_iff hin hS A _).mpr ha.1
  have hw := (ambient_iff hin hS A _).mpr ha.2.1
  have hd' := (stable_iff hin hS B _).mpr ha'.1
  have hw' := (ambient_iff hin hS B _).mpr ha'.2.1
  refine Prod.ext (funext fun ⟨σ, τ, υ⟩ => ?_) (Prod.ext (funext fun ⟨σ,τ⟩ => ?_) (funext fun σ => ?_))
  · exact (div_eq_one.mpr (X.stable_cocycle hd σ τ υ)).trans
      (div_eq_one.mpr (Y.stable_cocycle hd' σ τ υ)).symm
  · apply Φ.tT_inj
    refine (X.ambient_differential hd hw σ τ).trans (Eq.trans ?_
      (Y.ambient_differential hd' hw' σ τ).symm)
    have hu : X.U = Y.U := hU
    rw [hu]
  · have hg (v : WidePoints R.Tsc.toGrp) : R.tori.adelic.g v = Φ.v (Φ.rr v) := by
      change wideMap (R.r ≫ R.v) v = wideMap P.v (wideMap (R.r ≫ P.incl) v)
      rw [← TransporterConcrete.wideMap_comp, Category.assoc, P.v_spec]
    change R.tori.adelic.γ σ z.2.2 / (R.tori.adelic.g (z.2.1 σ) * z.2.2) =
      R.tori.adelic.γ σ z'.2.2 / (R.tori.adelic.g (z'.2.1 σ) * z'.2.2)
    rw [ha.2.2, ha'.2.2]
    erw [hg, hg]
    refine (X.last_differential hw σ).trans (Eq.trans ?_ (Y.last_differential hw' σ).symm)
    have ez : X.ζ σ = Y.ζ σ := Φ.tH_inj (by
      rw [X.tH_ζ, Y.tH_ζ, show X.z = Y.z from hz])
    have eb : X.β σ = Y.β σ := Φ.tH_inj (by
      rw [X.tH_β, Y.tH_β, show X.b = Y.b from hb])
    rw [ez, eb]

end Langlands.Stabilization.TwistedElliptic
