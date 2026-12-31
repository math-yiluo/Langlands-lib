import Langlands.Stabilization.Elliptic.AdelicTorusUnramified

/-! # Integral primitives of unramified torus two-cocycles -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField Filter
open scoped CategoryTheory.MonObj TensorProduct MonoidalCategory

namespace Langlands.Stabilization.Elliptic.AdelicLocalization

open GroupScheme GroupScheme.TorusPointsTensorGalois ClassFieldTheory.Global
open Global.AdelicFunctoriality Galois
open scoped Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  [IsGalois F E] (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (hs : IsSplitTorus (baseChanged F E T).toGrp) (v : FinPl F)


open groupCohomology

/-- At an unramified place the inverse of the primitive can be chosen integral
and constant on the fibers of the same finite Galois quotient. -/
theorem unramified_two (he : (above F E v).asIdeal.ramificationIdx (𝓞 F) = 1)
    (z : Γ F (.inl v) → Γ F (.inl v) → LP F T (.inl v))
    (hz : ∀ σ τ υ, σ • z τ υ * z σ (τ * υ) = z (σ * τ) υ * z σ τ)
    (hi : ∀ σ τ, z σ τ ∈ integral F E T hs v)
    (hf : ∀ σ σ' τ τ', d F E (.inl v) σ = d F E (.inl v) σ' →
      d F E (.inl v) τ = d F E (.inl v) τ' → z σ τ = z σ' τ') :
    ∃ b : Γ F (.inl v) → LP F T (.inl v), (∀ σ, b σ ∈ integral F E T hs v) ∧
      (∀ σ τ, d F E (.inl v) σ = d F E (.inl v) τ → b σ = b τ) ∧
      ∀ σ τ, b σ * σ • b τ * z σ τ = b (σ * τ) := by
  classical
  obtain ⟨I, hI, ⟨e⟩⟩ := coords F E T hs
  let := Fintype.ofFinite I
  have : Module.Free Z.{u} (decLat F E T v) := Module.Free.of_equiv e.symm
  choose s hs' using resDec_surjective F E v
  have hu (g : Dec F E v × Dec F E v) : ∃ y : IT F E T v,
      intEval F E T hs v y = Additive.ofMul (z (s g.1) (s g.2)) := hi _ _
  choose y hy using hu
  have hy' (σ τ : Γ F (.inl v)) :
      intEval F E T hs v (y (resDec F E v σ, resDec F E v τ)) = Additive.ofMul (z σ τ) := by
    rw [hy]
    apply congrArg Additive.ofMul
    exact hf _ _ _ _ (by rw [← decMap_resDec, hs', decMap_resDec])
      (by rw [← decMap_resDec, hs', decMap_resDec])
  have hc : y ∈ cocycles₂ (decTensor F E T v) := by
    rw [mem_cocycles₂_iff]
    intro g h j
    obtain ⟨σ, rfl⟩ := resDec_surjective F E v g
    obtain ⟨τ, rfl⟩ := resDec_surjective F E v h
    obtain ⟨υ, rfl⟩ := resDec_surjective F E v j
    apply intEval_injective F E T hs v
    rw [← map_mul, ← map_mul, map_add, map_add, hy', hy', intEval_act, hy', hy',
      toMul_ofMul, ← ofMul_mul, ← ofMul_mul, hz]
  have ht := integral_vanishing v (above F E v) he (decLat F E T v) 2
  let c : cocycles₂ (decTensor F E T v) := ⟨y, hc⟩
  obtain ⟨x, hx⟩ := (H2π_eq_zero_iff c).mp ((ModuleCat.isZero_iff_subsingleton.mp ht).elim _ _)
  refine ⟨fun τ => (intEval F E T hs v (x (resDec F E v τ))).toMul⁻¹,
    fun τ => (integral F E T hs v).inv_mem ⟨_, rfl⟩, ?_, ?_⟩
  · intro σ τ h
    have h' : resDec F E v σ = resDec F E v τ := by
      apply decompositionHom_injective v (above F E v)
      change decMap F E v _ = decMap F E v _
      rwa [decMap_resDec, decMap_resDec]
    exact congrArg (fun g => (intEval F E T hs v (x g)).toMul⁻¹) h'
  · intro σ τ
    have hx' (g h : Dec F E v) :
        (decTensor F E T v).ρ g (x h) - x (g * h) + x g = y (g, h) := congrFun hx (g, h)
    have h := hy' σ τ
    rw [← hx', ← map_mul, map_add, map_sub, intEval_act] at h
    apply_fun Additive.toMul at h
    rw [toMul_add, toMul_sub, toMul_ofMul, toMul_ofMul] at h
    rw [← h, smul_inv']
    rw [div_eq_mul_inv, mul_assoc, mul_assoc, inv_mul_cancel_left, mul_comm _ (Additive.toMul _),
      inv_mul_cancel_left]

end Langlands.Stabilization.Elliptic.AdelicLocalization
