import Langlands.Global.EisensteinEvaluationMatrix
import Langlands.Representation.Archimedean.IntertwinerMultiplicity
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Compact profiles and multiplicities -/

noncomputable section

open Module Matrix Langlands.Archimedean

namespace Langlands.TraceFormula.TwistedDiscrete.SelectedTrace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The continuous part of a space of profiles whose left translates stay in that space. -/
private def invariantProfiles (E : Submodule ℂ (G → ℂ)) : Submodule ℂ (G → ℂ) where
  carrier := {f | Continuous f ∧ ∀ g : G, (fun k => f (g * k)) ∈ E}
  add_mem' := fun hf hh => ⟨hf.1.add hh.1, fun g => E.add_mem (hf.2 g) (hh.2 g)⟩
  zero_mem' := ⟨continuous_const, fun _ => E.zero_mem⟩
  smul_mem' := fun c _ hf => ⟨continuous_const.smul hf.1, fun g => E.smul_mem c (hf.2 g)⟩

/-- Matrix form of left translation on evaluation functionals. -/
private theorem profileMatrix (E : Submodule ℂ (G → ℂ)) [FiniteDimensional ℂ E] :
    ∃ (m : ℕ) (t : Fin m → G) (u : Fin m → G → ℂ) (τ : G →* Matrix (Fin m) (Fin m) ℂ),
      m ≤ finrank ℂ E ∧ Continuous τ ∧ (∀ g i j, τ g i j = u i (g * t j)) ∧
      ∀ f ∈ invariantProfiles E, ∀ k, f k = ∑ i, f (t i) * u i k := by
  classical
  let P := invariantProfiles E
  have hle : P ≤ E := by
    intro f hf
    simpa only [one_mul] using hf.2 1
  let : FiniteDimensional ℂ P := Submodule.finiteDimensional_of_le hle
  let m := finrank ℂ P
  obtain ⟨t,e,he⟩ := Global.EisensteinJet.exists_evaluationEquiv P.subtype P.subtype_injective
  let u (i : Fin m) : G → ℂ := (e.symm (Pi.single i 1) : P).val
  have hu (i : Fin m) : u i ∈ P := (e.symm _).property
  have hint (f : G → ℂ) (hf : f ∈ P) (k : G) : f k = ∑ i, f (t i) * u i k := by
    have h : e ⟨f,hf⟩ = ∑ i, f (t i) • Pi.single i (1 : ℂ) := by
      funext i
      rw [he]
      simp [Finset.sum_apply, Pi.single_apply]
    have heq := congrArg e.symm h
    rw [e.symm_apply_apply, map_sum] at heq
    simpa only [u, map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using congrArg (fun v : P => v.val k) heq
  have hshift (i : Fin m) (g : G) : (fun k => u i (g * k)) ∈ P := by
    refine ⟨(hu i).1.comp (continuous_const.mul continuous_id), fun s => ?_⟩
    simpa only [mul_assoc] using (hu i).2 (g * s)
  let τ : G →* Matrix (Fin m) (Fin m) ℂ :=
    { toFun := fun g => Matrix.of (fun i j => u i (g * t j))
      map_one' := by
        ext i j
        simp only [Matrix.of_apply, one_mul, Matrix.one_apply]
        change P.subtype (e.symm (Pi.single i 1)) (t j) = _
        rw [← he, e.apply_symm_apply]
        simp [Pi.single_apply, eq_comm]
      map_mul' := by
        intro g h
        ext i j
        simpa only [Matrix.mul_apply, Matrix.of_apply, mul_assoc] using
          hint _ (hshift i g) (h * t j) }
  refine ⟨m,t,u,τ,Submodule.finrank_mono hle,?_,fun _ _ _ => rfl,hint⟩
  exact continuous_matrix fun i j => (hu i).1.comp (continuous_id.mul continuous_const)

/-- Every vector with the given compact profiles is the value at one fixed vector of
an intertwiner from a continuous matrix representation of dimension at most `finrank ℂ E`. -/
theorem profile_intertwiners (π : G →* (H →L[ℂ] H)) (hπ : IsContinuousRepresentation π)
    (K : Subgroup G) (E : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ E] :
    ∃ (m : ℕ) (τ : K →* Matrix (Fin m) (Fin m) ℂ) (w : Fin m → ℂ),
      m ≤ finrank ℂ E ∧ Continuous τ ∧ ∀ x : H,
      (∀ ℓ : H →L[ℂ] ℂ, (fun k : K => ℓ (π k.val x)) ∈ E) →
        ∃ T : intertwiners π K m τ, T.val w = x := by
  obtain ⟨m,t,u,τ,hm,hτ,hmat,hint⟩ := profileMatrix E
  refine ⟨m,τ,fun i => u i 1,hm,hτ,fun x hx => ?_⟩
  have hprof (ℓ : H →L[ℂ] ℂ) : (fun k : K => ℓ (π k.val x)) ∈ invariantProfiles E := by
    refine ⟨ℓ.continuous.comp (hπ.comp (continuous_subtype_val.prodMk continuous_const)),fun g => ?_⟩
    simpa only [Subgroup.coe_mul, map_mul, mul_apply_eq_comp,
      ContinuousLinearMap.comp_apply] using hx (ℓ.comp (π g.val))
  have horb (k : K) : π k.val x = ∑ i, u i k • π (t i).val x := by
    apply ext_inner_left ℂ
    intro y
    rw [inner_sum]
    refine (hint _ (hprof (innerSL ℂ y)) k).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [inner_smul_right]
    exact mul_comm _ _
  let T : (Fin m → ℂ) →ₗ[ℂ] H := ∑ i, (LinearMap.proj i).smulRight (π (t i).val x)
  have hT (w : Fin m → ℂ) : T w = ∑ i, w i • π (t i).val x := by
    simp [T, LinearMap.sum_apply]
  have hmem : T ∈ intertwiners π K m τ := by
    intro g w
    rw [hT, hT, map_sum]
    simp only [Matrix.mulVec, dotProduct, hmat, Finset.sum_smul, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_apply_eq_comp, ← map_mul, ← Subgroup.coe_mul, horb (g * t j), Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
  refine ⟨⟨T,hmem⟩,?_⟩
  rw [show (⟨T,hmem⟩ : intertwiners π K m τ).val = T from rfl, hT, ← horb]
  simp

/-- Linear growth of compact-type multiplicities gives linear growth in the dimension of
an arbitrary finite profile space. -/
theorem finrank_le_of_profiles (π : G →* (H →L[ℂ] H)) (hπ : IsContinuousRepresentation π)
    (K : Subgroup G) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ (m : ℕ) (τ : K →* Matrix (Fin m) (Fin m) ℂ), Continuous τ →
      FiniteDimensional ℂ (intertwiners π K m τ) ∧ (finrank ℂ (intertwiners π K m τ) : ℝ) ≤ C * m)
    (E : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ E] (X : Submodule ℂ H)
    (hx : ∀ x ∈ X, ∀ ℓ : H →L[ℂ] ℂ, (fun k : K => ℓ (π k.val x)) ∈ E) :
    FiniteDimensional ℂ X ∧ (finrank ℂ X : ℝ) ≤ C * finrank ℂ E := by
  obtain ⟨m,τ,w,hm,hτ,h⟩ := profile_intertwiners π hπ K E
  obtain ⟨hfin,hbound⟩ := hb m τ hτ
  let ev : intertwiners π K m τ →ₗ[ℂ] H :=
    { toFun := fun T => T.val w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : X ≤ ev.range := fun x hX => h x (hx x hX)
  refine ⟨Submodule.finiteDimensional_of_le hle, le_trans ?_ (hbound.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hC))⟩
  exact_mod_cast (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le ev)

end Langlands.TraceFormula.TwistedDiscrete.SelectedTrace
