import Langlands.TraceFormula.Ordinary.FiniteProfiles

/-! # Uniform visibility of scalar classes at a compact profile -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.SelectedTrace

section Scalar
variable {H : Type*} [Group H] [MeasurableSpace H] [MeasurableMul H]
  {ν : Measure H} [ν.IsMulLeftInvariant] (χ : H →* ℂ) {f : H → ℂ}

theorem scalar_translate (g : H) :
    (∫ y, f (g⁻¹ * y) * χ y ∂ν) = χ g * ∫ y, f y * χ y ∂ν := by
  rw [← integral_mul_left_eq_self (fun y => f (g⁻¹ * y) * χ y) g, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [inv_mul_cancel_left, map_mul, mul_left_comm]

/-- A nonvanishing scalar transform inherits the finite-dimensional left profile of the test. -/
theorem scalar_profile (hi : Integrable (fun y => f y * χ y) ν)
    (hn : (∫ y, f y * χ y ∂ν) ≠ 0) {J : Type*} (j : J → H)
    (E : Submodule ℂ (J → ℂ)) [FiniteDimensional ℂ E]
    (hb : ∀ y, (fun k => f ((j k)⁻¹ * y)) ∈ E) : (fun k => χ (j k)) ∈ E := by
  obtain ⟨m, t, u, hu, hE⟩ := exists_interpolation E
  have hm (g : H) : Integrable (fun y => f (g⁻¹ * y) * χ y) ν := by
    refine ((hi.comp_mul_left g⁻¹).const_mul (χ g)).congr (ae_of_all _ fun y => ?_)
    dsimp only
    rw [mul_left_comm, ← map_mul, mul_inv_cancel_left]
  have he : (fun k => χ (j k)) = ∑ i, χ (j (t i)) • u i := by
    funext k
    apply mul_right_cancel₀ hn
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [← scalar_translate χ]
    have hh (i : Fin m) : χ (j (t i)) * u i k * (∫ y, f y * χ y ∂ν) =
        ∫ y, (f ((j (t i))⁻¹ * y) * χ y) * u i k ∂ν := by
      rw [integral_mul_const, scalar_translate, mul_right_comm]
    simp_rw [hh]
    rw [← integral_finsetSum _ (fun i _ => (hm (j (t i))).mul_const (u i k))]
    apply integral_congr_ae
    filter_upwards with y
    rw [hE _ (hb y) k, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  rw [he]
  exact Submodule.sum_mem _ fun i _ => E.smul_mem _ (hu i)

end Scalar

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
local notation "A" => AdelicGroupPoints F G
variable (T : TraceTerm.{0,0} (normOneSubgroup F G)) (s : Set (UnitaryClass.{0,0} (normOneSubgroup F G)))
  (C : TestCompacts F G) (b : C.ordinary.Bound)

/-- Classes whose isotypic part has a nonzero vector in the selected compact profile. -/
def profileClasses (hG : IsConnectedReductive G) (T : TraceTerm.{0,0} (normOneSubgroup F G))
    (s : Set (UnitaryClass.{0,0} (normOneSubgroup F G))) (C : TestCompacts F G) (b : C.ordinary.Bound) :
    Set (UnitaryClass.{0,0} (normOneSubgroup F G)) :=
  Set.image T.classOf {i : ↥T.Part | ∃ x : ↥(T.profileSpace hG s C b), x.val ≠ 0 ∧ x.val ∈ i.val}

theorem finite_profileClasses (h : T.FiniteProfiles hG s C) :
    (profileClasses hG T s C b).Finite := by
  apply Set.Finite.image
  let I := {i : ↥T.Part | ∃ x : ↥(T.profileSpace hG s C b), x.val ≠ 0 ∧ x.val ∈ i.val}
  choose y hn hy using fun i : I => i.property
  have hli : LinearIndependent ℂ y := by
    apply LinearIndependent.of_comp (T.profileSpace hG s C b).subtype
    apply linearIndependent_of_ne_zero_of_inner_eq_zero hn
    intro i j hij
    exact Submodule.isOrtho_iff_inner_eq.mp
      (T.pairwise (fun e => hij (Subtype.ext e))) _ (hy i) _ (hy j)
  let := h b
  exact Set.finite_coe_iff.mp hli.finite_of_isNoetherian

/-- A scalar action on the two compact subgroups suffices for visibility. -/
theorem mem_profileClasses {π : UnitaryClass.{0,0} (normOneSubgroup F G)} (ho : π ∈ Set.range T.classOf)
    (hs : π ∈ s) (χ : A →* ℂ)
    (ha : ∀ g ∈ normOneSubgroup F G, ∀ x : π.model.P.space,
      π.model.inflated hG g x.val = χ g • x.val)
    (hf : ∀ k ∈ b.level, χ (ofFinite F G k) = 1)
    (hk : (fun k : C.K => χ (ofInfinite F G k.val)) ∈ b.coeff) :
    π ∈ profileClasses hG T s C b := by
  obtain ⟨i, rfl⟩ := ho
  let M := T.model i
  obtain ⟨e, he⟩ := UnitaryClass.equivalent_model M
  let y := M.P.point
  have hy : y.val ≠ 0 := by
    intro hz
    have h0 : y = 0 := Subtype.ext hz
    have h1 : ‖y‖ = 1 := M.P.norm_point
    simp [h0] at h1
  have hpart : y.val ∈ i.val := by
    rw [← T.part_model i]
    exact le_isotypicPart M.isometry M.P.irreducible y.property
  have hsel : i.val ≤ selectedSpan (T.parts s) :=
    (le_iSup (fun j : T.parts s => j.val.val) ⟨i, hs⟩).trans (Submodule.le_topologicalClosure _)
  have hact (g : A) (hg : g ∈ normOneSubgroup F G) :
      (T.ρ.comp (canonicalNormOneProjection hG)) g y.val = χ g • y.val := by
    have hh : M.act (canonicalNormOneProjection hG g) y = χ g • y := by
      apply e.injective
      rw [he, map_smul]
      exact Subtype.ext (ha g hg (e y))
    exact congrArg Subtype.val hh
  refine ⟨i, ⟨⟨y.val, hsel hpart, (mem_profileAtLevel _ _ _ _ _ _).mpr ⟨?_, ?_⟩⟩, hy, hpart⟩, rfl⟩
  · intro k h
    have hm := compactSubgroup_le_normOneSubgroup F G (C.Kf.toSubgroup.map (ofFinite F G).toMonoidHom)
      (C.compact_finite.image (ofFinite F G).continuous)
    refine (hact (ofFinite F G k) (hm ⟨k, b.le h, rfl⟩)).trans ?_
    rw [hf k h, one_smul]
  · intro ℓ
    have hm := compactSubgroup_le_normOneSubgroup F G (C.K.map (ofInfinite F G).toMonoidHom)
      (C.compact.image (ofInfinite F G).continuous)
    have hfun : (fun k : C.K => ℓ ((T.ρ.comp (canonicalNormOneProjection hG))
        (ofInfinite F G k.val) y.val)) =
        (ℓ y.val) • (fun k : C.K => χ (ofInfinite F G k.val)) := by
      funext k
      refine (congrArg ℓ (hact (ofInfinite F G k.val) (hm ⟨k.val, k.property, rfl⟩))).trans ?_
      exact (map_smul ℓ _ _).trans (mul_comm _ _)
    exact hfun.symm ▸ b.coeff.smul_mem (ℓ y.val) hk

end Langlands.TraceFormula.Ordinary.OutsideRatios
