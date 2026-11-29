import Langlands.Global.AdelicOpenIwasawaCompact
import Langlands.TraceFormula.AdelicFixedLevelSmoothing
import Langlands.TraceFormula.AdelicGroupAutomorphism

/-! # Compact open smoothing levels invariant under a periodic twist -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory Function
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Hecke
open Langlands.GroupScheme AdelicGroupAutomorphism

section Level

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

omit [IsTopologicalGroup H] in
private theorem mem_openSubgroup_finset_inf (S : Finset ℕ) (U : ℕ → OpenSubgroup H) (x : H) :
    x ∈ S.inf U ↔ ∀ j ∈ S, x ∈ U j := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih => simp [Finset.inf_insert, ih]

/-- A periodic automorphism has an invariant compact open subgroup inside any
prescribed compact open subgroup. -/
theorem exists_periodicCompactOpenRefinement (φ : H ≃ₜ* H) {m : ℕ} (hm : m ≠ 0)
    (hφ : ∀ x, (⇑φ)^[m] x = x) (K : OpenSubgroup H) (hK : IsCompact (K : Set H)) :
    ∃ U : OpenSubgroup H, U ≤ K ∧ IsCompact (U : Set H) ∧ (∀ x, φ x ∈ U ↔ x ∈ U) := by
  let U := (Finset.range m).inf fun j =>
    K.comap (QuotientIntegration.iterateEquiv φ j).toMonoidHom (QuotientIntegration.iterateEquiv φ j).continuous
  have hU (x : H) : x ∈ U ↔ ∀ j < m, (⇑φ)^[j] x ∈ K := by
    unfold U
    simp only [mem_openSubgroup_finset_inf, Finset.mem_range]
    change (∀ j < m, QuotientIntegration.iterateEquiv φ j x ∈ K) ↔ _
    simp only [QuotientIntegration.iterateEquiv_apply]
  have hle : U ≤ K := fun x hx => (hU x).mp hx 0 (Nat.pos_of_ne_zero hm)
  refine ⟨U, hle, hK.of_isClosed_subset U.isClosed hle, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    apply (hU x).mpr
    intro j hj
    cases j with
    | zero =>
        have h := (hU (φ x)).mp hx (m - 1) (by omega)
        have he : (m - 1).succ = m := by omega
        rw [← Function.iterate_succ_apply, he, hφ] at h
        exact h
    | succ j =>
        rw [Function.iterate_succ_apply]
        exact (hU (φ x)).mp hx j (by omega)
  · intro hx
    apply (hU (φ x)).mpr
    intro j hj
    rw [← Function.iterate_succ_apply]
    obtain h | h := (Nat.succ_le_of_lt hj).lt_or_eq
    · exact (hU x).mp hx _ h
    · rw [h, hφ]
      exact hle hx

end Level

section Adelic

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]

local notation "A∞" => InfiniteAdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G
local notation "A" => AdelicGroupPoints F G

private local instance levelMeasurableSpace : MeasurableSpace Af := borel _
private local instance levelBorelSpace : BorelSpace Af := ⟨rfl⟩

/-- The finite component of an adelic group automorphism. -/
def finiteAdelicAut (τ : Aut G) : Af ≃ₜ* Af where
  toFun x := finite F G (adelicAut F τ (ofFinite F G x))
  invFun x := finite F G ((adelicAut F τ).symm (ofFinite F G x))
  left_inv x := by
    simp only [adelicAut_apply, adelicAut_symm_apply, finite_map, finite_ofFinite,
      affinePointsTarget_apply, Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id,
      Grp.id_hom_hom, Category.comp_id]
  right_inv x := by
    simp only [adelicAut_apply, adelicAut_symm_apply, finite_map, finite_ofFinite,
      affinePointsTarget_apply, Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id,
      Grp.id_hom_hom, Category.comp_id]
  map_mul' x y := by rw [map_mul, map_mul, map_mul]
  continuous_toFun := (finite F G).continuous.comp
    ((adelicAut F τ).continuous.comp (ofFinite F G).continuous)
  continuous_invFun := (finite F G).continuous.comp
    ((adelicAut F τ).symm.continuous.comp (ofFinite F G).continuous)

/-- The finite projection intertwines the full twist and its finite component. -/
theorem finiteAdelicAut_finite (τ : Aut G) (x : A) :
    finiteAdelicAut F G τ (finite F G x) = finite F G (adelicAut F τ x) := by
  change finite F G (adelicAut F τ (ofFinite F G (finite F G x))) = _
  simp only [adelicAut_apply, finite_map, finite_ofFinite]

/-- The finite component has a positive period whenever the scheme automorphism does. -/
theorem finiteAdelicAut_isOfFinOrder_iterate (τ : Aut G) (hτ : IsOfFinOrder τ) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ x, (⇑(finiteAdelicAut F G τ))^[m] x = x := by
  obtain ⟨m, hm, hperiod⟩ := adelicAut_isOfFinOrder_iterate F τ hτ
  refine ⟨m, hm, fun x => ?_⟩
  have h : Semiconj (finite F G) (adelicAut F τ) (finiteAdelicAut F G τ) :=
    fun g => (finiteAdelicAut_finite F G τ g).symm
  have hx := h.iterate_right m (ofFinite F G x)
  rw [hperiod, finite_ofFinite] at hx
  exact hx.symm

/-- With an invariant infinite factor, any prescribed compact open finite level can be
refined to one whose normalized indicator gives an invariant smoothing weight at index zero.
The full adelic twist preserves the canonical Haar measure. -/
def AdelicPeriodicSmoothingLevelStatement : Prop :=
  ∀ [LocallyOfFiniteType G.X.hom] (τ : Aut G), IsOfFinOrder τ →
    ∀ (mInf : Measure A∞) (mFin : Measure Af) (f : A∞ → ℂ),
      (∀ x : A, f (infinite F G (adelicAut F τ x)) = f (infinite F G x)) →
      ∀ (K : OpenSubgroup Af), IsCompact (K : Set Af) →
        MeasurePreserving (adelicAut F τ) (Measure.haar : Measure A) Measure.haar ∧
        ∃ (U : OpenSubgroup Af) (hU : IsCompact (U : Set Af)), U ≤ K ∧
          (∀ x, finiteAdelicAut F G τ x ∈ U ↔ x ∈ U) ∧
          (∀ a, adelicSmoothingWeight F G mInf f (HeckeAlgebra.normalizedIndicator mFin U hU) 0
              (adelicAut F τ a) =
            adelicSmoothingWeight F G mInf f (HeckeAlgebra.normalizedIndicator mFin U hU) 0 a)

/-- Intersect the finitely many preimages of the level under the finite twist. -/
theorem adelicPeriodicSmoothingLevel : AdelicPeriodicSmoothingLevelStatement F G := by
  intro _ τ hτ mInf mFin f hf K hK
  obtain ⟨m, hm, hper⟩ := adelicAut_isOfFinOrder_iterate F τ hτ
  refine ⟨measurePreserving_of_iterate (adelicAut F τ) hm hper Measure.haar, ?_⟩
  obtain ⟨j, hj, hjper⟩ := finiteAdelicAut_isOfFinOrder_iterate F G τ hτ
  obtain ⟨U, hle, hU, hfix⟩ := exists_periodicCompactOpenRefinement
    (finiteAdelicAut F G τ) hj hjper K hK
  refine ⟨U, hU, hle, hfix, fun a => ?_⟩
  have he : (U : Set Af).indicator (fun _ => (1 : ℂ)) (finite F G (adelicAut F τ a)) =
      (U : Set Af).indicator (fun _ => (1 : ℂ)) (finite F G a) := by
    rw [← finiteAdelicAut_finite F G τ]
    by_cases ha : finite F G a ∈ U
    · rw [Set.indicator_of_mem ((hfix _).mpr ha), Set.indicator_of_mem ha]
    · rw [Set.indicator_of_notMem (fun h => ha ((hfix _).mp h)), Set.indicator_of_notMem ha]
  simp only [adelicSmoothingWeight, positiveConvolutionPower_zero, hf,
    HeckeAlgebra.normalizedIndicator_apply, he]

end Adelic

end Langlands.TraceFormula
