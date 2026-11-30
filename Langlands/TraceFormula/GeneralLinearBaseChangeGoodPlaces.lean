import Langlands.TraceFormula.GeneralLinearBaseChangePlaceData
import Langlands.TraceFormula.IntegralCentralizerCoset
import Mathlib.RingTheory.Polynomial.Subring
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Good finite places for rational data in cyclic base change of `GL_n`

For a finite extension `L/K` of number fields:

* an element of `K` lies in `O_v` for all but finitely many finite places `v`, and the image of
  an element of `L` in `E_v = K_v ⊗_K L` lies in `O_{E_v}` for all but finitely many `v`; so a
  matrix of `GL_n(L)` (resp. `GL_n(K)`) lies in `GL_n(O_{E_v})` (resp. `GL_n(O_v)`) at almost
  all `v`, and a matrix of `GL_n(K)` with separable characteristic polynomial has, at almost
  all `v`, an integral characteristic polynomial that is separable over `O_v`;
* `O_{E_v} ∩ K_v = O_v`, as every element of `O_{E_v}` is integral over `O_v`; hence a matrix of
  `GL_n(K_v)` lies in `GL_n(O_{E_v})` exactly when it lies in `GL_n(O_v)`.

See `GeneralLinearBaseChangeGoodPlaces.md`.
-/

noncomputable section

universe u

open scoped NumberField
open Polynomial
open Langlands.Global Langlands.BaseChange Langlands.GeneralLinearGroup

namespace Langlands.TraceFormula

open scoped Langlands.TraceFormula.PlaceCompletion

set_option linter.unusedSectionVars false

variable (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

/-- The integers `O_v ⊂ K_v` as a subring of `placeCompletion K (.inr v)`. -/
abbrev placeIntegers (v : FinitePlace K) : Subring (placeCompletion K (.inr v)) :=
  (v.adicCompletionIntegers K).toSubring

instance placeIntegers_isLocalRing (v : FinitePlace K) : IsLocalRing (placeIntegers K v) :=
  inferInstanceAs (IsLocalRing (v.adicCompletionIntegers K))

/-- An element of `K` is integral at all but finitely many finite places. -/
theorem eventually_algebraMap_mem_placeIntegers (x : K) :
    ∀ᶠ v : FinitePlace K in Filter.cofinite,
      algebraMap K (placeCompletion K (.inr v)) x ∈ placeIntegers K v := by
  have h := (algebraMap K (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) x).cofinite_mem_adicCompletionIntegers
  filter_upwards [h] with v hv
  rw [IsDedekindDomain.FiniteAdeleRing.algebraMap_apply] at hv
  exact hv

/-- Finitely many elements of `K` are integral at all but finitely many finite places. -/
theorem eventually_forall_algebraMap_mem_placeIntegers {ι : Type*} [Finite ι] (x : ι → K) :
    ∀ᶠ v : FinitePlace K in Filter.cofinite,
      ∀ j, algebraMap K (placeCompletion K (.inr v)) (x j) ∈ placeIntegers K v :=
  Filter.eventually_all.mpr fun j => eventually_algebraMap_mem_placeIntegers K (x j)

/-- An element of a field integral over a valuation subring lies in it. -/
theorem _root_.ValuationSubring.mem_of_isIntegral_toSubring {F : Type*} [Field F]
    (V : ValuationSubring F) {x : F} (hx : IsIntegral V.toSubring x) : x ∈ V := by
  have hv : V.valuation.Integers V.toSubring :=
    ⟨Subtype.val_injective, fun y => (V.valuation_le_one_iff _).mpr y.2,
      fun r hr => ⟨⟨r, (V.valuation_le_one_iff r).mp hr⟩, rfl⟩⟩
  exact (V.valuation_le_one_iff x).mp (hv.mem_of_integral hx)

/-- The coefficients `O_v` map into `O_{E_v}`. -/
theorem algebraMap_mem_localIntegers (v : FinitePlace K) {c : placeCompletion K (.inr v)}
    (hc : c ∈ placeIntegers K v) :
    algebraMap (placeCompletion K (.inr v)) (LocalBaseChangeAlgebra K L (.inr v)) c ∈
      localIntegers K L v :=
  Subring.subset_closure (Or.inl ⟨⟨c, hc⟩, rfl⟩)

/-- The integers `𝓞_L` map into `O_{E_v}`. -/
theorem upperRationalLocalMap_mem_localIntegers (v : FinitePlace K) (y : 𝓞 L) :
    upperRationalLocalMap K L (.inr v) (y : L) ∈ localIntegers K L v :=
  Subring.subset_closure (Or.inr ⟨y, rfl⟩)

/-- The image of an element of `L` in `E_v` is integral at all but finitely many finite
places. -/
theorem eventually_upperRationalLocalMap_mem_localIntegers (ρ : L) :
    ∀ᶠ v : FinitePlace K in Filter.cofinite,
      upperRationalLocalMap K L (.inr v) ρ ∈ localIntegers K L v := by
  have : NumberField L := inferInstance
  have hρ : IsAlgebraic ℤ ρ :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ (x := ρ)).mpr (Algebra.IsAlgebraic.isAlgebraic ρ)
  obtain ⟨d, hd, hint⟩ := hρ.exists_integral_multiple
  let α : 𝓞 L := ⟨d • ρ, hint⟩
  have hdK : ((d : K)) ≠ 0 := by exact_mod_cast hd
  filter_upwards [eventually_algebraMap_mem_placeIntegers K ((d : K)⁻¹)] with v hv
  have heq : upperRationalLocalMap K L (.inr v) ρ =
      algebraMap (placeCompletion K (.inr v)) (LocalBaseChangeAlgebra K L (.inr v))
        (algebraMap K (placeCompletion K (.inr v)) ((d : K)⁻¹)) *
        upperRationalLocalMap K L (.inr v) (α : L) := by
    have hα : (α : L) = algebraMap K L (d : K) * ρ := by
      change d • ρ = _
      rw [zsmul_eq_mul, map_intCast]
    rw [hα, map_mul, ← IsScalarTower.algebraMap_apply, (upperRationalLocalMap K L (.inr v)).commutes,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdK, map_one, one_mul]
  rw [heq]
  exact mul_mem (algebraMap_mem_localIntegers K L v hv)
    (upperRationalLocalMap_mem_localIntegers K L v α)

variable (n : ℕ)

/-- A matrix of `GL_n(L)` lies in `GL_n(O_{E_v})` at all but finitely many `v`. -/
theorem eventually_map_mem_localIntegers (y : GL (Fin n) L) :
    ∀ᶠ v : FinitePlace K in Filter.cofinite,
      Matrix.GeneralLinearGroup.map (upperRationalLocalMap K L (.inr v)).toRingHom y ∈
        integralSubgroup (Fin n) (localIntegers K L v) := by
  have h1 : ∀ᶠ v : FinitePlace K in Filter.cofinite, ∀ p : Fin n × Fin n,
      upperRationalLocalMap K L (.inr v) (y p.1 p.2) ∈ localIntegers K L v :=
    Filter.eventually_all.mpr fun p => eventually_upperRationalLocalMap_mem_localIntegers K L _
  have h2 : ∀ᶠ v : FinitePlace K in Filter.cofinite, ∀ p : Fin n × Fin n,
      upperRationalLocalMap K L (.inr v) (y⁻¹ p.1 p.2) ∈ localIntegers K L v :=
    Filter.eventually_all.mpr fun p => eventually_upperRationalLocalMap_mem_localIntegers K L _
  filter_upwards [h1, h2] with v hv1 hv2
  rw [mem_integralSubgroup]
  refine ⟨fun a b => hv1 (a, b), fun a b => ?_⟩
  rw [← map_inv]
  exact hv2 (a, b)

/-- Every element of `O_{E_v}` is integral over `O_v`. -/
theorem isIntegral_of_mem_localIntegers (v : FinitePlace K)
    {z : LocalBaseChangeAlgebra K L (.inr v)} (hz : z ∈ localIntegers K L v) :
    letI : Algebra (placeIntegers K v) (LocalBaseChangeAlgebra K L (.inr v)) :=
      ((algebraMap (placeCompletion K (.inr v)) (LocalBaseChangeAlgebra K L (.inr v))).comp
        (placeIntegers K v).subtype).toAlgebra
    IsIntegral (placeIntegers K v) z := by
  let : Algebra (placeIntegers K v) (LocalBaseChangeAlgebra K L (.inr v)) :=
    ((algebraMap (placeCompletion K (.inr v)) (LocalBaseChangeAlgebra K L (.inr v))).comp
      (placeIntegers K v).subtype).toAlgebra
  have hle : localIntegers K L v ≤
      (integralClosure (placeIntegers K v) (LocalBaseChangeAlgebra K L (.inr v))).toSubring := by
    apply Subring.closure_le.mpr
    rintro z (⟨c, rfl⟩ | ⟨y, rfl⟩)
    · exact isIntegral_algebraMap (R := placeIntegers K v) (x := ⟨(c : v.adicCompletion K), c.2⟩)
    · have hy : IsIntegral ℤ (y : L) := y.2
      have hy' : IsIntegral ℤ (upperRationalLocalMap K L (.inr v) (y : L)) :=
        hy.map ((upperRationalLocalMap K L (.inr v)).toRingHom.toIntAlgHom)
      exact hy'.tower_top
  exact hle hz

/-- `O_{E_v} ∩ K_v = O_v`. -/
theorem algebraMap_mem_localIntegers_iff (v : FinitePlace K) (c : placeCompletion K (.inr v)) :
    algebraMap (placeCompletion K (.inr v)) (LocalBaseChangeAlgebra K L (.inr v)) c ∈
        localIntegers K L v ↔ c ∈ placeIntegers K v := by
  refine ⟨fun h => ?_, algebraMap_mem_localIntegers K L v⟩
  let : Algebra (placeIntegers K v) (LocalBaseChangeAlgebra K L (.inr v)) :=
    ((algebraMap (placeCompletion K (.inr v)) (LocalBaseChangeAlgebra K L (.inr v))).comp
      (placeIntegers K v).subtype).toAlgebra
  have : IsScalarTower (placeIntegers K v) (placeCompletion K (.inr v))
      (LocalBaseChangeAlgebra K L (.inr v)) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hint := isIntegral_of_mem_localIntegers K L v h
  have := localBaseChangeAlgebra_nontrivial K L (.inr v)
  have hinj : Function.Injective (IsScalarTower.toAlgHom (placeIntegers K v)
      (placeCompletion K (.inr v)) (LocalBaseChangeAlgebra K L (.inr v))) :=
    (algebraMap (placeCompletion K (.inr v)) (LocalBaseChangeAlgebra K L (.inr v))).injective
  have hc : IsIntegral (placeIntegers K v) c := (isIntegral_algHom_iff _ hinj).mp hint
  exact ValuationSubring.mem_of_isIntegral_toSubring (v.adicCompletionIntegers K) hc

/-- A matrix of `GL_n(K_v)` lies in `GL_n(O_{E_v})` exactly when it lies in `GL_n(O_v)`. -/
theorem baseChange_mem_localIntegers_iff (v : FinitePlace K)
    (g : GL (Fin n) (placeCompletion K (.inr v))) :
    baseChange (placeCompletion K (.inr v)) (LocalBaseChangeAlgebra K L (.inr v)) n g ∈
        integralSubgroup (Fin n) (localIntegers K L v) ↔
      g ∈ integralSubgroup (Fin n) (placeIntegers K v) := by
  rw [mem_integralSubgroup, mem_integralSubgroup, ← map_inv]
  simp only [baseChange_apply_apply, algebraMap_mem_localIntegers_iff]

/-- A matrix of `GL_n(K)` with separable characteristic polynomial is, at all but finitely
many `v`, in `GL_n(O_v)` with characteristic polynomial separable over `O_v`. -/
theorem eventually_integral_separable (Q₀ : GL (Fin n) K)
    (hsep : (Q₀ : Matrix (Fin n) (Fin n) K).charpoly.Separable) :
    ∀ᶠ v : FinitePlace K in Filter.cofinite,
      ∃ h : Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K (.inr v))) Q₀ ∈
          integralSubgroup (Fin n) (placeIntegers K v),
        (integralMatrixOf (placeIntegers K v)
          ((Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K (.inr v))) Q₀ :
            GL (Fin n) (placeCompletion K (.inr v))) :
              Matrix (Fin n) (Fin n) (placeCompletion K (.inr v))) h.1).charpoly.Separable := by
  set χ := (Q₀ : Matrix (Fin n) (Fin n) K).charpoly with hχ
  obtain ⟨a, b, hab⟩ := hsep
  have hentries := eventually_forall_algebraMap_mem_placeIntegers K
    (fun p : Fin n × Fin n => Q₀ p.1 p.2)
  have hinv := eventually_forall_algebraMap_mem_placeIntegers K
    (fun p : Fin n × Fin n => Q₀⁻¹ p.1 p.2)
  have ha : ∀ᶠ v : FinitePlace K in Filter.cofinite, ∀ c ∈ a.coeffs,
      algebraMap K (placeCompletion K (.inr v)) c ∈ placeIntegers K v :=
    (Filter.eventually_all_finset a.coeffs).mpr fun c _ => eventually_algebraMap_mem_placeIntegers K c
  have hb : ∀ᶠ v : FinitePlace K in Filter.cofinite, ∀ c ∈ b.coeffs,
      algebraMap K (placeCompletion K (.inr v)) c ∈ placeIntegers K v :=
    (Filter.eventually_all_finset b.coeffs).mpr fun c _ => eventually_algebraMap_mem_placeIntegers K c
  filter_upwards [hentries, hinv, ha, hb] with v hv1 hv2 hva hvb
  set O := placeIntegers K v
  set f := algebraMap K (placeCompletion K (.inr v))
  have hmem : Matrix.GeneralLinearGroup.map f Q₀ ∈ integralSubgroup (Fin n) O := by
    rw [mem_integralSubgroup]
    refine ⟨fun i j => hv1 (i, j), fun i j => ?_⟩
    rw [← map_inv]
    exact hv2 (i, j)
  refine ⟨hmem, ?_⟩
  set A := integralMatrixOf O ((Matrix.GeneralLinearGroup.map f Q₀ :
    GL (Fin n) (placeCompletion K (.inr v))) : Matrix (Fin n) (Fin n) (placeCompletion K (.inr v)))
    hmem.1
  have hAmap : A.map O.subtype = (Q₀ : Matrix (Fin n) (Fin n) K).map f :=
    integralMatrixOf_map O _ hmem.1
  have hcharpoly : A.charpoly.map O.subtype = χ.map f := by
    rw [← Matrix.charpoly_map, hAmap, Matrix.charpoly_map]
  have hca : (↑(a.map f).coeffs : Set (placeCompletion K (.inr v))) ⊆ O := by
    intro c hc
    obtain ⟨k, hk, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
    rw [Polynomial.coeff_map]
    have hk' : a.coeff k ≠ 0 := by
      intro h0
      apply Polynomial.mem_support_iff.mp hk
      rw [Polynomial.coeff_map, h0, map_zero]
    exact hva _ (Polynomial.coeff_mem_coeffs hk')
  have hcb : (↑(b.map f).coeffs : Set (placeCompletion K (.inr v))) ⊆ O := by
    intro c hc
    obtain ⟨k, hk, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
    rw [Polynomial.coeff_map]
    have hk' : b.coeff k ≠ 0 := by
      intro h0
      apply Polynomial.mem_support_iff.mp hk
      rw [Polynomial.coeff_map, h0, map_zero]
    exact hvb _ (Polynomial.coeff_mem_coeffs hk')
  refine ⟨(a.map f).toSubring O hca, (b.map f).toSubring O hcb, ?_⟩
  apply Polynomial.map_injective O.subtype Subtype.val_injective
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_toSubring,
    Polynomial.map_toSubring, ← Polynomial.derivative_map, hcharpoly, Polynomial.derivative_map,
    ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hab, Polynomial.map_one,
    Polynomial.map_one]

end Langlands.TraceFormula
