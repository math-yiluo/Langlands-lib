import Langlands.Algebra.DivisionFieldEmbeddingsProof
import Langlands.BaseChange.RegularCyclicBasis
import Langlands.TraceFormula.DivisionAlgebraSimpleTraceComparisonStatement

/-! # Matching rational conjugacy by characteristic polynomials -/

noncomputable section

universe u

open CategoryTheory Polynomial
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.CentralSimple Langlands.JacquetLanglands Langlands.BaseChange
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula

section Division

variable (F A : Type u) [Field F] [DivisionRing A] [Algebra F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]

/-- The reduced characteristic polynomial is constant on unit-conjugacy classes. -/
theorem reducedCharpoly_units_conj (x z : Aˣ) :
    reducedCharpoly F A ((z⁻¹ * x * z : Aˣ) : A) = reducedCharpoly F A (x : A) := by
  let L := finiteGaloisSplittingField F A
  let e := finiteGaloisSplittingChart F A
  let j := e.toMonoidHom.comp (Algebra.TensorProduct.includeRight :
    A →ₐ[F] L ⊗[F] A).toMonoidHom
  let z' := Units.map j z
  apply Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective F L)
  rw [reducedCharpoly_map_chart F A e, reducedCharpoly_map_chart F A e]
  change (j ((z⁻¹ * x * z : Aˣ) : A)).charpoly = (j (x : A)).charpoly
  have hinv : j ((z⁻¹ : Aˣ) : A) = ((z'⁻¹ : _ˣ) : _) := by
    change (Units.map j z⁻¹).val = _
    rw [map_inv]
  simp only [Units.val_mul, map_mul, hinv, show j (z : A) = z'.val from rfl]
  rw [Matrix.coe_units_inv]
  exact Matrix.charpoly_units_conj' z' (j (x : A))

/-- Two division-algebra units with the same separable reduced characteristic polynomial
are conjugate over the base field. -/
theorem exists_divisionUnit_conj_of_reducedCharpoly_eq {x y : Aˣ}
    (hs : (reducedCharpoly F A (x : A)).Separable)
    (hp : reducedCharpoly F A (x : A) = reducedCharpoly F A (y : A)) :
    ∃ z : Aˣ, z⁻¹ * x * z = y := by
  let p := reducedCharpoly F A (x : A)
  let E := AdjoinRoot p
  have : Fact (Irreducible p) := ⟨irreducible_reducedCharpoly_of_separable F A _ hs⟩
  let : Field E := inferInstanceAs (Field (AdjoinRoot p))
  have : Module.Finite F E := (AdjoinRoot.powerBasis' (reducedCharpoly_monic F A _)).finite
  have hx : aeval (x : A) p = 0 :=
    CentralDivision.aeval_reducedCharpoly F A _
  have hy : aeval (y : A) p = 0 := by
    change aeval (y : A) (reducedCharpoly F A (x : A)) = 0
    rw [hp]
    exact CentralDivision.aeval_reducedCharpoly F A _
  have hker (a : A) (ha : aeval a p = 0) :
      ∀ q ∈ Ideal.span {p}, aeval a q = 0 := by
    intro q hq
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.mp hq
    rw [map_mul, ha, mul_zero]
  let f : E →ₐ[F] A := Ideal.Quotient.liftₐ _ (aeval (x : A)) (hker x hx)
  let g : E →ₐ[F] A := Ideal.Quotient.liftₐ _ (aeval (y : A)) (hker y hy)
  obtain ⟨z, hz⟩ := CentralDivision.fieldEmbeddingsConjugate F A E g f
  have h := hz (AdjoinRoot.root p)
  have hfx : f (AdjoinRoot.root p) = (x : A) :=
    (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _)
  have hgy : g (AdjoinRoot.root p) = (y : A) :=
    (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _)
  rw [hfx, hgy] at h
  exact ⟨z⁻¹, Units.ext (by simpa only [inv_inv, Units.val_mul] using h.symm)⟩

end Division

section Matrix

variable {F : Type u} [Field F] {n : ℕ}

/-- In the separable case the rational characteristic polynomial determines the
conjugacy class of the invertible matrix. -/
theorem exists_generalLinear_conj_of_charpoly_eq {x y : GL (Fin n) F}
    (hs : x.val.charpoly.Separable) (hp : x.val.charpoly = y.val.charpoly) :
    ∃ z : GL (Fin n) F, z⁻¹ * x * z = y := by
  obtain ⟨v, hv⟩ := regularCyclicBasis F n x.val hs
  obtain ⟨w, hw⟩ := regularCyclicBasis F n y.val (hp ▸ hs)
  let z := hv.unit * hw.unit⁻¹
  have hz : x * z = z * y := Units.ext (cyclicBasis_conjugator hv hw hp)
  exact ⟨z, by rw [mul_assoc, hz, ← mul_assoc, inv_mul_cancel, one_mul]⟩

end Matrix

/-- The rational coefficient points of the division group identify with units of the
original algebra, with underlying map `finiteAlgebraRationalUnit`. -/
def finiteAlgebraRationalUnitEquiv (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] :
    RationalGroupPoints F (FiniteAlgebraUnits.groupScheme (Module.finBasis F A)) ≃* Aˣ :=
  (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (CommAlgCat.of F F)).trans
    (Units.mapEquiv (Algebra.TensorProduct.lid F A).toMulEquiv)

@[simp] theorem finiteAlgebraRationalUnitEquiv_apply
    {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
    (r : RationalGroupPoints F (FiniteAlgebraUnits.groupScheme (Module.finBasis F A))) :
    finiteAlgebraRationalUnitEquiv F A r = finiteAlgebraRationalUnit r := rfl

end Langlands.TraceFormula
