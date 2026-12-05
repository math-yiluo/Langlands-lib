import Langlands.TraceFormula.CyclicInductionGoodPlaces
import Langlands.TraceFormula.CyclicInductionAdelicEmbedding

/-!
# The local restriction-of-scalars embedding and its centralizers

Let `L/K` be an extension of number fields, `b` a `K`-basis of `L`, `i` a place of `K`, `K_i` the
completion and `E_i = K_i ⊗_K L` with its topology of finite `K_i`-module. The local embedding
`ι_i = algebraRestrictionEmbedding (localBasis K L b i) m : GL_m(E_i) → GL_{ml}(K_i)` is continuous
with a continuous left inverse on its image, sends the image `r'_i` of `r' ∈ GL_m(L)` to the image of
`ι_b(r')`, and, when `ι_b(r')` is regular semisimple, restricts to an isomorphism of topological
groups between the centralizers of `r'_i` and of `ι_i(r'_i)`, which are commutative.
See `CyclicInductionLocalCentralizer.md`.
-/

noncomputable section

universe u

open scoped TensorProduct
open Langlands.Global Langlands.BaseChange Langlands.JacquetLanglands

namespace Langlands.TraceFormula

open scoped Langlands.TraceFormula.PlaceCompletion

set_option linter.unusedSectionVars false

variable (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {l : ℕ} (b : Module.Basis (Fin l) K L) (m : ℕ)
  (i : Place K)

/-- The image `r'_i ∈ GL_m(E_i)` of `r' ∈ GL_m(L)`. -/
abbrev localRational (r' : GL (Fin m) L) : GL (Fin m) (LocalBaseChangeAlgebra K L i) :=
  Matrix.GeneralLinearGroup.map (upperRationalLocalMap K L i).toRingHom r'

/-- `ι_i(r'_i)` is the image of `ι_b(r')` in `GL_{ml}(K_i)`. -/
theorem algebraRestrictionEmbedding_localRational (r' : GL (Fin m) L) :
    algebraRestrictionEmbedding (localBasis K L b i) m (localRational K L m i r') =
      Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K i))
        (restrictionEmbedding b m r') := by
  ext : 1
  exact algebraRestrictionMatrixAlgHom_baseChange_includeRight (A := placeCompletion K i) b m
    (r' : Matrix (Fin m) (Fin m) L)

theorem continuous_localRestrictionMatrix :
    Continuous (algebraRestrictionMatrixAlgHom (localBasis K L b i) m :
      Matrix (Fin m) (Fin m) (LocalBaseChangeAlgebra K L i) →
        Matrix (Fin (m * l)) (Fin (m * l)) (placeCompletion K i)) := by
  refine continuous_pi fun p => continuous_pi fun q => ?_
  obtain ⟨⟨a, k⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨c, k'⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [algebraRestrictionMatrixAlgHom_apply, Algebra.leftMulMatrix_eq_repr_mul]
  have hcoord : Continuous ((localBasis K L b i).coord k) :=
    IsModuleTopology.continuous_of_linearMap _
  have hentry : Continuous fun X : Matrix (Fin m) (Fin m) (LocalBaseChangeAlgebra K L i) =>
      X a c * localBasis K L b i k' :=
    (((continuous_apply c).comp (continuous_apply a)) :
      Continuous fun X : Matrix (Fin m) (Fin m) (LocalBaseChangeAlgebra K L i) => X a c).mul
        continuous_const
  exact hcoord.comp hentry

theorem continuous_localRestriction :
    Continuous (algebraRestrictionEmbedding (localBasis K L b i) m) := by
  rw [Units.continuous_iff]
  constructor
  · exact (continuous_localRestrictionMatrix K L b m i).comp Units.continuous_val
  · change Continuous fun X : GL (Fin m) (LocalBaseChangeAlgebra K L i) =>
      ((algebraRestrictionEmbedding (localBasis K L b i) m X⁻¹ :
        GL (Fin (m * l)) (placeCompletion K i)) :
          Matrix (Fin (m * l)) (Fin (m * l)) (placeCompletion K i))
    exact (continuous_localRestrictionMatrix K L b m i).comp Units.continuous_coe_inv

/-- The continuous left inverse of the local restriction embedding on its image. -/
def localRestrictionInverse (Z : Matrix (Fin (m * l)) (Fin (m * l)) (placeCompletion K i)) :
    Matrix (Fin m) (Fin m) (LocalBaseChangeAlgebra K L i) := fun a c =>
  (∑ k, Z (finProdFinEquiv (a, k)) (finProdFinEquiv (c, basisIndex K L b)) •
      localBasis K L b i k) *
    upperRationalLocalMap K L i (b (basisIndex K L b))⁻¹

theorem localRestrictionInverse_algebraRestrictionMatrixAlgHom
    (X : Matrix (Fin m) (Fin m) (LocalBaseChangeAlgebra K L i)) :
    localRestrictionInverse K L b m i
        (algebraRestrictionMatrixAlgHom (localBasis K L b i) m X) = X := by
  ext a c
  simp only [localRestrictionInverse, algebraRestrictionMatrixAlgHom_apply,
    Algebra.leftMulMatrix_eq_repr_mul]
  rw [(localBasis K L b i).sum_repr, localBasis_apply, mul_assoc, ← map_mul,
    mul_inv_cancel₀ (b.ne_zero _), map_one, mul_one]

theorem continuous_localRestrictionInverse :
    Continuous (localRestrictionInverse K L b m i) := by
  refine continuous_pi fun a => continuous_pi fun c => ?_
  refine Continuous.mul ?_ continuous_const
  refine continuous_finsetSum _ fun k _ => ?_
  have h1 : Continuous fun Z : Matrix (Fin (m * l)) (Fin (m * l)) (placeCompletion K i) =>
      Z (finProdFinEquiv (a, k)) (finProdFinEquiv (c, basisIndex K L b)) :=
    (continuous_apply _).comp (continuous_apply _)
  exact h1.smul continuous_const

section Centralizer

variable {K L b m i}

theorem exists_localRestrictionMatrix_eq_of_commute (r' : GL (Fin m) L)
    (hr : IsRegularSemisimple (restrictionEmbedding b m r'))
    (z : Matrix (Fin (m * l)) (Fin (m * l)) (placeCompletion K i))
    (hz : Commute z (Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K i))
      (restrictionEmbedding b m r') : Matrix (Fin (m * l)) (Fin (m * l)) (placeCompletion K i))) :
    ∃ W : Matrix (Fin m) (Fin m) (LocalBaseChangeAlgebra K L i),
      algebraRestrictionMatrixAlgHom (localBasis K L b i) m W = z := by
  obtain ⟨c, hc⟩ := mem_range_of_commute_restriction_baseChange (A := placeCompletion K i) b m
    (r' : Matrix (Fin m) (Fin m) L) hr z hz
  exact ⟨_, hc.symm⟩

theorem localRestriction_inverse_of_commute (r' : GL (Fin m) L)
    (hr : IsRegularSemisimple (restrictionEmbedding b m r'))
    (z : Matrix (Fin (m * l)) (Fin (m * l)) (placeCompletion K i))
    (hz : Commute z (Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K i))
      (restrictionEmbedding b m r') : Matrix (Fin (m * l)) (Fin (m * l)) (placeCompletion K i))) :
    algebraRestrictionMatrixAlgHom (localBasis K L b i) m
      (localRestrictionInverse K L b m i z) = z := by
  obtain ⟨W, rfl⟩ := exists_localRestrictionMatrix_eq_of_commute r' hr z hz
  rw [localRestrictionInverse_algebraRestrictionMatrixAlgHom]

/-- The isomorphism, given by `ι_i`, of the centralizer of `r'_i` in `GL_m(E_i)` with the centralizer
of `ι_i(r'_i)` in `GL_{ml}(K_i)`, for `ι_b(r')` regular semisimple. -/
def localInductionCentralizerEquiv (r' : GL (Fin m) L)
    (hr : IsRegularSemisimple (restrictionEmbedding b m r')) :
    twistedCentralizer (MonoidHom.id (GL (Fin m) (LocalBaseChangeAlgebra K L i)))
        (localRational K L m i r') ≃ₜ*
      twistedCentralizer (MonoidHom.id (GL (Fin (m * l)) (placeCompletion K i)))
        (algebraRestrictionEmbedding (localBasis K L b i) m (localRational K L m i r')) where
  toFun c := ⟨algebraRestrictionEmbedding (localBasis K L b i) m c.val, by
    have hc := (mem_twistedCentralizer_id_iff _ _).mp c.property
    rw [mem_twistedCentralizer_id_iff, ← map_mul, ← map_mul, hc]⟩
  invFun z :=
    have hcomm : ∀ w : twistedCentralizer (MonoidHom.id (GL (Fin (m * l)) (placeCompletion K i)))
        (algebraRestrictionEmbedding (localBasis K L b i) m (localRational K L m i r')),
        Commute ((w.val : GL (Fin (m * l)) (placeCompletion K i)) :
          Matrix (Fin (m * l)) (Fin (m * l)) (placeCompletion K i))
          (Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K i))
            (restrictionEmbedding b m r') : Matrix (Fin (m * l)) (Fin (m * l))
              (placeCompletion K i)) := fun w => by
      have h := (mem_twistedCentralizer_id_iff _ _).mp w.property
      have h' : (w.val : GL (Fin (m * l)) (placeCompletion K i)) *
          Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K i))
            (restrictionEmbedding b m r') =
          Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K i))
            (restrictionEmbedding b m r') * w.val := by
        rw [← algebraRestrictionEmbedding_localRational]
        exact h
      exact congrArg Units.val h'
    have hmul : ∀ (u v : twistedCentralizer
        (MonoidHom.id (GL (Fin (m * l)) (placeCompletion K i)))
        (algebraRestrictionEmbedding (localBasis K L b i) m (localRational K L m i r'))),
        ((u.val : GL (Fin (m * l)) (placeCompletion K i)) :
          Matrix (Fin (m * l)) (Fin (m * l)) (placeCompletion K i)) * v.val = 1 →
        localRestrictionInverse K L b m i u.val.val *
          localRestrictionInverse K L b m i v.val.val = 1 := by
      intro u v huv
      apply algebraRestrictionMatrixAlgHom_injective m (localBasis K L b i)
      rw [map_mul, localRestriction_inverse_of_commute r' hr _ (hcomm u),
        localRestriction_inverse_of_commute r' hr _ (hcomm v), huv, map_one]
    let X : GL (Fin m) (LocalBaseChangeAlgebra K L i) :=
      ⟨localRestrictionInverse K L b m i z.val.val,
        localRestrictionInverse K L b m i (z⁻¹).val.val,
        hmul z z⁻¹ (by
          change ((z * z⁻¹ : twistedCentralizer _ _).val :
            Matrix (Fin (m * l)) (Fin (m * l)) (placeCompletion K i)) = 1
          rw [mul_inv_cancel]
          rfl),
        hmul z⁻¹ z (by
          change ((z⁻¹ * z : twistedCentralizer _ _).val :
            Matrix (Fin (m * l)) (Fin (m * l)) (placeCompletion K i)) = 1
          rw [inv_mul_cancel]
          rfl)⟩
    have hX : algebraRestrictionEmbedding (localBasis K L b i) m X = z.val := by
      ext : 1
      exact localRestriction_inverse_of_commute r' hr _ (hcomm z)
    ⟨X, by
      rw [mem_twistedCentralizer_id_iff]
      apply Units.map_injective (f := (algebraRestrictionMatrixAlgHom (localBasis K L b i) m).toMonoidHom)
        (algebraRestrictionMatrixAlgHom_injective m (localBasis K L b i))
      have h := (mem_twistedCentralizer_id_iff _ _).mp z.property
      change algebraRestrictionEmbedding (localBasis K L b i) m (X * localRational K L m i r') =
        algebraRestrictionEmbedding (localBasis K L b i) m (localRational K L m i r' * X)
      rw [map_mul, map_mul, hX, h]⟩
  left_inv c := by
    apply Subtype.ext
    ext : 1
    exact localRestrictionInverse_algebraRestrictionMatrixAlgHom K L b m i c.val.val
  right_inv z := by
    apply Subtype.ext
    ext : 1
    have hz : Commute ((z.val : GL (Fin (m * l)) (placeCompletion K i)) :
        Matrix (Fin (m * l)) (Fin (m * l)) (placeCompletion K i))
        (Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K i))
          (restrictionEmbedding b m r') : Matrix (Fin (m * l)) (Fin (m * l))
            (placeCompletion K i)) := by
      have h := (mem_twistedCentralizer_id_iff _ _).mp z.property
      have h' : (z.val : GL (Fin (m * l)) (placeCompletion K i)) *
          Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K i))
            (restrictionEmbedding b m r') =
          Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K i))
            (restrictionEmbedding b m r') * z.val := by
        rw [← algebraRestrictionEmbedding_localRational]
        exact h
      exact congrArg Units.val h'
    exact localRestriction_inverse_of_commute r' hr _ hz
  map_mul' c d := by
    apply Subtype.ext
    exact map_mul (algebraRestrictionEmbedding (localBasis K L b i) m) c.val d.val
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_localRestriction K L b m i).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    rw [Units.continuous_iff]
    constructor
    · exact (continuous_localRestrictionInverse K L b m i).comp
        (Units.continuous_val.comp continuous_subtype_val)
    · exact (continuous_localRestrictionInverse K L b m i).comp
        (Units.continuous_val.comp (continuous_subtype_val.comp continuous_inv))

@[simp] theorem localInductionCentralizerEquiv_apply (r' : GL (Fin m) L)
    (hr : IsRegularSemisimple (restrictionEmbedding b m r'))
    (c : twistedCentralizer (MonoidHom.id (GL (Fin m) (LocalBaseChangeAlgebra K L i)))
      (localRational K L m i r')) :
    (localInductionCentralizerEquiv r' hr c : GL (Fin (m * l)) (placeCompletion K i)) =
      algebraRestrictionEmbedding (localBasis K L b i) m c := rfl

/-- The centralizer of `ι_i(r'_i)` is commutative: its elements are polynomials in `ι_i(r'_i)`. -/
theorem localCentralizer_mul_comm (r' : GL (Fin m) L)
    (hr : IsRegularSemisimple (restrictionEmbedding b m r'))
    (u v : twistedCentralizer (MonoidHom.id (GL (Fin (m * l)) (placeCompletion K i)))
      (algebraRestrictionEmbedding (localBasis K L b i) m (localRational K L m i r'))) :
    u * v = v * u := by
  have hcomm : ∀ w : twistedCentralizer (MonoidHom.id (GL (Fin (m * l)) (placeCompletion K i)))
      (algebraRestrictionEmbedding (localBasis K L b i) m (localRational K L m i r')),
      ∃ c : Fin (m * l) → placeCompletion K i,
        ((w.val : GL (Fin (m * l)) (placeCompletion K i)) :
          Matrix (Fin (m * l)) (Fin (m * l)) (placeCompletion K i)) =
        ∑ k : Fin (m * l), c k • ((restrictionEmbedding b m r' : Matrix (Fin (m * l))
          (Fin (m * l)) K) ^ (k : ℕ)).map (algebraMap K (placeCompletion K i)) := fun w => by
    have h := (mem_twistedCentralizer_id_iff _ _).mp w.property
    have h' : (w.val : GL (Fin (m * l)) (placeCompletion K i)) *
        Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K i))
          (restrictionEmbedding b m r') =
        Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K i))
          (restrictionEmbedding b m r') * w.val := by
      rw [← algebraRestrictionEmbedding_localRational]
      exact h
    exact exists_eq_sum_pow_of_commute_map _ hr _ (congrArg Units.val h')
  obtain ⟨cu, hu⟩ := hcomm u
  obtain ⟨cv, hv⟩ := hcomm v
  apply Subtype.ext
  apply Units.ext
  change ((u.val : GL (Fin (m * l)) (placeCompletion K i)) :
      Matrix (Fin (m * l)) (Fin (m * l)) (placeCompletion K i)) * v.val = v.val * u.val
  rw [hu, hv, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (cv k) (cu k'), ← Matrix.map_mul,
    ← Matrix.map_mul, ← pow_add, ← pow_add, add_comm]

/-- The centralizer of `r'_i` is commutative. -/
theorem localRationalCentralizer_mul_comm (r' : GL (Fin m) L)
    (hr : IsRegularSemisimple (restrictionEmbedding b m r'))
    (u v : twistedCentralizer (MonoidHom.id (GL (Fin m) (LocalBaseChangeAlgebra K L i)))
      (localRational K L m i r')) : u * v = v * u := by
  apply (localInductionCentralizerEquiv r' hr).injective
  rw [map_mul, map_mul, localCentralizer_mul_comm r' hr]

end Centralizer

end Langlands.TraceFormula
