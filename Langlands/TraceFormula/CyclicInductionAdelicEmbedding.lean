import Langlands.TraceFormula.GeneralLinearBaseChangePlaceData
import Langlands.BaseChange.AlgebraRestrictionBaseChange
import Langlands.Global.NumberFieldAdeleModuleTopology
import Langlands.JacquetLanglands.RegularElliptic

/-!
# The adelic restriction-of-scalars embedding `GL_m(𝔸_L) → GL_{ml}(𝔸_K)`

Let `L/K` be an extension of number fields and `b` a `K`-basis of `L` indexed by `Fin l`. The
canonical algebra isomorphism `L ⊗_K 𝔸_K ≅ 𝔸_L` (`numberFieldAdeleTensorEquiv`) and the
exchange of the tensor factors give a ring isomorphism `adeleTensorSwap : 𝔸_L ≅ 𝔸_K ⊗_K L`.
The basis `1 ⊗ b_k` of `𝔸_K ⊗_K L` over `𝔸_K` then defines `adelicRestriction b m`, the embedding
`GL_m(𝔸_L) → GL_{ml}(𝔸_K)`, the adelic form of the embedding `ι_b` of Henniart–Herb 3.1.

This file proves that its entries are the coordinates `adeleBasisEquiv` (so the embedding is
continuous), that it is injective, that it extends `restrictionEmbedding b m` on rational
matrices, that it maps the scalar matrix of an included adele of `K` to the corresponding scalar
matrix, and that its component at a place `i` of `K` is the local embedding of
`GL_m(K_i ⊗_K L)` defined by the basis `1 ⊗ b_k`, applied to the image of the matrix under
`placeRingHom K L i : 𝔸_L → K_i ⊗_K L`. A continuous left inverse is given on the image.
See `CyclicInductionAdelicEmbedding.md`.
-/

noncomputable section

open scoped TensorProduct
open Langlands.Global Langlands.BaseChange

namespace Langlands.TraceFormula

open scoped Langlands.TraceFormula.PlaceCompletion

universe u

variable (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
  [Algebra K L]

/-- The ring isomorphism `𝔸_L ≅ 𝔸_K ⊗_K L`: the inverse of the canonical adelic tensor
comparison followed by the exchange of the factors. -/
def adeleTensorSwap : Adeles L ≃+* Adeles K ⊗[K] L :=
  (numberFieldAdeleTensorEquiv K L).symm.toRingEquiv.trans
    (Algebra.TensorProduct.comm K L (Adeles K)).toRingEquiv

theorem adeleTensorSwap_apply (z : Adeles L) :
    adeleTensorSwap K L z =
      Algebra.TensorProduct.comm K L (Adeles K) ((numberFieldAdeleTensorEquiv K L).symm z) :=
  rfl

theorem adeleTensorSwap_algebraMap (a : L) :
    adeleTensorSwap K L (algebraMap L (Adeles L) a) = (1 : Adeles K) ⊗ₜ[K] a := by
  rw [adeleTensorSwap_apply, numberFieldAdeleTensorEquiv_symm_algebraMap,
    Algebra.TensorProduct.comm_tmul]

theorem adeleTensorSwap_adeleInclusion (x : Adeles K) :
    adeleTensorSwap K L (AdelicFunctoriality.adeleInclusion (K := K) (L := L) x) =
      x ⊗ₜ[K] (1 : L) := by
  rw [adeleTensorSwap_apply, numberFieldAdeleTensorEquiv_symm_adeleInclusion,
    Algebra.TensorProduct.comm_tmul]

/-- The ring map `placeRingHom K L i : 𝔸_L → K_i ⊗_K L` is `adeleTensorSwap` followed by the
projection `𝔸_K → K_i` on the first factor. -/
theorem placeRingHom_eq_map_adeleTensorSwap (i : Place K) (z : Adeles L) :
    placeRingHom K L i z =
      Algebra.TensorProduct.map (adeleProjection K i) (AlgHom.id K L) (adeleTensorSwap K L z) := by
  change Algebra.TensorProduct.comm K L (placeCompletion K i)
      (Algebra.TensorProduct.lTensor (S := L) L (adeleProjection K i)
        ((numberFieldAdeleTensorEquiv K L).symm z)) = _
  rw [adeleTensorSwap_apply]
  induction (numberFieldAdeleTensorEquiv K L).symm z using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add w w' hw hw' => simp only [map_add, hw, hw']

variable {l : ℕ} (b : Module.Basis (Fin l) K L)

/-- The coordinates in the basis `1 ⊗ b_k` of the image under `adeleTensorSwap` are the
coordinates `adeleBasisEquiv` of the Library. -/
theorem baseChange_repr_adeleTensorSwap (z : Adeles L) (k : Fin l) :
    (b.baseChange (Adeles K)).repr (adeleTensorSwap K L z) k = adeleBasisEquiv K L b z k := by
  obtain ⟨w, rfl⟩ := (numberFieldAdeleTensorEquiv K L).surjective z
  rw [adeleTensorSwap_apply, AlgEquiv.symm_apply_apply]
  change _ = (TensorProduct.equivFinsuppOfBasisLeft b)
    ((numberFieldAdeleTensorEquiv K L).symm (numberFieldAdeleTensorEquiv K L w)) k
  rw [AlgEquiv.symm_apply_apply]
  induction w using TensorProduct.inductionOn with
  | tmul a x =>
    rw [Algebra.TensorProduct.comm_tmul, Module.Basis.baseChange_repr_tmul,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
  | add w w' hw hw' => simp only [map_add, Finsupp.add_apply, hw, hw']

variable (m : ℕ)

/-- The adelic restriction-of-scalars embedding `GL_m(𝔸_L) → GL_{ml}(𝔸_K)` defined by `b`. -/
def adelicRestriction : GL (Fin m) (Adeles L) →* GL (Fin (m * l)) (Adeles K) :=
  (algebraRestrictionEmbedding (b.baseChange (Adeles K)) m).comp
    (Matrix.GeneralLinearGroup.map (adeleTensorSwap K L).toRingHom)

/-- The matrix-level form of `adelicRestriction`. -/
def adelicRestrictionMatrix (X : Matrix (Fin m) (Fin m) (Adeles L)) :
    Matrix (Fin (m * l)) (Fin (m * l)) (Adeles K) :=
  algebraRestrictionMatrixAlgHom (b.baseChange (Adeles K)) m
    (X.map (adeleTensorSwap K L))

theorem adelicRestriction_val (X : GL (Fin m) (Adeles L)) :
    (adelicRestriction K L b m X : Matrix (Fin (m * l)) (Fin (m * l)) (Adeles K)) =
      adelicRestrictionMatrix K L b m X := rfl

/-- The entries of the adelic restriction are coordinates in the basis `b`. -/
theorem adelicRestrictionMatrix_apply (X : Matrix (Fin m) (Fin m) (Adeles L)) (i j : Fin m)
    (k k' : Fin l) :
    adelicRestrictionMatrix K L b m X (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k')) =
      adeleBasisEquiv K L b (X i j * algebraMap L (Adeles L) (b k')) k := by
  rw [adelicRestrictionMatrix, algebraRestrictionMatrixAlgHom_apply,
    Algebra.leftMulMatrix_eq_repr_mul, Module.Basis.baseChange_apply, Matrix.map_apply,
    ← adeleTensorSwap_algebraMap, ← map_mul, baseChange_repr_adeleTensorSwap]

theorem continuous_adelicRestrictionMatrix : Continuous (adelicRestrictionMatrix K L b m) := by
  refine continuous_pi fun p => continuous_pi fun q => ?_
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, k'⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [adelicRestrictionMatrix_apply]
  have hij : Continuous fun a : Matrix (Fin m) (Fin m) (Adeles L) =>
      a i j * algebraMap L (Adeles L) (b k') :=
    (((continuous_apply j).comp (continuous_apply i)) :
      Continuous fun a : Matrix (Fin m) (Fin m) (Adeles L) => a i j).mul continuous_const
  exact (continuous_apply k).comp ((continuous_adeleBasisEquiv K L b).comp hij)

theorem continuous_adelicRestriction : Continuous (adelicRestriction K L b m) := by
  rw [Units.continuous_iff]
  constructor
  · exact (continuous_adelicRestrictionMatrix K L b m).comp Units.continuous_val
  · change Continuous fun X : GL (Fin m) (Adeles L) =>
      ((adelicRestriction K L b m X⁻¹ : GL (Fin (m * l)) (Adeles K)) :
        Matrix (Fin (m * l)) (Fin (m * l)) (Adeles K))
    exact (continuous_adelicRestrictionMatrix K L b m).comp Units.continuous_coe_inv

theorem adelicRestrictionMatrix_injective :
    Function.Injective (adelicRestrictionMatrix K L b m) := by
  intro X Y h
  have h' := algebraRestrictionMatrixAlgHom_injective m (b.baseChange (Adeles K)) h
  ext i j
  exact (adeleTensorSwap K L).injective (congrFun (congrFun h' i) j)

theorem adelicRestriction_injective : Function.Injective (adelicRestriction K L b m) := by
  intro X Y h
  ext : 1
  exact adelicRestrictionMatrix_injective K L b m (congrArg Units.val h)

/-- A chosen index of the basis (the degree `l` is positive since `L` is a field). -/
def basisIndex : Fin l := b.index_nonempty.some

/-- The continuous left inverse of `adelicRestrictionMatrix`: the entry `(i, j)` is recovered
from the column `(j, k₀)` of the block `(i, j)`, for the chosen basis index `k₀`. -/
def adelicRestrictionInverse (Z : Matrix (Fin (m * l)) (Fin (m * l)) (Adeles K)) :
    Matrix (Fin m) (Fin m) (Adeles L) := fun i j =>
  (adeleBasisEquiv K L b).symm
      (fun k => Z (finProdFinEquiv (i, k)) (finProdFinEquiv (j, basisIndex K L b))) *
    algebraMap L (Adeles L) (b (basisIndex K L b))⁻¹

theorem adelicRestrictionInverse_adelicRestrictionMatrix
    (X : Matrix (Fin m) (Fin m) (Adeles L)) :
    adelicRestrictionInverse K L b m (adelicRestrictionMatrix K L b m X) = X := by
  ext i j
  simp only [adelicRestrictionInverse, adelicRestrictionMatrix_apply]
  have h : (adeleBasisEquiv K L b).symm (fun k => adeleBasisEquiv K L b
      (X i j * algebraMap L (Adeles L) (b (basisIndex K L b))) k) =
      X i j * algebraMap L (Adeles L) (b (basisIndex K L b)) :=
    (adeleBasisEquiv K L b).symm_apply_apply _
  rw [h, mul_assoc, ← map_mul, mul_inv_cancel₀ (b.ne_zero _), map_one, mul_one]

theorem continuous_adelicRestrictionInverse :
    Continuous (adelicRestrictionInverse K L b m) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact ((continuous_adeleBasisEquiv_symm K L b).comp (continuous_pi fun k =>
    (continuous_apply _).comp (continuous_apply _))).mul continuous_const

/-- The component at a place `i` of `K` of the adelic restriction is the local restriction
embedding defined by the basis `1 ⊗ b_k` of `K_i ⊗_K L`, applied after `placeRingHom K L i`. -/
theorem map_adeleProjection_adelicRestriction (i : Place K) (X : GL (Fin m) (Adeles L)) :
    Matrix.GeneralLinearGroup.map (adeleProjection K i).toRingHom (adelicRestriction K L b m X) =
      algebraRestrictionEmbedding
        (show Module.Basis (Fin l) (placeCompletion K i) (LocalBaseChangeAlgebra K L i) from
          b.baseChange (placeCompletion K i)) m
        (Matrix.GeneralLinearGroup.map (placeRingHom K L i) X) := by
  have hX : Matrix.GeneralLinearGroup.map (placeRingHom K L i) X =
      Matrix.GeneralLinearGroup.map
        (Algebra.TensorProduct.map (adeleProjection K i) (AlgHom.id K L)).toRingHom
        (Matrix.GeneralLinearGroup.map (adeleTensorSwap K L).toRingHom X) := by
    ext p q
    exact placeRingHom_eq_map_adeleTensorSwap K L i (X p q)
  rw [hX]
  exact (algebraRestrictionEmbedding_baseChange_map b m (adeleProjection K i)
    (Matrix.GeneralLinearGroup.map (adeleTensorSwap K L).toRingHom X)).symm

/-- On rational matrices the adelic restriction is `restrictionEmbedding b m`. -/
theorem adelicRestriction_rational (x : GL (Fin m) L) :
    adelicRestriction K L b m (AdelicGL.rational L m x) =
      AdelicGL.rational K (m * l) (restrictionEmbedding b m x) := by
  ext : 1
  change algebraRestrictionMatrixAlgHom (b.baseChange (Adeles K)) m
      ((x.val.map (algebraMap L (Adeles L))).map (adeleTensorSwap K L)) =
    (algebraRestrictionMatrixAlgHom b m x.val).map (algebraMap K (Adeles K))
  rw [← algebraRestrictionMatrixAlgHom_baseChange_includeRight]
  congr 1
  ext p q
  simp only [Matrix.map_apply, adeleTensorSwap_algebraMap,
    Algebra.TensorProduct.includeRight_apply]

/-- The scalar matrix of an included adele of `K` goes to the scalar matrix of that adele. -/
theorem adelicRestrictionMatrix_scalar (x : Adeles K) :
    adelicRestrictionMatrix K L b m
        (Matrix.scalar (Fin m) (AdelicFunctoriality.adeleInclusion (K := K) (L := L) x)) =
      Matrix.scalar (Fin (m * l)) x := by
  have h : (Matrix.scalar (Fin m) (AdelicFunctoriality.adeleInclusion (K := K) (L := L) x)).map
      (adeleTensorSwap K L) = x • (1 : Matrix (Fin m) (Fin m) (Adeles K ⊗[K] L)) := by
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp [adeleTensorSwap_adeleInclusion, Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply]
    · simp [hpq]
  rw [adelicRestrictionMatrix, h, map_smul, map_one]
  ext p q
  simp [Matrix.scalar_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]

section Centralizer

open Langlands.JacquetLanglands

variable {K L b m}

local notation "ιA" => adelicRestriction K L b m

theorem mem_twistedCentralizer_id_iff {G : Type*} [Group G] (δ x : G) :
    x ∈ twistedCentralizer (MonoidHom.id G) δ ↔ x * δ = δ * x := by
  rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]

/-- A matrix over `𝔸_K` commuting with the rational image of `ι_b(r')`, for `ι_b(r')` regular
semisimple, is in the image of the adelic restriction. -/
theorem exists_adelicRestrictionMatrix_eq_of_commute (r' : GL (Fin m) L)
    (hr : IsRegularSemisimple (restrictionEmbedding b m r'))
    (z : Matrix (Fin (m * l)) (Fin (m * l)) (Adeles K))
    (hz : Commute z (AdelicGL.rational K (m * l) (restrictionEmbedding b m r') :
      Matrix (Fin (m * l)) (Fin (m * l)) (Adeles K))) :
    ∃ W : Matrix (Fin m) (Fin m) (Adeles L), adelicRestrictionMatrix K L b m W = z := by
  obtain ⟨c, hc⟩ := mem_range_of_commute_restriction_baseChange b m
    (r' : Matrix (Fin m) (Fin m) L) hr z hz
  refine ⟨(∑ k : Fin (m * l), c k • ((r' : Matrix (Fin m) (Fin m) L) ^ (k : ℕ)).map
    (Algebra.TensorProduct.includeRight : L →ₐ[K] Adeles K ⊗[K] L)).map
      (adeleTensorSwap K L).symm, ?_⟩
  rw [adelicRestrictionMatrix, hc]
  congr 1
  ext p q
  simp only [Matrix.map_apply, RingEquiv.apply_symm_apply]

theorem adelicRestrictionMatrix_adelicRestrictionInverse_of_commute (r' : GL (Fin m) L)
    (hr : IsRegularSemisimple (restrictionEmbedding b m r'))
    (z : Matrix (Fin (m * l)) (Fin (m * l)) (Adeles K))
    (hz : Commute z (AdelicGL.rational K (m * l) (restrictionEmbedding b m r') :
      Matrix (Fin (m * l)) (Fin (m * l)) (Adeles K))) :
    adelicRestrictionMatrix K L b m (adelicRestrictionInverse K L b m z) = z := by
  obtain ⟨W, rfl⟩ := exists_adelicRestrictionMatrix_eq_of_commute r' hr z hz
  rw [adelicRestrictionInverse_adelicRestrictionMatrix]

theorem adelicRestrictionMatrix_mul (X Y : Matrix (Fin m) (Fin m) (Adeles L)) :
    adelicRestrictionMatrix K L b m (X * Y) =
      adelicRestrictionMatrix K L b m X * adelicRestrictionMatrix K L b m Y := by
  rw [adelicRestrictionMatrix, adelicRestrictionMatrix, adelicRestrictionMatrix, ← map_mul,
    Matrix.map_mul]

theorem adelicRestrictionMatrix_one :
    adelicRestrictionMatrix K L b m 1 = 1 := by
  rw [adelicRestrictionMatrix, Matrix.map_one _ (map_zero _) (map_one _), map_one]

/-- The isomorphism, given by the adelic restriction, of the centralizer of a rational `r'` in
`GL_m(𝔸_L)` with the centralizer of `ι_b(r')` in `GL_{ml}(𝔸_K)`, when `ι_b(r')` is regular
semisimple. -/
def adelicRestrictionCentralizerEquiv (r' : GL (Fin m) L)
    (hr : IsRegularSemisimple (restrictionEmbedding b m r')) :
    twistedCentralizer (MonoidHom.id (GL (Fin m) (Adeles L))) (AdelicGL.rational L m r') ≃ₜ*
      twistedCentralizer (MonoidHom.id (GL (Fin (m * l)) (Adeles K)))
        (AdelicGL.rational K (m * l) (restrictionEmbedding b m r')) where
  toFun c := ⟨ιA c.val, by
    have hc := (mem_twistedCentralizer_id_iff _ _).mp c.property
    rw [mem_twistedCentralizer_id_iff, ← adelicRestriction_rational, ← map_mul, ← map_mul, hc]⟩
  invFun z :=
    have hz : Commute (z.val : Matrix (Fin (m * l)) (Fin (m * l)) (Adeles K))
        (AdelicGL.rational K (m * l) (restrictionEmbedding b m r')) := by
      exact congrArg Units.val ((mem_twistedCentralizer_id_iff _ _).mp z.property)
    have hz' : Commute ((z.val⁻¹ : GL (Fin (m * l)) (Adeles K)) :
        Matrix (Fin (m * l)) (Fin (m * l)) (Adeles K))
        (AdelicGL.rational K (m * l) (restrictionEmbedding b m r')) := by
      exact congrArg Units.val ((mem_twistedCentralizer_id_iff _ _).mp
        ((twistedCentralizer (MonoidHom.id _) _).inv_mem z.property))
    have hmul : ∀ (u v : GL (Fin (m * l)) (Adeles K)),
        (u : Matrix (Fin (m * l)) (Fin (m * l)) (Adeles K)) * v = 1 →
        Commute (u : Matrix (Fin (m * l)) (Fin (m * l)) (Adeles K))
          (AdelicGL.rational K (m * l) (restrictionEmbedding b m r')) →
        Commute (v : Matrix (Fin (m * l)) (Fin (m * l)) (Adeles K))
          (AdelicGL.rational K (m * l) (restrictionEmbedding b m r')) →
        adelicRestrictionInverse K L b m u * adelicRestrictionInverse K L b m v = 1 := by
      intro u v huv hu hv
      apply adelicRestrictionMatrix_injective K L b m
      rw [adelicRestrictionMatrix_mul,
        adelicRestrictionMatrix_adelicRestrictionInverse_of_commute r' hr _ hu,
        adelicRestrictionMatrix_adelicRestrictionInverse_of_commute r' hr _ hv, huv,
        adelicRestrictionMatrix_one]
    let X : GL (Fin m) (Adeles L) :=
      ⟨adelicRestrictionInverse K L b m z.val,
        adelicRestrictionInverse K L b m (z.val⁻¹ : GL (Fin (m * l)) (Adeles K)),
        hmul _ _ (Units.mul_inv z.val) hz hz',
        hmul _ _ (Units.inv_mul z.val) hz' hz⟩
    have hX : ιA X = z.val := by
      ext : 1
      exact adelicRestrictionMatrix_adelicRestrictionInverse_of_commute r' hr _ hz
    ⟨X, by
      rw [mem_twistedCentralizer_id_iff]
      apply adelicRestriction_injective K L b m
      have h := (mem_twistedCentralizer_id_iff _ _).mp z.property
      rw [map_mul, map_mul, hX, adelicRestriction_rational, h]⟩
  left_inv c := by
    apply Subtype.ext
    ext : 1
    exact adelicRestrictionInverse_adelicRestrictionMatrix K L b m c.val.val
  right_inv z := by
    apply Subtype.ext
    ext : 1
    have hz : Commute (z.val : Matrix (Fin (m * l)) (Fin (m * l)) (Adeles K))
        (AdelicGL.rational K (m * l) (restrictionEmbedding b m r')) := by
      exact congrArg Units.val ((mem_twistedCentralizer_id_iff _ _).mp z.property)
    exact adelicRestrictionMatrix_adelicRestrictionInverse_of_commute r' hr _ hz
  map_mul' c d := by
    apply Subtype.ext
    exact map_mul ιA c.val d.val
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_adelicRestriction K L b m).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    rw [Units.continuous_iff]
    constructor
    · exact (continuous_adelicRestrictionInverse K L b m).comp
        (Units.continuous_val.comp continuous_subtype_val)
    · exact (continuous_adelicRestrictionInverse K L b m).comp
        (Units.continuous_coe_inv.comp continuous_subtype_val)

@[simp] theorem adelicRestrictionCentralizerEquiv_apply (r' : GL (Fin m) L)
    (hr : IsRegularSemisimple (restrictionEmbedding b m r'))
    (c : twistedCentralizer (MonoidHom.id (GL (Fin m) (Adeles L))) (AdelicGL.rational L m r')) :
    (adelicRestrictionCentralizerEquiv r' hr c : GL (Fin (m * l)) (Adeles K)) = ιA c := rfl

end Centralizer

end Langlands.TraceFormula
