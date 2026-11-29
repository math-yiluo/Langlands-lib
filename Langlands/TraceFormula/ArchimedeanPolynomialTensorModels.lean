import Langlands.Global.AdelicGLIwasawa
import Langlands.Global.AdelicGLSiegelShape
import Langlands.Global.ArchimedeanComplexification
import Langlands.Group.ClosedOrbit
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Finite-dimensional polynomial tests at the archimedean places -/

noncomputable section

open scoped Classical Matrix.Norms.Operator

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.TraceFormula.ArchimedeanUnitary

open Langlands.Global Langlands.Global.PrimitiveAdelicHeight
open Langlands.Group.ClosedOrbit (kroneckerPower kroneckerPower_one kroneckerPower_mul
  conjTranspose_kroneckerPower)
open Matrix

universe uF

variable (F : Type uF) [Field F] [NumberField F] (n : ℕ)

local notation "G" => InfiniteAdelicGL F n
local notation "K" => standardInfiniteCompact F n
local notation "I" => ArchimedeanComplexIndex F n

/-- Indices of the standard matrix representation and its conjugate. -/
abbrev PolynomialTensorIndex := I ⊕ I

/-- The coordinate words of a polynomial tensor power. -/
abbrev PolynomialTensorWord (d : ℕ) := Fin d → PolynomialTensorIndex F n

local notation "J" => PolynomialTensorIndex F n
local notation:max "W" d:arg => PolynomialTensorWord F n d

private def standardMatrix : G →* Matrix I I ℂ :=
  (Units.coeHom (Matrix I I ℂ)).comp (infiniteAdelicComplexGL F n).toMonoidHom

private theorem continuous_standardMatrix : Continuous (standardMatrix F n) :=
  Units.continuous_val.comp (infiniteAdelicComplexGL F n).continuous

private def doubledMatrix : G →* Matrix J J ℂ where
  toFun g := fromBlocks (standardMatrix F n g) 0 0 ((starRingEnd ℂ).mapMatrix (standardMatrix F n g))
  map_one' := by simp [fromBlocks_one]
  map_mul' g h := by simp [fromBlocks_multiply]

private theorem continuous_doubledMatrix : Continuous (doubledMatrix F n) := by
  apply continuous_matrix
  intro i j
  have h := continuous_standardMatrix F n
  cases i <;> cases j
  · exact h.matrix_elem _ _
  · exact continuous_const
  · exact continuous_const
  · exact continuous_star.comp (h.matrix_elem _ _)

/-- Conjugate transpose on the group, transported through the mixed matrix chart. -/
def archimedeanAdjoint (g : G) : G :=
  (archimedeanGLCoordinates F n).symm (star (archimedeanGLCoordinates F n g))

private theorem standardMatrix_archimedeanAdjoint (g : G) :
    standardMatrix F n (archimedeanAdjoint F n g) = (standardMatrix F n g)ᴴ := by
  change archimedeanComplexification F n (archimedeanGLCoordinates F n (archimedeanAdjoint F n g)).val =
    (archimedeanComplexification F n (archimedeanGLCoordinates F n g).val)ᴴ
  rw [archimedeanAdjoint, ContinuousMulEquiv.apply_symm_apply]
  ext ⟨i, v⟩ ⟨j, w⟩
  by_cases h : v = w
  · subst w
    cases v with
    | inl v =>
      simp [Matrix.star_eq_conjTranspose, archimedeanPlaceEmbedding]
      rw [← NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply v.property]
      exact (Complex.conj_ofReal _).symm
    | inr v =>
      simp [Matrix.star_eq_conjTranspose, archimedeanPlaceEmbedding]
  · simp [h, Ne.symm h]

private theorem doubledMatrix_archimedeanAdjoint (g : G) :
    doubledMatrix F n (archimedeanAdjoint F n g) = (doubledMatrix F n g)ᴴ := by
  change fromBlocks _ _ _ _ = (fromBlocks _ _ _ _)ᴴ
  simp only [fromBlocks_conjTranspose, conjTranspose_zero, standardMatrix_archimedeanAdjoint]
  congr 1

/-- A tensor power of the direct sum of the standard matrix action and its conjugate. -/
def polynomialTensorMatrix (d : ℕ) : G →* Matrix (W d) (W d) ℂ where
  toFun g := kroneckerPower d (doubledMatrix F n g)
  map_one' := by
    rw [map_one, kroneckerPower_one]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  map_mul' g h := by rw [map_mul, kroneckerPower_mul]

private theorem continuous_polynomialTensorMatrix (d : ℕ) : Continuous (polynomialTensorMatrix F n d) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun g : G => ∏ k : Fin d, doubledMatrix F n g (i k) (j k))
  exact continuous_finsetProd _ fun k _ => (continuous_doubledMatrix F n).matrix_elem _ _

/-- The tensor matrix action on Euclidean space in its coordinate basis. -/
def polynomialTensorRepresentation (d : ℕ) : G →* (EuclideanSpace ℂ (W d) →L[ℂ] EuclideanSpace ℂ (W d)) :=
  Matrix.toEuclideanCLM.toMonoidHom.comp (polynomialTensorMatrix F n d)

@[simp]
theorem polynomialTensorRepresentation_apply_coord (d : ℕ)
    (g : G) (v : EuclideanSpace ℂ (W d)) (i : W d) :
    polynomialTensorRepresentation F n d g v i =
      ∑ j, polynomialTensorMatrix F n d g i j * v j := rfl

theorem continuous_polynomialTensorRepresentation (d : ℕ) :
    Continuous fun z : G × EuclideanSpace ℂ (W d) => polynomialTensorRepresentation F n d z.1 z.2 := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  change Continuous (fun z : G × EuclideanSpace ℂ (W d) =>
    ∑ j, polynomialTensorMatrix F n d z.1 i j * z.2 j)
  exact continuous_finsetSum _ fun j _ =>
    (((continuous_polynomialTensorMatrix F n d).matrix_elem i j).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : W d => ℂ) j).comp continuous_snd)

private theorem polynomialTensorMatrix_adjoint (d : ℕ) (g : G) :
    polynomialTensorMatrix F n d (archimedeanAdjoint F n g) = star (polynomialTensorMatrix F n d g) := by
  change kroneckerPower d (doubledMatrix F n (archimedeanAdjoint F n g)) =
    (kroneckerPower d (doubledMatrix F n g))ᴴ
  rw [doubledMatrix_archimedeanAdjoint, conjTranspose_kroneckerPower]

theorem polynomialTensorRepresentation_adjoint (d : ℕ) (g : G) :
    polynomialTensorRepresentation F n d (archimedeanAdjoint F n g) =
      (polynomialTensorRepresentation F n d g).adjoint := by
  let e := Matrix.toEuclideanCLM (n := W d) (𝕜 := ℂ)
  change e (polynomialTensorMatrix F n d (archimedeanAdjoint F n g)) =
    star (e (polynomialTensorMatrix F n d g))
  rw [polynomialTensorMatrix_adjoint, map_star]

private def rowIndex : J → ℕ := Sum.elim (fun i => i.1.val) (fun i => i.1.val)

private theorem rowIndex_le_of_doubledMatrix_ne_zero (b : G) (hb : b.val.IsUpperTriangular)
    {i j : J} (hne : doubledMatrix F n b i j ≠ 0) : rowIndex F n i ≤ rowIndex F n j := by
  have h (i j : I) (hij : j.1 < i.1) : standardMatrix F n b i j = 0 := by
    rcases i with ⟨i, v⟩
    rcases j with ⟨j, w⟩
    change archimedeanComplexification F n (archimedeanGLCoordinates F n b).val (i, v) (j, w) = 0
    rw [archimedeanComplexification_apply, archimedeanGLCoordinates_apply, hb hij, map_zero]
    simp
  cases i with
  | inl i =>
    cases j with
    | inl j => exact le_of_not_gt (fun hij => hne (h i j hij))
    | inr _ => exact (hne rfl).elim
  | inr i =>
    cases j with
    | inl _ => exact (hne rfl).elim
    | inr j =>
      refine le_of_not_gt (fun hij => hne ?_)
      change (starRingEnd ℂ) (standardMatrix F n b i j) = 0
      rw [h i j hij, map_zero]

private theorem eq_of_rowIndex_eq_of_doubledMatrix_ne_zero (g : G) {i j : J}
    (hrow : rowIndex F n i = rowIndex F n j) (hne : doubledMatrix F n g i j ≠ 0) : i = j := by
  have h (i j : I) (hij : i.1.val = j.1.val) (hn : standardMatrix F n g i j ≠ 0) : i = j := by
    rcases i with ⟨i, v⟩
    rcases j with ⟨j, w⟩
    have hvw : v = w := by
      by_contra h
      apply hn
      exact ite_eq_right h
    exact Prod.ext (Fin.ext hij) hvw
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (h i j hrow hne)
    | inr _ => exact (hne rfl).elim
  | inr i =>
    cases j with
    | inl _ => exact (hne rfl).elim
    | inr j =>
      apply congrArg Sum.inr (h i j hrow ?_)
      intro hzero
      apply hne
      change (starRingEnd ℂ) (standardMatrix F n g i j) = 0
      rw [hzero, map_zero]

/-- Sum of the row indices of the letters of a tensor coordinate. -/
def tensorRowSum {d : ℕ} (i : W d) : ℕ := ∑ k, rowIndex F n (i k)

/-- A nonzero off-diagonal entry of the triangular factor strictly decreases the row sum. -/
theorem polynomialTensorMatrix_rowSum_lt {d : ℕ} (b : G) (hb : b.val.IsUpperTriangular)
    {i j : W d} (hij : i ≠ j) (hne : polynomialTensorMatrix F n d b i j ≠ 0) :
    tensorRowSum F n i < tensorRowSum F n j := by
  have hn (k : Fin d) : doubledMatrix F n b (i k) (j k) ≠ 0 :=
    fun h => hne (Finset.prod_eq_zero (Finset.mem_univ k) h)
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hij
  have hle (l : Fin d) := rowIndex_le_of_doubledMatrix_ne_zero F n b hb (hn l)
  have hlt : rowIndex F n (i k) < rowIndex F n (j k) :=
    lt_of_le_of_ne (hle k) (fun h => hk (eq_of_rowIndex_eq_of_doubledMatrix_ne_zero F n b h (hn k)))
  exact Finset.sum_lt_sum (fun l _ => hle l) ⟨k, Finset.mem_univ k, hlt⟩

omit [NumberField F] in
/-- Factor an archimedean matrix as compact times upper triangular. -/
theorem exists_compact_mul_upperTriangular (g : G) :
    ∃ (k : K) (b : G), b.val.IsUpperTriangular ∧ g = k.val * b := by
  obtain ⟨b, k, h, hb, hk⟩ := exists_infinite_iwasawa F n g⁻¹
  refine ⟨⟨k⁻¹, inv_mem hk⟩, b⁻¹, isUpperTriangular_inv hb, ?_⟩
  rw [← inv_inv g, h, _root_.mul_inv_rev]

section Coefficients

variable (S : Set (InfiniteAdelicGL F n))

/-- A matrix entry of a polynomial tensor action, restricted to a set. -/
def polynomialTensorCoefficient (d : ℕ) (i j : W d) : ContinuousMap (↥S) ℂ where
  toFun (g : S) := polynomialTensorMatrix F n d g.val i j
  continuous_toFun := by
    have h : Continuous fun g : G => polynomialTensorMatrix F n d g i j :=
      (continuous_polynomialTensorMatrix F n d).matrix_elem i j
    exact h.comp continuous_subtype_val

private def coefficientSet : Set C(S, ℂ) :=
  Set.range fun z : Σ d : ℕ, W d × W d => polynomialTensorCoefficient F n S z.1 z.2.1 z.2.2

private theorem coefficient_mul (d e : ℕ) (i j : W d) (k l : W e) :
    polynomialTensorCoefficient F n S d i j * polynomialTensorCoefficient F n S e k l =
      polynomialTensorCoefficient F n S (d + e) (Fin.append i k) (Fin.append j l) := by
  ext x
  change (∏ a : Fin d, doubledMatrix F n x.val (i a) (j a)) *
    (∏ a : Fin e, doubledMatrix F n x.val (k a) (l a)) =
    ∏ a : Fin (d + e), doubledMatrix F n x.val (Fin.append i k a) (Fin.append j l a)
  rw [Fin.prod_univ_add]
  simp

private def swapSummands : J → J := Sum.elim Sum.inr Sum.inl

private theorem doubledMatrix_swapSummands (g : G) (i j : J) :
    doubledMatrix F n g (swapSummands F n i) (swapSummands F n j) = star (doubledMatrix F n g i j) := by
  cases i <;> cases j
  · rfl
  · exact (star_zero ℂ).symm
  · exact (star_zero ℂ).symm
  · exact (star_star _).symm

private theorem coefficient_star (d : ℕ) (i j : W d) :
    star (polynomialTensorCoefficient F n S d i j) =
      polynomialTensorCoefficient F n S d (swapSummands F n ∘ i) (swapSummands F n ∘ j) := by
  ext x
  change star (∏ a : Fin d, doubledMatrix F n x.val (i a) (j a)) =
    ∏ a : Fin d, doubledMatrix F n x.val (swapSummands F n (i a)) (swapSummands F n (j a))
  rw [star_prod]
  simp only [doubledMatrix_swapSummands]

private theorem one_mem_coefficients : (1 : C(S, ℂ)) ∈ coefficientSet F n S := by
  let e : W 0 := Fin.elim0
  refine ⟨⟨0, e, e⟩, ?_⟩
  ext x
  change (∏ a : Fin 0, doubledMatrix F n x.val (e a) (e a)) = 1
  simp

/-- The span of tensor matrix entries is a unital star algebra. -/
def polynomialTensorCoefficientAlgebra : StarSubalgebra ℂ C(S, ℂ) where
  carrier := Submodule.span ℂ (coefficientSet F n S)
  add_mem' := (Submodule.span ℂ (coefficientSet F n S)).add_mem
  zero_mem' := (Submodule.span ℂ (coefficientSet F n S)).zero_mem
  one_mem' := Submodule.subset_span (one_mem_coefficients F n S)
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Submodule.span ℂ (coefficientSet F n S)).smul_mem c
      (Submodule.subset_span (one_mem_coefficients F n S))
  mul_mem' := by
    intro f h hf hh
    let M := Submodule.span ℂ (coefficientSet F n S)
    apply Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ M) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hh
    · rintro _ _ ⟨⟨d, i, j⟩, rfl⟩ ⟨⟨e, k, l⟩, rfl⟩
      rw [coefficient_mul]
      exact Submodule.subset_span ⟨⟨d + e, Fin.append i k, Fin.append j l⟩, rfl⟩
    · intro y _
      rw [zero_mul]
      exact M.zero_mem
    · intro x _
      rw [mul_zero]
      exact M.zero_mem
    · intro x y z _ _ _ hx hy
      rw [add_mul]
      exact M.add_mem hx hy
    · intro x y z _ _ _ hy hz
      rw [mul_add]
      exact M.add_mem hy hz
    · intro c x y _ _ h
      rw [smul_mul_assoc]
      exact M.smul_mem c h
    · intro c x y _ _ h
      rw [mul_smul_comm]
      exact M.smul_mem c h
  star_mem' := by
    intro f hf
    let M := Submodule.span ℂ (coefficientSet F n S)
    apply Submodule.span_induction (p := fun h _ => star h ∈ M) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨⟨d, i, j⟩, rfl⟩
      rw [coefficient_star]
      exact Submodule.subset_span ⟨⟨d, swapSummands F n ∘ i, swapSummands F n ∘ j⟩, rfl⟩
    · rw [star_zero]
      exact M.zero_mem
    · intro x y _ _ hx hy
      rw [star_add]
      exact M.add_mem hx hy
    · intro c x _ hx
      rw [star_smul]
      exact M.smul_mem (star c) hx

theorem polynomialTensorCoefficientAlgebra_separatesPoints :
    (polynomialTensorCoefficientAlgebra F n S).SeparatesPoints := by
  intro x y hxy
  have hinj : Function.Injective (standardMatrix F n) := fun a b h =>
    (isClosedEmbedding_infiniteAdelicComplexGL F n).injective (Units.ext h)
  have hne : standardMatrix F n x.val ≠ standardMatrix F n y.val :=
    fun h => hxy (Subtype.ext (hinj h))
  obtain ⟨i, j, hij⟩ : ∃ i j, standardMatrix F n x.val i j ≠ standardMatrix F n y.val i j := by
    by_contra! h
    exact hne (Matrix.ext h)
  let a : W 1 := fun _ => Sum.inl i
  let b : W 1 := fun _ => Sum.inl j
  refine ⟨polynomialTensorCoefficient F n S 1 a b,
    ⟨_, Submodule.subset_span (s := coefficientSet F n S) ⟨⟨1, a, b⟩, rfl⟩, rfl⟩, ?_⟩
  change (∏ k : Fin 1, doubledMatrix F n x.val (a k) (b k)) ≠
    (∏ k : Fin 1, doubledMatrix F n y.val (a k) (b k))
  rw [Fin.prod_univ_one, Fin.prod_univ_one]
  exact hij

/-- A continuous linear functional on a compact set vanishes if it kills every tensor entry. -/
theorem polynomialTensorCoefficient_detects_zero (hS : IsCompact S)
    (L : C(S, ℂ) →ₗ[ℂ] ℂ) (hL : Continuous L)
    (h : ∀ (d : ℕ) (i j : W d), L (polynomialTensorCoefficient F n S d i j) = 0) :
    L = 0 := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let A := polynomialTensorCoefficientAlgebra F n S
  have hspan : Submodule.span ℂ (coefficientSet F n S) ≤ L.ker :=
    Submodule.span_le.mpr (by rintro _ ⟨⟨d, i, j⟩, rfl⟩; exact LinearMap.mem_ker.mpr (h d i j))
  have hclosed : IsClosed {x | L x = 0} := isClosed_eq hL continuous_const
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A
    (polynomialTensorCoefficientAlgebra_separatesPoints F n S)
  have hmem : closure (A : Set C(S, ℂ)) ⊆ {x | L x = 0} :=
    closure_minimal (fun _ hx => hspan hx) hclosed
  ext x
  apply hmem
  change x ∈ A.topologicalClosure
  rw [htop]
  trivial

end Coefficients

end Langlands.TraceFormula.ArchimedeanUnitary
