import Langlands.Stabilization.StandardModel.TorusRange
import Langlands.Stabilization.StandardModel.MatrixTorusScheme
import Mathlib.LinearAlgebra.Matrix.Basis

/-! Charted matrix tori and monomial images in a suitable basis. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Coefficient WeylCoordinates LaurentImage TorusLattice

variable {n d : ℕ} {T G : Subgroup (ComplexGL n)}

namespace MatrixTorusChart

/-- The given parametrization, conjugated back to the original matrix coordinates. -/
def param (p : ComplexGL n) (a : Fin n → Lattice d) : Points d →* ComplexGL n where
  toFun z := p⁻¹ * MatrixClosure.diagUnit (fun i => (evaluate z (a i)).toMul) * p
  map_one' := by
    have h : MatrixClosure.diagUnit (fun i => (evaluate (1 : Points d) (a i)).toMul) = 1 := by
      apply Units.ext
      simp [MatrixClosure.diagUnit_val,evaluate]
    rw [h,mul_one,inv_mul_cancel]
  map_mul' z y := by
    have h : MatrixClosure.diagUnit (fun i => (evaluate (z*y) (a i)).toMul) =
        MatrixClosure.diagUnit (fun i => (evaluate z (a i)).toMul) *
        MatrixClosure.diagUnit (fun i => (evaluate y (a i)).toMul) := by
      apply Units.ext
      simp only [Units.val_mul, MatrixClosure.diagUnit_val, Matrix.diagonal_mul_diagonal,
        evaluate_mul]
      rfl
    rw [h]
    group

theorem entries (p : ComplexGL n) (a : Fin n → Lattice d) : Laurent (param p a) := by
  intro i j
  have he : (fun z => (param p a z).val i j) =
      ∑ k, ((p⁻¹).val i k * p.val k j) • torusCharacter (a k) := by
    funext z
    change ((p⁻¹ * MatrixClosure.diagUnit (fun k => (evaluate z (a k)).toMul) * p).val i j) = _
    simp only [Units.val_mul, MatrixClosure.diagUnit_val, Matrix.mul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp [Matrix.diagonal_apply,evaluate_val,mul_right_comm]
  rw [he]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self (a k)))

theorem mem (p : ComplexGL n) (a : Fin n → Lattice d) (x : ComplexGL n) :
    x ∈ (param p a).range ↔ ∃ z : Points d,
      (p*x*p⁻¹).val = Matrix.diagonal (fun i => ((∏ k, z k ^ a i k : ℂˣ) : ℂ)) := by
  apply exists_congr
  intro z
  let b := MatrixClosure.diagUnit (fun i => (evaluate z (a i)).toMul)
  change p⁻¹*b*p = x ↔ (p*x*p⁻¹).val = b.val
  constructor
  · rintro rfl
    congr 1
    group
  · intro h
    rw [← (Units.ext h : p*x*p⁻¹ = b)]
    group

private theorem orbit (c : TorusChart T) (v : Fin n → ℂ) :
    ∃ S : Finset (Lattice c.rank), ∃ b : S → Fin n → ℂ,
      ∀ z, (c.coord z).val.val.mulVec v = ∑ a : S, torusCharacter a.val z • b a := by
  have h (i : Fin n) : (fun z => (c.coord z).val.val.mulVec v i) ∈ functions c.rank := by
    have e : (fun z => (c.coord z).val.val.mulVec v i) =
        ∑ j, v j • (fun z => (c.coord z).val.val i j) := by
      funext z
      simp [Matrix.mulVec_apply_eq_sum, Finset.sum_apply, mul_comm]
    rw [e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (WeylCoordinates.entries c (true,i,j))
  choose p hp using fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp (h i)
  let S := Finset.univ.biUnion fun i => (p i).support
  refine ⟨S,fun a i => p i a.val,?_⟩
  intro z
  funext i
  have he := congrFun (hp i) z
  simp only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [← he,Finset.sum_coe_sort S (fun a => torusCharacter a z * p i a)]
  simp_rw [mul_comm (torusCharacter _ z)]
  apply Finset.sum_subset
  · exact fun a ha => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩
  · intro a _ ha
    rw [Finsupp.notMem_support_iff.mp ha,zero_mul]

private theorem coefficient {S : Finset (Lattice d)} (D : S → Fin n → ℂ)
    (hd : ∀ z, ∑ i : S, torusCharacter i.val z • D i = 0) (a : S) : D a = 0 := by
  let f (i : S) : Points d →* ℂ :=
    { toFun := torusCharacter i.val
      map_one' := by simp [torusCharacter]
      map_mul' z y := by simp [torusCharacter,mul_zpow,Finset.prod_mul_distrib] }
  have hf : Function.Injective f := fun i j he =>
    Subtype.ext (character_inj fun z => DFunLike.congr_fun he z)
  have li := (linearIndependent_monoidHom _ ℂ).comp f hf
  funext j
  refine Fintype.linearIndependent_iff.mp li (fun i => D i j) ?_ a
  funext z
  have hz := congrFun (hd z) j
  simp only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hz ⊢
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hz
  exact mul_comm _ _

private theorem eigen (c : TorusChart T) :
    Submodule.span ℂ {v : Fin n → ℂ | ∃ a : Lattice c.rank, ∀ z,
      (c.coord z).val.val.mulVec v = torusCharacter a z • v} = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨S,b,hb⟩ := orbit c v
  have ev (a : S) (t : Points c.rank) :
      (c.coord t).val.val.mulVec (b a) = torusCharacter a.val t • b a := by
    let D (i : S) := (c.coord t).val.val.mulVec (b i) - torusCharacter i.val t • b i
    have hd (z : Points c.rank) : ∑ i : S, torusCharacter i.val z • D i = 0 := by
      simp only [D,smul_sub,Finset.sum_sub_distrib]
      apply sub_eq_zero.mpr
      simp_rw [← Matrix.mulVec_smul]
      rw [← Matrix.mulVec_sum,← hb,Matrix.mulVec_mulVec,← Units.val_mul,
        ← Subgroup.coe_mul,← map_mul,hb]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul,mul_comm (torusCharacter _ z)]
      simp only [torusCharacter,Pi.mul_apply,mul_zpow,Units.val_mul,Finset.prod_mul_distrib]
    exact sub_eq_zero.mp (coefficient D hd a)
  have h := hb 1
  simp [torusCharacter] at h
  rw [h]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i.val,ev i⟩

theorem diagonal (c : TorusChart T) :
    ∃ (p : ComplexGL n) (a : Fin n → Lattice c.rank), ∀ z,
      p * (c.coord z).val * p⁻¹ = MatrixClosure.diagUnit (fun i => (evaluate z (a i)).toMul) := by
  let W := {v : Fin n → ℂ | ∃ a : Lattice c.rank, ∀ z,
      (c.coord z).val.val.mulVec v = torusCharacter a z • v}
  obtain ⟨s,hs,hspan,hi⟩ := exists_linearIndependent ℂ W
  let b : Module.Basis s ℂ (Fin n → ℂ) := Module.Basis.mk hi (by
    rw [Subtype.range_coe,hspan]; exact (eigen c).ge)
  let e := Pi.basisFun ℂ (Fin n)
  let B := b.reindex (b.indexEquiv e)
  have hB (i : Fin n) : B i ∈ W := by
    simp only [B,Module.Basis.reindex_apply,b,Module.Basis.mk_apply]
    exact hs (Subtype.property _)
  choose a ha using (show ∀ i, ∃ a : Lattice c.rank, ∀ z,
    (c.coord z).val.val.mulVec (B i) = torusCharacter a z • B i from hB)
  let u : ComplexGL n := ⟨e.toMatrix B,B.toMatrix e,
    e.toMatrix_mul_toMatrix_flip B,B.toMatrix_mul_toMatrix_flip e⟩
  refine ⟨u⁻¹,a,?_⟩
  intro z
  let y := MatrixClosure.diagUnit (fun i => (evaluate z (a i)).toMul)
  have hy : (c.coord z).val * u = u * y := by
    apply Units.ext
    change (c.coord z).val.val * e.toMatrix B = e.toMatrix B * y.val
    ext i j
    have h := congrFun (ha j z) i
    simp only [Matrix.mulVec_apply_eq_sum,Pi.smul_apply,smul_eq_mul] at h
    rw [show y.val = Matrix.diagonal (fun k => torusCharacter (a k) z) by
      simp only [y,MatrixClosure.diagUnit_val,evaluate_val],Matrix.mul_diagonal,Matrix.mul_apply]
    simpa only [e,Module.Basis.toMatrix_apply,Pi.basisFun_repr,mul_comm] using h
  rw [inv_inv,mul_assoc,hy,inv_mul_cancel_left]

end MatrixTorusChart

/-- A monomial image admits a chart, even when the original parametrization is not injective. -/
theorem IsMatrixTorus.chart (hT : IsMatrixTorus T) : Nonempty (TorusChart T) := by
  obtain ⟨d,p,a,h⟩ := hT
  have he : T = (MatrixTorusChart.param p a).range := by
    ext x
    exact (h x).trans (MatrixTorusChart.mem p a x).symm
  rw [he]
  exact torus_range (MatrixTorusChart.entries p a)

/-- A torus maximal among charted subgroups contains every larger monomial torus in the group. -/
theorem IsMatrixTorus.eq_of_chart_maximal {U : Subgroup (ComplexGL n)} (hU : IsMatrixTorus U)
    (hm : ∀ V, T ≤ V → V ≤ G → Nonempty (TorusChart V) → V = T)
    (hle : T ≤ U) (hUG : U ≤ G) : U = T := hm _ hle hUG hU.chart

/-- The original coordinates of a chart are monomial in a common eigenbasis. -/
theorem TorusChart.isMatrixTorus (c : TorusChart T) : IsMatrixTorus T := by
  obtain ⟨p,a,h⟩ := MatrixTorusChart.diagonal c
  refine ⟨c.rank,p,a,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨z,hz⟩ := c.coord.surjective ⟨x,hx⟩
    refine ⟨z,?_⟩
    have e := h z
    rw [hz] at e
    exact congrArg Units.val e
  · rintro ⟨z,hz⟩
    have e : p*x*p⁻¹ = p*(c.coord z).val*p⁻¹ := by
      rw [h]
      exact Units.ext hz
    rw [mul_left_inj,mul_right_inj] at e
    exact e.symm ▸ (c.coord z).property

theorem isMatrixTorus_iff_chart : IsMatrixTorus T ↔ Nonempty (TorusChart T) :=
  ⟨IsMatrixTorus.chart,fun ⟨c⟩ => c.isMatrixTorus⟩

theorem isMaximalMatrixTorus_iff_chart :
    IsMaximalMatrixTorus G T ↔ Nonempty (TorusChart T) ∧ T ≤ G ∧
      ∀ U, T ≤ U → U ≤ G → Nonempty (TorusChart U) → U = T := by
  constructor
  · rintro ⟨hT,hg,hm⟩
    exact ⟨hT.chart,hg,fun U h h' ⟨c⟩ => hm U c.isMatrixTorus h h'⟩
  · rintro ⟨⟨c⟩,hg,hm⟩
    exact ⟨c.isMatrixTorus,hg,fun _ hU => hU.eq_of_chart_maximal hm⟩

/-- A based torus gives a maximal matrix torus in the identity component. -/
theorem BasedTorus.isMaximalMatrixTorus (Q : BasedTorus G) :
    IsMaximalMatrixTorus (neutral G) Q.T :=
  isMaximalMatrixTorus_iff_chart.mpr ⟨⟨Q.chart⟩,Q.le,Q.maximal⟩

end Langlands.Stabilization.StandardModel
