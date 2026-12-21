import Langlands.Representation.RealReductive.Instances.GeneralLinear
import Langlands.Group.AlgebraicMatrixPowers

/-! # Polynomial self-adjoint matrix groups as real reductive groups -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Topology Langlands.RealReductive Langlands.Shimura
open Langlands.GroupScheme.GeneralLinear Langlands.Group.AlgebraicMatrixPowers

namespace Langlands.TraceFormula.TwistedDiscrete.MatrixRealization

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "Pair" => (Mat × Mat)

private theorem positive (n : ℕ) :
    (AlgebraInvolution.ofStar : AlgebraInvolution ℝ
      (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ)).IsPositive := by
  rintro ⟨a,b⟩ h
  change 0 < LinearMap.trace ℝ _
    ((LinearMap.mulLeft ℝ (star a * a)).prodMap (LinearMap.mulLeft ℝ (star b * b)))
  rw [LinearMap.trace_prodMap']
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => h (Prod.ext ha hb)
    rw [ha, mul_zero, LinearMap.mulLeft_zero_eq_zero, map_zero, zero_add]
    exact isPositive_ofStar_realMatrix n b hb
  by_cases hb : b = 0
  · rw [hb, mul_zero, LinearMap.mulLeft_zero_eq_zero, map_zero, add_zero]
    exact isPositive_ofStar_realMatrix n a ha
  exact add_pos (isPositive_ofStar_realMatrix n a ha) (isPositive_ofStar_realMatrix n b hb)

/-- The matrix and its contragredient. -/
private def doubleMatrix : GL (Fin n) ℝ →* Pairˣ where
  toFun g :=
    { val := (g.val, star g.inv)
      inv := (g.inv, star g.val)
      val_inv := Prod.ext g.val_inv (by change star g.inv * star g.val = 1; rw [← star_mul, g.val_inv, star_one])
      inv_val := Prod.ext g.inv_val (by change star g.val * star g.inv = 1; rw [← star_mul, g.inv_val, star_one]) }
  map_one' := Units.ext (Prod.ext rfl (star_one _))
  map_mul' g h := Units.ext (Prod.ext rfl (star_mul _ _))

private theorem doubleMatrix_embedding : IsEmbedding (doubleMatrix (n := n)) := by
  let p := Units.map (MonoidHom.fst Mat Mat)
  have hp : Continuous p := Units.continuous_iff.mpr
    ⟨continuous_fst.comp Units.continuous_val, continuous_fst.comp Units.continuous_coe_inv⟩
  refine IsEmbedding.of_comp ?_ hp (show IsEmbedding (p ∘ doubleMatrix) from IsEmbedding.id)
  exact Units.continuous_iff.mpr
    ⟨Units.continuous_val.prodMk Units.continuous_coe_inv.star,
      Units.continuous_coe_inv.prodMk Units.continuous_val.star⟩

private def coordinate : Coordinate (Fin n) → Module.Dual ℝ Pair
  | .entry i j => ⟨⟨fun a => a.1 i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  | .inverseEntry i j => ⟨⟨fun a => a.2 j i, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private theorem coordinate_doubleMatrix (g : GL (Fin n) ℝ) :
    (fun i => coordinate i (doubleMatrix g).val) = values g := by
  funext i
  cases i with
  | entry i j => rfl
  | inverseEntry i j =>
    change star (g.inv i j) = g.inv i j
    simp

private theorem polynomial_eval (p : MvPolynomial (Coordinate (Fin n)) ℝ) :
    (fun x : Pair => MvPolynomial.eval (fun i => coordinate i x) p) ∈ polynomialFunctions Pair := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact const_mem_polynomialFunctions a
  | add p q hp hq => simp only [map_add]; exact (polynomialFunctions Pair).add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact (polynomialFunctions Pair).mul_mem hp (dual_mem_polynomialFunctions (coordinate i))

private theorem polynomial_inverse (i j : Fin n) :
    (fun x : Pair => (x.1 * star x.2) i j - (1 : Mat) i j) ∈ polynomialFunctions Pair := by
  apply (polynomialFunctions Pair).sub_mem _ (const_mem_polynomialFunctions _)
  have h : (fun x : Pair => (x.1 * star x.2) i j) =
      ∑ k : Fin n, fun x : Pair => coordinate (.entry i k) x * coordinate (.inverseEntry k j) x := by
    funext x
    simp [Matrix.mul_apply, Finset.sum_apply, coordinate]
  rw [h]
  exact (polynomialFunctions Pair).sum_mem fun k _ => (polynomialFunctions Pair).mul_mem
    (dual_mem_polynomialFunctions (coordinate (.entry i k)))
    (dual_mem_polynomialFunctions (coordinate (.inverseEntry k j)))

variable {G : Type*} [Group G]

private theorem range_equations (f : G →* GL (Fin n) ℝ) (hf : IsPolynomiallyDefined f.range)
    (u : Pairˣ) : u ∈ (doubleMatrix.comp f).range ↔
      ∀ p ∈ {p : Pair → ℝ | p ∈ polynomialFunctions Pair ∧ ∀ g, p (doubleMatrix (f g)).val = 0},
        p u.val = 0 := by
  constructor
  · rintro ⟨g,rfl⟩ p hp
    exact hp.2 g
  intro hu
  have he : u.val.1 * star u.val.2 = 1 := by
    ext i j
    apply sub_eq_zero.mp
    apply hu (fun x : Pair => (x.1 * star x.2) i j - (1 : Mat) i j)
    refine ⟨polynomial_inverse i j, fun g => ?_⟩
    change ((f g).val * star (star (f g).inv)) i j - _ = 0
    rw [star_star, Units.val_inv, sub_self]
  let a : GL (Fin n) ℝ := Units.map (MonoidHom.fst Mat Mat) u
  have heq : u = doubleMatrix a := by
    apply Units.ext
    refine Prod.ext rfl ?_
    have h : star u.val.2 = a.inv := by
      change a.val * star u.val.2 = 1 at he
      calc
        _ = a.inv * (a.val * star u.val.2) := by rw [← mul_assoc, a.inv_val, one_mul]
        _ = _ := by rw [he, mul_one]
    change u.val.2 = star a.inv
    rw [← h, star_star]
  obtain ⟨S,hS⟩ := hf
  have ha : a ∈ f.range := by
    rw [hS]
    intro p hp
    have h := hu (fun x => MvPolynomial.eval (fun i => coordinate i x) p)
      ⟨polynomial_eval p, fun g => by
        simp only [coordinate_doubleMatrix]
        exact (hS _).mp (show f g ∈ f.range from ⟨g,rfl⟩) p hp⟩
    simp only [heq, coordinate_doubleMatrix] at h
    exact h
  obtain ⟨g,hg⟩ := ha
  exact ⟨g,(congrArg doubleMatrix hg).trans heq.symm⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- A self-adjoint polynomially defined subgroup of real general linear matrices,
with its subspace topology, admits a real reductive group structure. -/
theorem nonempty_realReductiveGroup (f : G →* GL (Fin n) ℝ) (hemb : IsEmbedding f)
    (hf : IsPolynomiallyDefined f.range) (hs : ∀ g ∈ f.range, star g ∈ f.range) :
    Nonempty (RealReductiveGroup Pair G) := by
  have hstar (g : G) : ∃ g' : G, doubleMatrix (f g') =
      (AlgebraInvolution.ofStar : AlgebraInvolution ℝ Pair).units (doubleMatrix (f g)) := by
    obtain ⟨g',hg'⟩ := hs (f g) ⟨g,rfl⟩
    exact ⟨g',by rw [hg']; rfl⟩
  refine ⟨{ dagger := AlgebraInvolution.ofStar
            dagger_isPositive := positive n
            toUnits := doubleMatrix.comp f
            isEmbedding := doubleMatrix_embedding.comp hemb
            equations := {p | p ∈ polynomialFunctions Pair ∧ ∀ g, p (doubleMatrix (f g)).val = 0}
            equations_le := fun _ hp => hp.1
            hull := (doubleMatrix.comp f).range
            mem_hull := range_equations f hf
            dagger_mem_hull := ?_
            range_le := le_rfl
            isOpen_range := ?_
            dagger_mem_range := hstar }⟩
  · rintro _ ⟨g,rfl⟩
    exact hstar g
  · convert isOpen_univ
    exact Set.eq_univ_of_forall fun u => Subgroup.mem_subgroupOf.mpr u.property

end Langlands.TraceFormula.TwistedDiscrete.MatrixRealization
