import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Spectrum.Prime.Topology

noncomputable section

open Matrix
open scoped Matrix Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic

variable {k : Type*} [Field k] {R : Type*} [Ring R]

open scoped IsMulCommutative in
/-- A pairwise commuting collection of idempotents in a finite-dimensional
algebra is finite, even when the algebra itself is noncommutative. -/
theorem finite_commuting_idempotents (k : Type*) [Field k] [Algebra k R]
    [FiniteDimensional k R] {S : Set R} (hc : S.Pairwise Commute)
    (he : ∀ x ∈ S, IsIdempotentElem x) : S.Finite := by
  let B := Algebra.adjoin k S
  have : IsMulCommutative B := Algebra.isMulCommutative_adjoin k hc
  have : IsArtinianRing B := IsArtinianRing.of_finite k B
  have : Finite (TopologicalSpace.Clopens (PrimeSpectrum B)) :=
    Finite.of_injective (fun x => (x : Set (PrimeSpectrum B))) SetLike.coe_injective
  have : Finite {x : B // IsIdempotentElem x} :=
    Finite.of_injective _ (PrimeSpectrum.isIdempotentElemEquivClopens (R := B)).injective
  let f : S → {x : B // IsIdempotentElem x} := fun x =>
    ⟨⟨x.val,Algebra.subset_adjoin x.property⟩,Subtype.ext (he x.val x.property)⟩
  exact Finite.of_injective f fun _ _ h => Subtype.ext (congrArg (fun x => x.val.val) h)

variable {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*}

/-- The diagonal with labels `d` in coordinates given by `g`. -/
def transportedDiagonal (g : GL n k) (d : n → k) : Matrix n n k :=
  (g⁻¹).val * diagonal d * g.val

private theorem diagonal_intertwines_iff (d : n → k) (X : Matrix n n k) :
    diagonal d * X = X * diagonal d ↔ ∀ i j, d i ≠ d j → X i j = 0 := by
  constructor
  · intro h i j hij
    have hv := congrArg (fun m : Matrix n n k => m i j) h
    rw [diagonal_mul,mul_diagonal,mul_comm (X i j)] at hv
    exact (mul_eq_zero.mp (show (d i - d j) * X i j = 0 by
      rw [sub_mul,hv,sub_self])).resolve_left (sub_ne_zero.mpr hij)
  · intro h
    ext i j
    rw [diagonal_mul,mul_diagonal]
    by_cases h' : d i = d j
    · rw [h',mul_comm]
    · rw [h i j h',mul_zero,zero_mul]

theorem transportedDiagonal_eq_iff (g h : GL n k) (d : n → k) :
    transportedDiagonal g d = transportedDiagonal h d ↔
    ∀ i j, d i ≠ d j → (g * h⁻¹).val i j = 0 := by
  rw [← diagonal_intertwines_iff]
  constructor
  · intro he
    have hu := congrArg (fun X => g.val * X * (h⁻¹).val) he
    simpa only [transportedDiagonal,Units.val_mul,mul_assoc,Units.mul_inv_cancel_left,
      Units.mul_inv,mul_one] using hu
  · intro he
    have hu := congrArg (fun X => (g⁻¹).val * X * h.val) he
    simpa only [transportedDiagonal,Units.val_mul,mul_assoc,Units.inv_mul_cancel_left,
      Units.inv_mul,mul_one] using hu

theorem transportedDiagonal_commute_iff (g : GL n k) (d : n → k) (X : Matrix n n k) :
    Commute (transportedDiagonal g d) X ↔
    ∀ i j, d i ≠ d j → (g.val * X * (g⁻¹).val) i j = 0 := by
  rw [← diagonal_intertwines_iff]
  constructor
  · intro he
    have hu := congrArg (fun Y => g.val * Y * (g⁻¹).val) he.eq
    simpa only [transportedDiagonal,mul_assoc,Units.mul_inv_cancel_left,Units.mul_inv,
      mul_one] using hu
  · intro he
    have hu := congrArg (fun Y => (g⁻¹).val * Y * g.val) he
    unfold Commute SemiconjBy
    simpa only [transportedDiagonal,mul_assoc,Units.inv_mul_cancel_left,Units.inv_mul,
      mul_one] using hu

theorem transportedDiagonal_commute_comp {g : GL n k} {d : n → k} {X : Matrix n n k}
    (h : Commute (transportedDiagonal g d) X) (f : k → k) :
    Commute (transportedDiagonal g (f ∘ d)) X := by
  rw [transportedDiagonal_commute_iff] at h ⊢
  exact fun i j hij => h i j (fun he => hij (congrArg f he))

private theorem finite_transported_projectors (g : ι → GL n k) (d : n → k)
    (hc : ∀ a b, Commute (transportedDiagonal (g a) d) (transportedDiagonal (g b) d))
    (i : n) :
    (Set.range fun a => transportedDiagonal (g a)
      (fun j => if d j = d i then 1 else 0)).Finite := by
  apply finite_commuting_idempotents k
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _
    let f : k → k := fun x => if x = d i then 1 else 0
    exact transportedDiagonal_commute_comp (transportedDiagonal_commute_comp (hc b a) f).symm f
  · rintro _ ⟨a,rfl⟩
    let z : n → k := fun j => if d j = d i then 1 else 0
    have h : diagonal z * diagonal z = diagonal z := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext j
      simp [z]
    change transportedDiagonal (g a) z * transportedDiagonal (g a) z = _
    simp only [transportedDiagonal,mul_assoc,Units.mul_inv_cancel_left]
    rw [← mul_assoc (diagonal z),h]

/-- A family of pairwise commuting conjugates of a fixed diagonal
matrix has finite range. -/
theorem finite_range_transportedDiagonal (g : ι → GL n k) (d : n → k)
    (hc : ∀ a b, Commute (transportedDiagonal (g a) d) (transportedDiagonal (g b) d)) :
    (Set.range fun a => transportedDiagonal (g a) d).Finite := by
  let P := fun (i : n) (a : ι) => transportedDiagonal (g a)
    (fun j => if d j = d i then 1 else 0)
  have : ∀ i, Finite (Set.range (P i)) := finite_transported_projectors g d hc
  let U := Set.range fun a => transportedDiagonal (g a) d
  let f : U → ∀ i, Set.range (P i) := fun x i => ⟨P i x.property.choose,_,rfl⟩
  refine Finite.of_injective f ?_
  intro x y hxy
  apply Subtype.ext
  rw [← x.property.choose_spec,← y.property.choose_spec]
  apply (transportedDiagonal_eq_iff _ _ d).2
  intro i j hij
  have he := congrArg Subtype.val (congrFun hxy i)
  exact (transportedDiagonal_eq_iff _ _ (fun l => if d l = d i then 1 else 0)).mp he
    i j (by simp [Ne.symm hij])

end Langlands.TraceFormula.GeometricKernel.Adelic
