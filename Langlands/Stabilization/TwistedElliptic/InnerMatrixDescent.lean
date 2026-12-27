import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # A change of basis for a family of conjugate representations -/

noncomputable section

open Matrix
open scoped Kronecker

namespace Langlands.Stabilization.TwistedElliptic.InnerMatrixDescent

variable {K : Type*} [Field K] {n m : ℕ}

/-- The Vandermonde change of basis on the multiplicity space. -/
def change (n : ℕ) (v : Fin m → K) (hv : Function.Injective v) :
    (Matrix (Fin n × Fin m) (Fin n × Fin m) K)ˣ :=
  ((Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [det_kronecker, det_one, one_pow, one_mul]
    exact (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hv)).pow _)
    : IsUnit ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ vandermonde v)).unit

theorem change_val (v : Fin m → K) (hv : Function.Injective v) :
    (change n v hv).val = (1 : Matrix (Fin n) (Fin n) K) ⊗ₖ vandermonde v :=
  IsUnit.unit_spec _

/-- Independent conjugators on the summands. -/
def blocks (U : Fin m → (Matrix (Fin n) (Fin n) K)ˣ) :
    (Matrix (Fin n × Fin m) (Fin n × Fin m) K)ˣ where
  val := blockDiagonal fun i => (U i).val
  inv := blockDiagonal fun i => ((U i)⁻¹).val
  val_inv := by rw [← blockDiagonal_mul]; simp; exact blockDiagonal_one
  inv_val := by rw [← blockDiagonal_mul]; simp; exact blockDiagonal_one

def intertwiner (v : Fin m → K) (hv : Function.Injective v)
    (U : Fin m → (Matrix (Fin n) (Fin n) K)ˣ) :=
  (change n v hv)⁻¹ * blocks U

variable (v : Fin m → K) (hv : Function.Injective v)
    (U : Fin m → (Matrix (Fin n) (Fin n) K)ˣ)

theorem intertwiner_mul (A : Matrix (Fin n) (Fin n) K) :
    let W := change n v hv
    let T := intertwiner v hv U
    W.val * (T.val * (A ⊗ₖ (1 : Matrix (Fin m) (Fin m) K)) * (T⁻¹).val) =
      (blockDiagonal fun i => (U i).val * A * ((U i)⁻¹).val) * W.val := by
  dsimp only [intertwiner]
  simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, ← mul_assoc, Units.mul_inv,
    one_mul, kronecker_one, blockDiagonal_mul]
  rfl

theorem map_change (σ : K →+* K) (p : Equiv.Perm (Fin m)) (hp : ∀ i, σ (v i) = v (p i)) :
    (change n v hv).val.map σ =
      (change n v hv).val.submatrix (Equiv.prodCongr (Equiv.refl _) p) id := by
  rw [change_val]
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases hab : a = b <;> simp [vandermonde_apply, hp, hab]

/-- If a field map simultaneously permutes the labels and the conjugate blocks,
the transformed repeated matrix commutes with scalar transport. -/
theorem map_intertwiner_conj (A B : Matrix (Fin n) (Fin n) K)
    (σ : K →+* K) (p : Equiv.Perm (Fin m)) (hp : ∀ i, σ (v i) = v (p i))
    (h : ∀ i, ((U i).val * A * ((U i)⁻¹).val).map σ =
      (U (p i)).val * B * ((U (p i))⁻¹).val) :
    let T := intertwiner v hv U
    let I := (1 : Matrix (Fin m) (Fin m) K)
    (T.val * (A ⊗ₖ I) * (T⁻¹).val).map σ = T.val * (B ⊗ₖ I) * (T⁻¹).val := by
  let W := change n v hv
  let e := Equiv.prodCongr (Equiv.refl (Fin n)) p
  let D := fun X => blockDiagonal fun i => (U i).val * X * ((U i)⁻¹).val
  have hD : (D A).map σ = (D B).submatrix e e := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases hij : i = j
    · subst j
      simpa [D, e, -blockDiagonal_mul] using congrArg (fun M => M a b) (h i)
    · simp [D, e, -blockDiagonal_mul, blockDiagonal_apply, hij]
  have hW : W.val.map σ = W.val.submatrix e id := map_change v hv σ p hp
  have H := congrArg (fun X => X.map σ) (intertwiner_mul v hv U A)
  dsimp only at H ⊢
  rw [Matrix.map_mul, Matrix.map_mul (L := D A), hD, hW, submatrix_mul_equiv,
    ← intertwiner_mul v hv U B] at H
  apply (W.isUnit.map σ.mapMatrix).mul_right_inj.mp
  change W.val.map σ * _ = W.val.map σ * _
  rw [hW, H]
  exact (Matrix.submatrix_mul_equiv W.val _ e (Equiv.refl _) id).symm

open scoped Topology

variable {F : Type*} [Field F] [CharZero F] [Algebra F K] [IsAlgClosed K]
  {X : Type*} [MulAction (K ≃ₐ[F] K) X]

private theorem exists_labels (E : IntermediateField F K) [FiniteDimensional F E] :
    ∃ (m : ℕ) (_ : NeZero m) (v : Fin m → K) (_ : Function.Injective v)
      (g : Fin m → K ≃ₐ[F] K), ∀ σ : K ≃ₐ[F] K, ∃ p : Equiv.Perm (Fin m),
      (∀ i, σ (v i) = v (p i)) ∧ ∀ i, (g (p i))⁻¹ * (σ * g i) ∈ E.fixingSubgroup := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F E
  have heval := (Field.primitive_element_iff_algHom_eq_of_eval' F K
    (fun _ => IsAlgClosed.splits _) α).mp hα
  let f := fun σ : K ≃ₐ[F] K => σ (α : K)
  have hfin : (Set.range f).Finite := by
    apply (Set.finite_range fun φ : E →ₐ[F] K => φ α).subset
    rintro _ ⟨σ, rfl⟩
    exact ⟨σ.toAlgHom.comp E.val, rfl⟩
  let := hfin.fintype
  let m := Fintype.card (Set.range f)
  let e := (Fintype.equivFin (Set.range f)).symm
  let v : Fin m → K := fun i => (e i).val
  have hv : Function.Injective v := Subtype.val_injective.comp e.injective
  choose g hg using fun i => (e i).property
  refine ⟨m, ⟨Fintype.card_ne_zero⟩, v, hv, g, fun σ => ?_⟩
  let p : Fin m → Fin m := fun i => e.symm ⟨f (σ * g i), σ * g i, rfl⟩
  have hp : ∀ i, σ (v i) = v (p i) := by
    intro i
    change σ (e i).val = (e (e.symm _)).val
    rw [e.apply_symm_apply, ← hg]
    rfl
  have hi : Function.Injective p := fun i j hij => hv (σ.injective
    ((hp i).trans ((congrArg v hij).trans (hp j).symm)))
  refine ⟨Equiv.ofBijective p ⟨hi, Finite.surjective_of_injective hi⟩, hp, fun i => ?_⟩
  have heq : (σ * g i).toAlgHom.comp E.val = (g (p i)).toAlgHom.comp E.val := by
    apply heval
    change σ (f (g i)) = f (g (p i))
    rw [hg, hg]
    exact hp i
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro a ha
  change (g (p i))⁻¹ ((σ * g i) a) = a
  have he : (σ * g i) a = g (p i) a := DFunLike.congr_fun heq (⟨a, ha⟩ : E)
  rw [he]
  exact (g (p i)).symm_apply_apply a

/-- A locally constant family of inner corrections suffices to descend a
positive number of copies, even when the corrections do not form a cocycle. -/
theorem exists_equivariant_copies (r : X → Matrix (Fin n) (Fin n) K)
    (u : (K ≃ₐ[F] K) → (Matrix (Fin n) (Fin n) K)ˣ)
    (hu : ∀ᶠ σ in 𝓝 1, u σ = u 1)
    (hr : ∀ (σ : K ≃ₐ[F] K) (x : X), (r x).map σ =
      (u σ).val * r (σ • x) * ((u σ)⁻¹).val) :
    ∃ (m : ℕ) (_ : NeZero m) (T : (Matrix (Fin n × Fin m) (Fin n × Fin m) K)ˣ),
      ∀ (σ : K ≃ₐ[F] K) (x : X),
        (T.val * (r x ⊗ₖ (1 : Matrix (Fin m) (Fin m) K)) * (T⁻¹).val).map σ =
        T.val * (r (σ • x) ⊗ₖ (1 : Matrix (Fin m) (Fin m) K)) * (T⁻¹).val := by
  obtain ⟨E, hE, hfix⟩ := (krullTopology_mem_nhds_one_iff F K _).mp hu
  obtain ⟨m, hm, v, hv, g, hg⟩ := exists_labels E
  have htriv (τ : K ≃ₐ[F] K) (hτ : τ ∈ E.fixingSubgroup) (x : X) :
      (r x).map τ = r (τ • x) := by
    have htu : u τ = u 1 := hfix hτ
    rw [hr, htu]
    have h := (hr 1 (τ • x)).symm
    rw [one_smul] at h
    exact h
  have hc (τ : K ≃ₐ[F] K) (x : X) :
      (u τ).val * r x * ((u τ)⁻¹).val = (r (τ⁻¹ • x)).map τ := by
    rw [hr, smul_inv_smul]
  refine ⟨m, hm, intertwiner v hv (u ∘ g), fun σ x => ?_⟩
  obtain ⟨p, hp, hpg⟩ := hg σ
  apply map_intertwiner_conj v hv (u ∘ g) (r x) (r (σ • x)) σ.toRingEquiv.toRingHom p hp
  intro i
  dsimp only [Function.comp_apply]
  rw [hc, hc]
  have hh := congrArg (fun A => A.map (g (p i))) (htriv _ (hpg i) ((g i)⁻¹ • x))
  rw [mul_smul, mul_smul, smul_inv_smul] at hh
  have hinv (a : K) : g (p i) ((g (p i))⁻¹ a) = a := (g (p i)).apply_symm_apply a
  simp only [Matrix.map_map, Function.comp_def, AlgEquiv.mul_apply, hinv] at hh ⊢
  exact hh

end Langlands.Stabilization.TwistedElliptic.InnerMatrixDescent
