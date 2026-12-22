import Langlands.Stabilization.StandardModel.RankOne
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The diagonal torus in the rank-one image -/

noncomputable section
namespace Langlands.Stabilization.StandardModel.RankOneBlock

open Endoscopy.Parameter Coefficient MvPolynomial

variable {n : ℕ} {G : Subgroup (ComplexGL n)} (M : RankOneBlock G)

/-- The simply connected diagonal subgroup. -/
def diag : ℂˣ →* SL₂ where
  toFun t := ⟨!![t.val, 0; 0, (t⁻¹).val], by simp [Matrix.det_fin_two]⟩
  map_one' := by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' := by
    intro x y
    apply Subtype.ext
    change _ = !![x.val, 0; 0, (x⁻¹).val] * !![y.val, 0; 0, (y⁻¹).val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

@[simp] theorem diag_val (t : ℂˣ) : (diag t).val = !![t.val, 0; 0, (t⁻¹).val] := rfl

/-- The diagonal torus downstairs. -/
def torus : Subgroup (ComplexGL n) := (M.cover.comp diag).range

theorem torus_le : M.torus ≤ neutral G := by
  rw [← M.image]
  rintro _ ⟨t, rfl⟩
  exact ⟨diag t, rfl⟩

theorem diag_mem (t : ℂˣ) : M.cover (diag t) ∈ M.torus := ⟨t, rfl⟩

theorem torus_induction {p : ComplexGL n → Prop} {x} (hx : x ∈ M.torus)
    (h : ∀ t, p (M.cover (diag t))) : p x := by
  obtain ⟨t, rfl⟩ := hx
  exact h t

/-- Polynomial coordinates evaluated on the ambient matrix. -/
def coords (x : ComplexGL n) (k : Fin 4) := eval (fun ij => x.val ij.1 ij.2) (M.read k)

theorem coords_cover (x : SL₂) : M.coords (M.cover x) =
    ![x 0 0 ^ M.e, x 1 1 ^ M.e, x 0 0 ^ (M.e - 1) * x 0 1, x 0 0 ^ (M.e - 1) * x 1 0] :=
  M.entries x

theorem coords_diag (t : ℂˣ) : M.coords (M.cover (diag t)) =
    ![t.val ^ M.e, (t.val ^ M.e)⁻¹, 0, 0] := by
  rw [M.coords_cover]
  simp [inv_pow]

theorem recover_cover (x : SL₂) (i j : Fin n) :
    eval (M.coords (M.cover x)) (M.write i j) =
      M.coords (M.cover x) 0 ^ M.power * (M.cover x).val i j := by
  rw [M.coords_cover]; exact M.recover x i j

theorem diagonal_eq (t u : ℂˣ) : M.cover (diag t) = M.cover (diag u) ↔ t.val ^ M.e = u.val ^ M.e := by
  constructor
  · intro h
    have e := congrArg (fun x => M.coords x 0) h
    simpa only [M.coords_diag, Matrix.cons_val_zero] using e
  · intro h
    have e : M.coords (M.cover (diag t)) = M.coords (M.cover (diag u)) := by
      rw [M.coords_diag, M.coords_diag, h]
    apply Units.ext
    ext i j
    have h₁ := M.recover_cover (diag t) i j
    rw [e, M.recover_cover] at h₁
    exact (mul_left_cancel₀ (pow_ne_zero _ (by
      rw [M.coords_diag, Matrix.cons_val_zero]; exact pow_ne_zero _ u.ne_zero)) h₁).symm

theorem pow_onto (z : ℂˣ) : ∃ t : ℂˣ, t.val ^ M.e = z.val := by
  have hp : 0 < M.e := by rcases M.degree with h|h <;> omega
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq z.val hp
  have hn : t ≠ 0 := by rintro rfl; exact z.ne_zero (ht.symm.trans (zero_pow hp.ne'))
  exact ⟨Units.mk0 t hn, ht⟩

theorem diag_coords (x : M.torus) : M.coords x.val 0 * M.coords x.val 1 = 1 := by
  refine M.torus_induction (p := fun x => M.coords x 0 * M.coords x 1 = 1) x.property ?_
  intro t
  simp [M.coords_diag]

/-- Reading the first coordinate gives the inverse parametrization of the image. -/
def torusRead : M.torus →* (Fin 1 → ℂˣ) where
  toFun x _ := ⟨M.coords x.val 0, M.coords x.val 1, M.diag_coords x,
    (mul_comm _ _).trans (M.diag_coords x)⟩
  map_one' := by
    funext i
    apply Units.ext
    change M.coords 1 0 = 1
    simpa using congrFun (M.coords_diag 1) 0
  map_mul' := by
    rintro ⟨_, t, rfl⟩ ⟨_, u, rfl⟩
    funext i
    apply Units.ext
    change M.coords (M.cover (diag t) * M.cover (diag u)) 0 =
      M.coords (M.cover (diag t)) 0 * M.coords (M.cover (diag u)) 0
    rw [← map_mul, ← map_mul]
    rw [M.coords_diag, M.coords_diag, M.coords_diag]
    simp [mul_pow]

theorem torusRead_bijective : Function.Bijective M.torusRead := by
  constructor
  · rintro ⟨_, t, rfl⟩ ⟨_, u, rfl⟩ h
    apply Subtype.ext
    apply (M.diagonal_eq t u).2
    have e : M.coords (M.cover (diag t)) 0 = M.coords (M.cover (diag u)) 0 :=
      congrArg Units.val (congrFun h 0)
    simpa only [M.coords_diag, Matrix.cons_val_zero] using e
  · intro z
    obtain ⟨t, ht⟩ := M.pow_onto (z 0)
    refine ⟨⟨M.cover (diag t), M.diag_mem t⟩, ?_⟩
    funext i
    apply Units.ext
    change M.coords (M.cover (diag t)) 0 = (z i).val
    rw [M.coords_diag, Matrix.cons_val_zero, ht, Subsingleton.elim i 0]

/-- Algebraic coordinates with character lattice indexed by `Fin 1`. -/
def torusEquiv : (Fin 1 → ℂˣ) ≃* M.torus :=
  (MulEquiv.ofBijective M.torusRead M.torusRead_bijective).symm

theorem coord_apply (z : Fin 1 → ℂˣ) : M.coords (M.torusEquiv z).val 0 = (z 0).val :=
  congrArg Units.val (congrFun (M.torusEquiv.symm_apply_apply z) 0)

theorem coord_diag (t : ℂˣ) : (M.torusEquiv (fun _ => t ^ M.e)).val = M.cover (diag t) := by
  suffices M.torusEquiv (fun _ => t ^ M.e) = ⟨M.cover (diag t), M.diag_mem t⟩ from
    congrArg Subtype.val this
  apply M.torusEquiv.symm.injective
  rw [MulEquiv.symm_apply_apply]
  funext i
  apply Units.ext
  change (t ^ M.e).val = M.coords (M.cover (diag t)) 0
  simp [M.coords_diag]

theorem torus_equation (x : ComplexGL n) (hx : x ∈ M.torus) (i j : Fin n) :
    eval ![M.coords x 0, M.coords x 1, 0, 0] (M.write i j) =
      M.coords x 0 ^ M.power * x.val i j := by
  refine M.torus_induction (p := fun x => eval ![M.coords x 0, M.coords x 1, 0, 0]
    (M.write i j) = M.coords x 0 ^ M.power * x.val i j) hx fun t => ?_
  simpa [M.coords_diag] using M.recover_cover (diag t) i j

private theorem eval_four {ι : Type} (f : ι → ℂ) (a b : MvPolynomial ι ℂ)
    (p : MvPolynomial (Fin 4) ℂ) :
    eval f (bind₁ ![a, b, 0, 0] p) = eval ![eval f a, eval f b, 0, 0] p := by
  change aeval f _ = aeval _ _
  rw [aeval_bind₁]
  congr 2
  funext k
  fin_cases k <;> rfl

theorem torus_algebraic : Algebraic M.torus := by
  intro x hx
  have hp : M.coords x 0 * M.coords x 1 = 1 := by
    have h := hx (M.read 0 * M.read 1 - 1) (by
      intro y hy
      rw [map_sub, map_mul, map_one, sub_eq_zero]
      exact M.diag_coords ⟨y, hy⟩)
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h
    exact h
  let u : ℂˣ := ⟨M.coords x 0, M.coords x 1, hp, (mul_comm _ _).trans hp⟩
  obtain ⟨t, ht⟩ := M.pow_onto u
  have ht' : t.val ^ M.e = M.coords x 0 := ht
  have hu : (M.coords x 0)⁻¹ = M.coords x 1 := inv_eq_of_mul_eq_one_right hp
  suffices x = M.cover (diag t) from this.symm ▸ M.diag_mem t
  apply Units.ext
  ext i j
  let p := bind₁ ![M.read 0, M.read 1, 0, 0] (M.write i j) - M.read 0 ^ M.power * X (i, j)
  have eval_p (y : ComplexGL n) : eval (fun ij => y.val ij.1 ij.2) p = 0 ↔
      eval ![M.coords y 0, M.coords y 1, 0, 0] (M.write i j) = M.coords y 0 ^ M.power * y.val i j := by
    dsimp [p]
    rw [map_sub, map_mul, map_pow, eval_X, sub_eq_zero]
    rw [eval_four]; rfl
  have h := (eval_p x).mp (hx p fun y hy => (eval_p y).mpr (M.torus_equation y hy i j))
  have hh := M.recover_cover (diag t) i j
  rw [M.coords_diag, Matrix.cons_val_zero, ht', hu] at hh
  exact mul_left_cancel₀ (pow_ne_zero _ u.ne_zero) (h.symm.trans hh)

/-- In the image the diagonal parameter is the `e`-th power of the original one. -/
def chart : TorusChart M.torus where
  closed := M.torus_algebraic
  rank := 1
  coord := M.torusEquiv
  regular := by
    intro i j
    refine ⟨X (false, 0) ^ M.power * bind₁ ![X (true, 0), X (false, 0), 0, 0] (M.write i j), ?_⟩
    intro z
    rw [map_mul, map_pow, eval_four, eval_X, eval_X]
    let x := M.torusEquiv z
    have h₀ : M.coords x.val 0 = (z 0).val := M.coord_apply z
    have h₁ : M.coords x.val 1 = (z 0).val⁻¹ := by
      rw [← h₀]; exact (inv_eq_of_mul_eq_one_right (M.diag_coords x)).symm
    have he := M.torus_equation x.val x.property i j
    rw [h₀, h₁] at he
    simp only [Bool.false_eq_true, ↓reduceIte, Units.val_inv_eq_inv_val]
    rw [he, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (z 0).ne_zero, one_pow, one_mul]
  inverse_regular := by
    intro i
    refine ⟨rename (Prod.mk true) (M.read 0), fun x => ?_⟩
    rw [eval_rename]; rfl

end Langlands.Stabilization.StandardModel.RankOneBlock
