import Langlands.Stabilization.StandardModel.RankOneNormalizer
import Langlands.Stabilization.StandardModel.MatrixTangent

/-! # The positive root in the barred rank-one group -/

noncomputable section
namespace Langlands.Stabilization.StandardModel.RankOneBlock

open Endoscopy.Parameter Coefficient MvPolynomial Tangent

variable {n : ℕ} {G : Subgroup (ComplexGL n)} (M : RankOneBlock G)

private theorem eval_subst {ι κ : Type} (v : κ → ℂ) (f : ι → MvPolynomial κ ℂ)
    (p : MvPolynomial ι ℂ) : eval v (bind₁ f p) = eval (fun k => eval v (f k)) p := by
  change aeval v _ = aeval _ _
  rw [aeval_bind₁]; rfl

/-- The four coordinate derivatives separate tangent vectors from zero. -/
theorem detects (V : Matrix (Fin n) (Fin n) ℂ) (hv : Tangent (neutral G) V) (hn : V ≠ 0) :
    ∃ k, slope V (M.read k) ≠ 0 := by
  by_contra! h
  have ha : eval (fun ij => (1 : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2) (M.read 0) = 1 := by
    change M.coords 1 0 = 1
    simpa using congrFun (M.coords_diag 1) 0
  have hz : slope V (M.read 0 ^ M.power) = 0 := by
    simpa using slope_zero V M.read h ((X 0) ^ M.power)
  apply hn
  ext i j
  have he : slope V (bind₁ M.read (M.write i j)) = slope V (M.read 0 ^ M.power * X (i,j)) := by
    apply slope_eq V hv
    rw [← M.image]
    rintro _ ⟨x, rfl⟩
    rw [eval_subst, map_mul, map_pow, eval_X]
    exact M.recover_cover x i j
  rw [slope_zero V M.read h, slope_mul, slope_X, map_pow, ha, hz, zero_mul, one_pow,
    one_mul, add_zero] at he
  exact he.symm

private theorem diag_conj (t : ℂˣ) (x : SL₂) :
    (diag t * x * (diag t)⁻¹).val = !![x 0 0, t.val ^ 2 * x 0 1;
      (t.val⁻¹)^2 * x 1 0, x 1 1] := by
  rw [← map_inv]
  change (diag t).val * x.val * (diag t⁻¹).val = _
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;>
    field_simp

private def factors (t : ℂˣ) : Fin 4 → ℂ := ![1, 1, t.val ^ 2, (t.val⁻¹)^2]

private theorem coords_conj (t : ℂˣ) (x : SL₂) (k : Fin 4) :
    M.coords (M.cover (diag t) * M.cover x * (M.cover (diag t))⁻¹) k =
      factors t k * M.coords (M.cover x) k := by
  rw [← map_inv, ← map_mul, ← map_mul, M.coords_cover, M.coords_cover]
  have entry (i j : Fin 2) : (diag t * x * (diag t)⁻¹) i j =
      !![x 0 0, t.val ^ 2 * x 0 1; (t.val⁻¹)^2 * x 1 0, x 1 1] i j :=
    congrArg (fun a => a i j) (diag_conj t x)
  simp only [entry]
  fin_cases k <;> simp [factors] <;> ring

private theorem eigenvalue (V : Matrix (Fin n) (Fin n) ℂ) (hv : Tangent (neutral G) V)
    (k : Fin 4) (hk : slope V (M.read k) ≠ 0) (t : ℂˣ) (c : ℂ)
    (hc : (M.cover (diag t)).val * V = c • (V * (M.cover (diag t)).val)) :
    c = factors t k := by
  apply mul_right_cancel₀ hk
  rw [← slope_conjugate V _ c hc, ← slope_C_mul]
  apply slope_eq V hv
  rw [← M.image]
  rintro _ ⟨x, rfl⟩
  rw [eval_subst, map_mul, eval_C]
  simp only [conjugate_eval]
  exact M.coords_conj t x k

private theorem exponent_eq {i j : ℤ} (h : (2 : ℂ) ^ i = 2 ^ j) : i = j := by
  apply (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
  apply Complex.ofReal_injective
  simpa using h

private theorem pos_unique (α : Fin 1 → ℤ) (hr : IsRoot (neutral G) M.chart α)
    (hp : 0 < α 0) : α 0 = 3 - (M.e : ℤ) := by
  obtain ⟨_, V, hn, hv, he⟩ := hr
  obtain ⟨k, hk⟩ := M.detects V hv hn
  let t : ℂˣ := Units.mk0 2 (by norm_num)
  have hc := he (fun _ => t ^ M.e)
  change (M.torusEquiv (fun _ => t ^ M.e)).val.val * V =
    torusCharacter (d := 1) α (fun _ => t ^ M.e) • (V * (M.torusEquiv (fun _ => t ^ M.e)).val.val) at hc
  rw [M.coord_diag] at hc
  have h := M.eigenvalue V hv k hk t _ hc
  have h' : (2 : ℂ) ^ ((M.e : ℤ) * α 0) = ![(2 : ℂ) ^ (0 : ℤ), 2 ^ (0 : ℤ),
      2 ^ (2 : ℤ), 2 ^ (-2 : ℤ)] k := by
    rw [zpow_mul, zpow_natCast]
    simpa [torusCharacter, factors, t, inv_pow] using h
  fin_cases k <;> have heq := exponent_eq h' <;> rcases M.degree with hdeg|hdeg <;>
    rw [hdeg] at heq ⊢ <;> norm_num at heq ⊢ <;> omega

private def upper (t : ℂ) : SL₂ := ⟨!![1,t;0,1], by simp [Matrix.det_fin_two]⟩

private theorem upper_zero : upper 0 = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upper]

private theorem upper_diag (t : ℂˣ) (z : ℂ) :
    diag t * upper z = upper (t.val ^ 2 * z) * diag t := by
  apply mul_inv_eq_iff_eq_mul.mp
  apply Subtype.ext
  rw [diag_conj]
  simp [upper]

private def upperPath (c : ℂ) (ij : Fin n × Fin n) : Polynomial ℂ :=
  aeval ![1,1, Polynomial.C c * Polynomial.X, 0] (M.write ij.1 ij.2)

private theorem upper_eval (c z : ℂ) (ij : Fin n × Fin n) :
    (M.upperPath c ij).eval z = (M.cover (upper (c*z))).val ij.1 ij.2 := by
  rw [upperPath, eval_path]
  have e : (fun k => (![1, 1, Polynomial.C c * Polynomial.X, 0] k : Polynomial ℂ).eval z) =
      ![1,1,c*z,0] := by funext k; fin_cases k <;> simp
  rw [e]
  simpa [upper] using M.recover (upper (c*z)) ij.1 ij.2

private theorem upper_start (k : Fin n × Fin n) :
    (M.upperPath 1 k).eval 0 = (1 : Matrix (Fin n) (Fin n) ℂ) k.1 k.2 := by
  rw [upper_eval, mul_zero, upper_zero, map_one]; rfl

/-- Tangent vector of the upper unipotent line in the image. -/
def raising : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (M.upperPath 1 (i,j)).coeff 1

private theorem upper_speed (c : ℂ) (ij : Fin n × Fin n) :
    (M.upperPath c ij).coeff 1 = c * M.raising ij.1 ij.2 := by
  change (M.upperPath c ij).coeff 1 = c * (M.upperPath 1 ij).coeff 1
  unfold upperPath
  apply path_coeff
  · intro k; fin_cases k <;> simp
  · intro k; fin_cases k <;> simp [Polynomial.coeff_one]

theorem raising_tangent : Tangent (neutral G) M.raising := by
  apply Tangent.of_path M.raising (M.upperPath 1) M.upper_start (fun k => rfl)
  intro t
  exact ⟨M.cover (upper (1*t)), by rw [← M.image]; exact ⟨_,rfl⟩, M.upper_eval 1 t⟩

theorem raising_ne : M.raising ≠ 0 := by
  have he : aeval (M.upperPath 1) (M.read 2) = Polynomial.X := by
    apply Polynomial.funext
    intro z
    rw [eval_path, funext (M.upper_eval 1 z), Polynomial.eval_X]
    change M.coords (M.cover (upper (1*z))) 2 = z
    rw [M.coords_cover]
    simp [upper]
  intro h
  have hz := slope_path M.raising (M.upperPath 1) M.upper_start (fun k => rfl) (M.read 2)
  rw [he, Polynomial.coeff_X_one, h] at hz
  have h' := path_coeff (line (0 : Matrix (Fin n) (Fin n) ℂ)) (line 0) 0 (fun _ => rfl)
    (fun k => by rw [line_one]; simp) (M.read 2)
  rw [zero_mul] at h'
  exact one_ne_zero (hz.trans h')

theorem raising_weight (t : ℂˣ) : (M.cover (diag t)).val * M.raising =
    (t.val ^ 2) • (M.raising * (M.cover (diag t)).val) := by
  let A := (M.cover (diag t)).val
  ext i j
  have h : (∑ k, Polynomial.C (A i k) * M.upperPath 1 (k,j)) =
      ∑ k, M.upperPath (t.val ^ 2) (i,k) * Polynomial.C (A k j) := by
    apply Polynomial.funext
    intro z
    have e := congrArg M.cover (upper_diag t z)
    rw [map_mul, map_mul] at e
    have he := congrArg (fun x : ComplexGL n => x.val i j) e
    change (A * (M.cover (upper z)).val) i j = ((M.cover (upper (t.val ^ 2*z))).val * A) i j at he
    simpa [Polynomial.eval_finsetSum, upper_eval, Matrix.mul_apply] using he
  have he := congrArg (fun p : Polynomial ℂ => p.coeff 1) h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C,
    upper_speed, one_mul, mul_assoc, ← Finset.mul_sum] at he
  simpa only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using he

theorem root_pos : 0 < 3 - (M.e : ℤ) := by rcases M.degree with h|h <;> omega

theorem root : IsRoot (neutral G) M.chart (fun _ => 3 - (M.e : ℤ)) := by
  refine ⟨?_, M.raising, M.raising_ne, M.raising_tangent, ?_⟩
  · intro he
    exact M.root_pos.ne' (congrFun he (0 : Fin 1))
  · intro z
    change Fin 1 → ℂˣ at z
    obtain ⟨t, ht⟩ := M.pow_onto (z 0)
    have hz : z = fun _ => t ^ M.e := by
      funext i
      rw [Subsingleton.elim i 0]
      exact Units.ext (by simpa using ht.symm)
    change (M.torusEquiv z).val.val * M.raising =
      torusCharacter (d := 1) (fun _ => 3 - (M.e : ℤ)) z • (M.raising * (M.torusEquiv z).val.val)
    rw [hz, M.coord_diag, M.raising_weight]
    congr 1
    rcases M.degree with h|h <;> norm_num [torusCharacter, h]

/-- The positive system determined by the positive half-line in the chosen chart. -/
def base : BasedTorus G where
  T := M.torus
  chart := M.chart
  le := M.torus_le
  maximal := M.torus_maximal
  positive := {fun _ => 3 - (M.e : ℤ)}
  chamber := by
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro α h
      change Fin 1 → ℤ at α
      have hn : α 0 ≠ 0 := by
        intro he
        apply h.1
        funext i
        rw [Subsingleton.elim (α := Fin 1) i 0]; exact he
      change (∑ i : Fin 1, (α i : ℝ) * 1) ≠ 0
      simpa using hn
    · intro α
      change Fin 1 → ℤ at α
      change α ∈ ({fun _ => 3 - (M.e : ℤ)} : Finset (Fin 1 → ℤ)) ↔ IsRoot (neutral G) M.chart α ∧
        0 < ∑ i : Fin 1, (α i : ℝ) * 1
      simp only [Finset.mem_singleton, Fin.sum_univ_one, mul_one, Int.cast_pos]
      constructor
      · rintro rfl; exact ⟨M.root, M.root_pos⟩
      · rintro ⟨hr,hp⟩
        funext i
        rw [Subsingleton.elim i 0]
        exact M.pos_unique α hr hp

end Langlands.Stabilization.StandardModel.RankOneBlock
