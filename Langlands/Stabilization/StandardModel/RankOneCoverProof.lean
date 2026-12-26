import Langlands.Stabilization.StandardModel.RankOneCover
import Langlands.Stabilization.StandardModel.MatrixTangent
import Langlands.Stabilization.StandardModel.RankOneTorus
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Algebra.Polynomial.Derivative

/-! # Construction of the four rank-one coordinates -/

noncomputable section
namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Coefficient MvPolynomial Tangent
open scoped Classical

namespace RankOneCover

variable {n : ℕ} {S Z : Subgroup (ComplexGL n)} (M : RankOneCover S) (B : Barred S Z)

/-- The composite cover of the barred identity component. -/
def quotient : SL₂ →* ComplexGL B.m := B.group.subtype.comp (B.proj.comp M.map)

theorem quotient_image : (M.quotient B).range = neutral B.group := by
  rw [neutral, ← B.component_image, ← M.image, Subgroup.map_map]
  ext x
  constructor
  · rintro ⟨g, rfl⟩; exact ⟨M.map g, ⟨g,rfl⟩, rfl⟩
  · rintro ⟨_, ⟨g,rfl⟩, rfl⟩; exact ⟨g,rfl⟩

theorem quotient_signs (g : ComplexGL B.m) (hg : g ∈ B.group) :
    ∃ s ∈ Component B.group g, ∀ x, s * M.quotient B x = M.quotient B x * s := by
  obtain ⟨y, hy⟩ := B.quotient.1 ⟨g,hg⟩
  obtain ⟨s, ⟨u,hu⟩, h⟩ := M.signs y
  refine ⟨(B.proj s).val, ?_, ?_⟩
  · change (B.proj s).val * g⁻¹ ∈ neutral B.group
    rw [← M.quotient_image B]
    refine ⟨u, ?_⟩
    change (B.proj (M.map u)).val = _
    rw [hu, map_mul, map_inv, hy]; rfl
  · intro x
    have he := congrArg B.proj (h x)
    rw [map_mul, map_mul] at he
    exact congrArg Subtype.val he

private theorem eval_bind {ι κ : Type} (v : κ → ℂ) (f : ι → MvPolynomial κ ℂ)
    (p : MvPolynomial ι ℂ) : eval v (bind₁ f p) = eval (fun k => eval v (f k)) p := by
  change aeval v _ = aeval _ _
  rw [aeval_bind₁]; rfl

private theorem poly_inverse {m : ℕ} (π : SL₂ →* ComplexGL m) :
    ∀ i j, ∃ p : MvPolynomial (Fin m × Fin m) ℂ, ∀ g : SL₂,
      eval (fun k => (π g).val k.1 k.2) p = ((π g)⁻¹).val i j := by
  let Xs : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) ℂ) :=
    Matrix.of fun i j => X (i,j)
  intro i j
  refine ⟨Xs.adjugate i j, fun g => ?_⟩
  have hg : (π g).val.det = 1 := by
    let d := Matrix.GeneralLinearGroup.det.comp π
    have h := Abelianization.commutator_subset_ker d
    rw [Matrix.SL2.commutator_eq_top (by norm_num : (2 : ℂ) ≠ 0) (by norm_num)] at h
    exact congrArg Units.val (show d g = 1 from h (Subgroup.mem_top g))
  let f := eval (fun k : Fin m × Fin m => (π g).val k.1 k.2)
  have he : f.mapMatrix Xs = (π g).val := by
    ext i j
    change eval _ (X (i,j)) = _
    rw [eval_X]
  change (f.mapMatrix Xs.adjugate) i j = _
  rw [f.map_adjugate, he]
  have h := (π g).val.mul_adjugate
  rw [hg, one_smul] at h
  have heq : (π g).val.adjugate = ((π g)⁻¹).val := by
    calc
      _ = ((π g)⁻¹).val * ((π g).val * (π g).val.adjugate) := by
        rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = _ := by rw [h, Matrix.mul_one]
  rw [heq]

private def Regular {m : ℕ} (π : SL₂ →* ComplexGL m) : Prop :=
  ∀ i j, ∃ p : MvPolynomial (Fin 2 × Fin 2) ℂ, ∀ x : SL₂,
    eval (entries x) p = (π x).val i j

private theorem quotient_regular : Regular (M.quotient B) := by
  choose f hf using M.regular
  choose r hr using poly_inverse (S.subtype.comp M.map)
  let F : Bool × Fin n × Fin n → MvPolynomial (Fin 2 × Fin 2) ℂ := fun u =>
    if u.1 then f u.2.1 u.2.2 else bind₁ (fun ij => f ij.1 ij.2) (r u.2.1 u.2.2)
  intro i j
  obtain ⟨p,hp⟩ := B.quotient.2.2 i j
  refine ⟨bind₁ F p, fun g => ?_⟩
  rw [eval_bind]
  refine Eq.trans ?_ (hp (M.map g))
  congr 2
  funext u
  rcases u with ⟨(_|_),i,j⟩
  · change eval _ (bind₁ _ _) = _
    rw [eval_bind]
    simp only [hf]
    exact hr i j g
  · exact hf i j g

private def U (z : ℂ) : SL₂ := ⟨!![1,z;0,1], by simp [Matrix.det_fin_two]⟩

private theorem U_zero : U 0 = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [U]

private theorem U_add (x y : ℂ) : U (x+y) = U x * U y := by
  apply Subtype.ext
  change (U (x+y)).val = (U x).val * (U y).val
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [U, add_comm]

private def δ (s : ℂˣ) : SL₂ := RankOneBlock.diag s

private theorem unit_scale (s : ℂˣ) (v : ℂ) : δ s * U v = U (s.val ^ 2 * v) * δ s := by
  apply Subtype.ext
  change (RankOneBlock.diag s).val * (U v).val = (U _).val * (RankOneBlock.diag s).val
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [U]
  field_simp

private def double : ℂˣ := Units.mk0 2 (by norm_num)

private theorem noncentral (v : ℂ) (hv : v ≠ 0) : M.map (U v) ∉ Subgroup.center S := by
  intro h
  have he := Subgroup.mem_center_iff.mp h (M.map (δ double))
  rw [← map_mul, unit_scale, ← map_mul] at he
  have hu : M.map (U (3*v)) = 1 := by
    have h' : M.map (U (double.val ^ 2 * v)) = M.map (U v) := by
      rw [map_mul, map_mul, mul_right_cancel_iff] at he
      exact he
    rw [show double.val ^ 2 * v = 3*v+v by simp [double]; ring, U_add, map_mul] at h'
    exact mul_right_cancel (h'.trans (one_mul _).symm)
  have hc := Subgroup.mem_center_iff.mp (M.central (show U (3*v) ∈ M.map.ker from hu)) (δ double)
  rw [unit_scale, mul_right_cancel_iff] at hc
  have he' := congrArg (fun y : SL₂ => y 0 1) hc
  simp [U, double] at he'
  apply hv; linear_combination he' / 9

private theorem quotient_nonzero : M.quotient B (U 1) ≠ 1 := by
  intro h
  exact M.noncentral 1 one_ne_zero (B.quotient.2.1 (show M.map (U 1) ∈ B.proj.ker from Subtype.ext h))

variable {m : ℕ} {π : SL₂ →* ComplexGL m}

private theorem nonconstant_coeff {p : Polynomial ℂ} (hd : p.eval 1 ≠ p.eval 0) :
    ∃ t : ℂ, (p.comp (Polynomial.C t + Polynomial.X)).coeff 1 ≠ 0 := by
  by_contra! h
  have he : p.derivative = 0 := by
    apply Polynomial.funext
    intro t
    have ht : (p.comp (Polynomial.C t + Polynomial.X)).derivative.eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simp [h t]
    simpa [Polynomial.derivative_comp] using ht
  exact hd (by rw [Polynomial.eq_C_of_derivative_eq_zero he]; simp)

private theorem nonzero_speed (hπ : Regular π) (hn : π (U 1) ≠ 1) :
    ∃ i j, ∃ p : MvPolynomial (Fin 2 × Fin 2) ℂ,
      (∀ x, eval (entries x) p = (π x).val i j) ∧
      (aeval (fun ij => Polynomial.C (entries 1 ij) +
        Polynomial.X * Polynomial.C (if ij = (0,1) then 1 else 0)) p).coeff 1 ≠ 0 := by
  choose f hf using hπ
  let u := fun ij : Fin 2 × Fin 2 => Polynomial.C (entries 1 ij) +
        Polynomial.X * Polynomial.C (if ij = (0,1) then 1 else 0)
  let p := fun i j => aeval u (f i j)
  have he (i j : Fin m) (t : ℂ) : (p i j).eval t = (π (U t)).val i j := by
    unfold p
    rw [← hf i j, eval_path]
    congr 2
    funext ⟨a,b⟩
    fin_cases a <;> fin_cases b <;> simp [u, entries, U]
  by_contra! h
  have hz (i j) : (p i j).coeff 1 = 0 := h i j (f i j) (hf i j)
  apply hn
  rw [← map_one π, ← U_zero]
  apply Units.ext
  ext i j
  rw [← he, ← he]
  by_contra hh
  obtain ⟨t,ht⟩ := nonconstant_coeff hh
  have hm : (p i j).comp (Polynomial.C t + Polynomial.X) =
      ∑ k, Polynomial.C ((π (U t)).val i k) * p k j := by
    apply Polynomial.funext
    intro z
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      he, Polynomial.eval_finsetSum, Polynomial.eval_mul, U_add, map_mul]
    change ((π (U t)).val * (π (U z)).val) i j = _
    rw [Matrix.mul_apply]
  apply ht
  rw [hm, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, hz, mul_zero, Finset.sum_const_zero]

private def Read (π : SL₂ →* ComplexGL m) (f : SL₂ → ℂ) : Prop :=
  ∃ q : MvPolynomial (Fin m × Fin m) ℂ, ∀ x : SL₂,
    eval (fun k => (π x).val k.1 k.2) q = f x

namespace Read

variable {f g : SL₂ → ℂ}

private theorem const (a : ℂ) : Read π (fun _ => a) := ⟨C a, fun _ => eval_C _⟩

private theorem add (hf : Read π f) (hg : Read π g) : Read π (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,fun x => by rw [map_add,hp,hq]⟩

private theorem sub (hf : Read π f) (hg : Read π g) : Read π (fun x => f x - g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q,fun x => by rw [map_sub,hp,hq]⟩

private theorem mul (hf : Read π f) (hg : Read π g) : Read π (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun x => by rw [map_mul,hp,hq]⟩

private theorem sum {ι : Type} [Fintype ι] {F : ι → SL₂ → ℂ} (h : ∀ i, Read π (F i)) :
    Read π (fun x => ∑ i, F i x) := by
  choose p hp using h
  exact ⟨∑ i, p i, fun x => by simp only [map_sum, hp]⟩

private theorem congr (hf : Read π f) (h : ∀ x, f x = g x) : Read π g := funext h ▸ hf

private theorem translate (hf : Read π f) (a b : SL₂) : Read π (fun x => f (a*x*b)) := by
  obtain ⟨p,hp⟩ := hf
  let F : Fin m × Fin m → MvPolynomial (Fin m × Fin m) ℂ := fun ij =>
    ∑ k, (∑ l, C ((π a).val ij.1 l) * X (l,k)) * C ((π b).val k ij.2)
  refine ⟨bind₁ F p,fun x => ?_⟩
  dsimp only
  rw [eval_bind, ← hp, map_mul, map_mul]
  congr 2
  funext ij
  change _ = ((π a).val * (π x).val * (π b).val) ij.1 ij.2
  simp [F, Matrix.mul_apply]

private theorem entry (π : SL₂ →* ComplexGL m) (i j : Fin m) :
    Read π (fun x => (π x).val i j) := ⟨X (i,j), fun _ => eval_X _⟩

private theorem inv_entry (π : SL₂ →* ComplexGL m) (i j : Fin m) :
    Read π (fun x => ((π x)⁻¹).val i j) := poly_inverse π i j

end Read

private def N (x : SL₂) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(x 0 0 * x 1 0), (x 0 0)^2; -((x 1 0)^2), x 0 0 * x 1 0]

private theorem conjugate_upper (x : SL₂) (t : ℂ) (k : Fin 2 × Fin 2) :
    (line (N x) k).eval t = entries (x * U t * x⁻¹) k := by
  have he : x.val 0 0 * x.val 1 1 - x.val 0 1 * x.val 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact x.property
  rcases k with ⟨i,j⟩
  change _ = (x.val * (U t).val * (x⁻¹).val) i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  fin_cases i <;> fin_cases j <;> simp [line, U, N] <;> first | linear_combination -he | ring

private theorem speed_read (hπ : Regular π) (i j : Fin m) (p : MvPolynomial (Fin 2 × Fin 2) ℂ)
    (hp : ∀ x, eval (entries x) p = (π x).val i j) : Read π (fun x => Tangent.slope (N x) p) := by
  choose f hf using hπ
  let u (k l : Fin m) : Polynomial ℂ := aeval (line (N 1)) (f k l)
  have hu (k l : Fin m) (t : ℂ) : (u k l).eval t = (π (U t)).val k l := by
    unfold u
    rw [eval_path, funext (conjugate_upper 1 t), hf, one_mul, inv_one, mul_one]
  have he (x : SL₂) : aeval (line (N x)) p = ∑ l,
      (∑ k, Polynomial.C ((π x).val i k) * u k l) * Polynomial.C (((π x)⁻¹).val l j) := by
    apply Polynomial.funext
    intro t
    rw [eval_path, funext (conjugate_upper x t), hp, map_mul, map_mul, map_inv]
    change ((π x).val * (π (U t)).val * ((π x)⁻¹).val) i j = _
    simp only [Matrix.mul_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, hu]
  have h : Read π (fun x => ∑ l, (∑ k, (π x).val i k * (u k l).coeff 1) * ((π x)⁻¹).val l j) :=
    Read.sum (fun l => Read.mul (Read.sum (fun k =>
      (Read.entry π i k).mul (Read.const ((u k l).coeff 1)))) (Read.inv_entry π l j))
  apply h.congr
  intro x
  simp only [Tangent.slope, he, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul]

private theorem project (x : SL₂) (p : MvPolynomial (Fin 2 × Fin 2) ℂ) :
    4 * Tangent.slope (N (δ double * x)) p + Tangent.slope (N (δ double⁻¹ * x)) p -
      5 * Tangent.slope (N x) p = (45/4 * (x 0 0)^2) * Tangent.slope (N 1) p := by
  have ex (k : Fin 2 × Fin 2) :
      4 * N (δ double * x) k.1 k.2 + N (δ double⁻¹ * x) k.1 k.2 - 5 * N x k.1 k.2 =
        (45/4 * (x 0 0)^2) * N 1 k.1 k.2 := by
    have h (s : ℂˣ) (i : Fin 2) : (δ s * x) i 0 = (δ s).val i 0 * x 0 0 + (δ s).val i 1 * x 1 0 := by
      change ((δ s).val * x.val) i 0 = _
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    rcases k with ⟨i,j⟩
    simp only [N, h]
    fin_cases i <;> fin_cases j <;> norm_num [δ, double] <;> ring
  induction p using MvPolynomial.induction_on with
  | C r => simp [Tangent.slope]
  | add p q hp hq =>
    simp only [Tangent.slope, map_add, Polynomial.coeff_add] at hp hq ⊢
    linear_combination hp + hq
  | mul_X p k hp =>
    simp only [slope_mul, slope_X]
    let v : Fin 2 × Fin 2 → ℂ := fun ij => (1 : Matrix (Fin 2) (Fin 2) ℂ) ij.1 ij.2
    linear_combination eval v p * ex k + eval v (X k) * hp

private theorem square (hπ : Regular π) (hn : π (U 1) ≠ 1) : Read π (fun x => (x 0 0)^2) := by
  obtain ⟨i,j,p,hp,h⟩ := nonzero_speed hπ hn
  have hne : Tangent.slope (N 1) p ≠ 0 := by
    have he : line (N 1) = fun ij => Polynomial.C (entries 1 ij) +
        Polynomial.X * Polynomial.C (if ij = (0,1) then 1 else 0) := by
      funext ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> simp [line, N, entries]
    rw [Tangent.slope, he]; exact h
  have hs := speed_read hπ i j p hp
  have hl := ((Read.const 4).mul (hs.translate (δ double) 1)).add (hs.translate (δ double⁻¹) 1)
  apply ((hl.sub ((Read.const 5).mul hs)).mul (Read.const (4/45 * (Tangent.slope (N 1) p)⁻¹))).congr
  intro x
  rw [mul_one, mul_one, project]
  field_simp

private def swap : SL₂ := ⟨!![0,1;-1,0], by simp [Matrix.det_fin_two]⟩
private def lower : SL₂ := ⟨!![1,0;1,1], by simp [Matrix.det_fin_two]⟩

private theorem prod_entry (a b : SL₂) (i j : Fin 2) :
    (a*b) i j = a i 0 * b 0 j + a i 1 * b 1 j := by
  change (a.val * b.val) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem det_entry (x : SL₂) : x 0 0 * x 1 1 - x 0 1 * x 1 0 = 1 := by
  rw [← Matrix.det_fin_two]; exact x.property

private theorem quadratics (ha : Read π (fun x => (x 0 0)^2)) (i j : Fin 2 × Fin 2) :
    Read π (fun x => entries x i * entries x j) := by
  have hb : Read π (fun x => (x 0 1)^2) := by
    apply (ha.translate 1 swap).congr
    intro x; rw [one_mul,prod_entry]; simp [swap]
  have hc : Read π (fun x => (x 1 0)^2) := by
    apply (ha.translate swap 1).congr
    intro x; rw [mul_one,prod_entry]; simp [swap]
  have hd : Read π (fun x => (x 1 1)^2) := by
    apply (hb.translate swap 1).congr
    intro x; rw [mul_one,prod_entry]; simp [swap]
  have hab : Read π (fun x => x 0 0 * x 0 1) := by
    apply (Read.mul (Read.const (1/2)) (((ha.translate 1 lower).sub ha).sub hb)).congr
    intro x; rw [one_mul,prod_entry]; simp [lower]; ring
  have hac : Read π (fun x => x 0 0 * x 1 0) := by
    apply (Read.mul (Read.const (1/2)) (((ha.translate (U 1) 1).sub ha).sub hc)).congr
    intro x; rw [mul_one,prod_entry]; simp [U]; ring
  have hcd : Read π (fun x => x 1 0 * x 1 1) := by
    apply (hab.translate swap 1).congr
    intro x; rw [mul_one,prod_entry,prod_entry]; simp [swap]
  have hbd : Read π (fun x => x 0 1 * x 1 1) := by
    apply (hac.translate 1 swap).congr
    intro x; rw [one_mul,prod_entry,prod_entry]; simp [swap]
  have hbc : Read π (fun x => x 0 1 * x 1 0) := by
    apply (Read.mul (Read.const (1/2))
      ((((hab.translate (U 1) 1).sub hab).sub hcd).sub (Read.const 1))).congr
    intro x; rw [mul_one,prod_entry,prod_entry]; simp [U]
    linear_combination (det_entry x) / 2
  have had : Read π (fun x => x 0 0 * x 1 1) := by
    exact (hbc.add (Read.const 1)).congr fun x => by linear_combination -(det_entry x)
  have comm (i j : Fin 2 × Fin 2) (h : Read π (fun x => entries x j * entries x i)) :
      Read π (fun x => entries x i * entries x j) := h.congr (fun x => mul_comm _ _)
  rcases i with ⟨i₁,i₂⟩
  rcases j with ⟨j₁,j₂⟩
  simp only [sq] at ha hb hc hd
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    first | assumption | (apply comm; assumption)

private theorem parity (Q : (SL₂ → ℂ) → Prop) (hc : ∀ c, Q (fun _ => c))
    (ha : ∀ {f g}, Q f → Q g → Q (fun x => f x + g x))
    (hm : ∀ {f g}, Q f → Q g → Q (fun x => f x * g x))
    (hq : ∀ i j, Q (fun x => entries x i * entries x j))
    (p : MvPolynomial (Fin 2 × Fin 2) ℂ) :
    Q (fun x => eval (entries x) p + eval (entries (-x)) p) ∧
    ∀ i, Q (fun x => entries x i * (eval (entries x) p - eval (entries (-x)) p)) := by
  have e {f g} (hf : Q f) (h : ∀ x, f x = g x) : Q g := funext h ▸ hf
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C, sub_self, mul_zero]; exact ⟨hc _,fun _ => hc _⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨e (ha hp.1 hq.1) fun x => by ring,
      fun i => e (ha (hp.2 i) (hq.2 i)) fun x => by ring⟩
  | mul_X p j hp =>
    have hneg (x : SL₂) : entries (-x) j = -entries x j := by simp [entries]
    simp only [map_mul, eval_X, hneg]
    exact ⟨e (hp.2 j) fun x => by ring,
      fun i => e (hm (hq i j) hp.1) fun x => by ring⟩

private theorem linear (hπ : Regular π) (ha : Read π (fun x => (x 0 0)^2)) (h : π (-1) ≠ 1)
    (ij : Fin 2 × Fin 2) : Read π (fun x => entries x ij) := by
  have hs : ∃ i j, ((1 : Matrix (Fin m) (Fin m) ℂ) - (π (-1)).val) i j ≠ 0 := by
    by_contra! h₀
    apply h
    apply Units.ext
    exact (sub_eq_zero.mp (Matrix.ext h₀)).symm
  obtain ⟨i,j,hij⟩ := hs
  let c := ((1 : Matrix (Fin m) (Fin m) ℂ) - (π (-1)).val) i j
  have ho (k : Fin m) : Read π (fun x => entries x ij * ((π x).val i k - (π (-x)).val i k)) := by
    obtain ⟨p,hp⟩ := hπ i k
    have hp' := (parity (Read π) Read.const Read.add Read.mul (quadratics ha) p).2 ij
    simp only [hp] at hp'
    exact hp'
  have he : Read π (fun x => ∑ k, (entries x ij * ((π x).val i k - (π (-x)).val i k)) *
      ((π x)⁻¹).val k j) := Read.sum fun k => (ho k).mul (Read.inv_entry π k j)
  apply (he.mul (Read.const c⁻¹)).congr
  intro x
  have hmat : ((π x).val - (π (-x)).val) * ((π x)⁻¹).val = 1 - (π (-1)).val := by
    rw [Matrix.sub_mul, Units.mul_inv, ← Units.val_mul, ← map_inv, ← map_mul, neg_mul, mul_inv_cancel]
  have hsum : ∑ k, ((π x).val i k - (π (-x)).val i k) * ((π x)⁻¹).val k j = c := by
    simpa only [Matrix.mul_apply, Matrix.sub_apply, c] using congrArg (fun y => y i j) hmat
  simp only [mul_assoc, ← Finset.mul_sum, hsum]
  rw [mul_inv_cancel₀ (show c ≠ 0 from hij), mul_one]

private def quad (x : SL₂) : Fin 4 → ℂ :=
  ![x 0 0 ^ 2, x 1 1 ^ 2, x 0 0 * x 0 1, x 0 0 * x 1 0]

private def Cleared (f : SL₂ → ℂ) : Prop :=
  ∃ r : ℕ, ∃ p : MvPolynomial (Fin 4) ℂ, ∀ x, eval (quad x) p = (x 0 0 ^ 2) ^ r * f x

namespace Cleared

variable {f g : SL₂ → ℂ}

private theorem const (c : ℂ) : Cleared (fun _ => c) := ⟨0, C c, fun x => by simp⟩

private theorem extend {r s : ℕ} (p : MvPolynomial (Fin 4) ℂ)
    (hp : ∀ x, eval (quad x) p = (x 0 0 ^ 2) ^ r * f x) (hrs : r ≤ s) (x : SL₂) :
    eval (quad x) (X 0 ^ (s-r) * p) = (x 0 0 ^ 2) ^ s * f x := by
  rw [map_mul, map_pow, eval_X, hp, ← mul_assoc]
  change (x 0 0 ^ 2) ^ (s-r) * (x 0 0 ^ 2) ^ r * f x = _
  rw [← pow_add, Nat.sub_add_cancel hrs]

private theorem add (hf : Cleared f) (hg : Cleared g) : Cleared (fun x => f x + g x) := by
  obtain ⟨r,p,hp⟩ := hf
  obtain ⟨s,q,hq⟩ := hg
  refine ⟨r+s, X 0 ^ (r+s-r) * p + X 0 ^ (r+s-s) * q, fun x => ?_⟩
  rw [map_add, extend p hp (Nat.le_add_right _ _), extend q hq (Nat.le_add_left _ _), mul_add]

private theorem mul (hf : Cleared f) (hg : Cleared g) : Cleared (fun x => f x * g x) := by
  obtain ⟨r,p,hp⟩ := hf
  obtain ⟨s,q,hq⟩ := hg
  refine ⟨r+s,p*q,fun x => ?_⟩
  rw [map_mul,hp,hq,pow_add]; ring

private theorem quad_entry (i j : Fin 2 × Fin 2) :
    Cleared (fun x => entries x i * entries x j) := by
  have h (k : Fin 2 × Fin 2) : Cleared (fun x => x 0 0 * entries x k) := by
    rcases k with ⟨a,b⟩
    fin_cases a <;> fin_cases b
    · exact ⟨0,X 0,fun x => by simp [quad,entries,sq]⟩
    · exact ⟨0,X 2,fun x => by simp [quad,entries]⟩
    · exact ⟨0,X 3,fun x => by simp [quad,entries]⟩
    · refine ⟨1,X 0 + X 2 * X 3,fun x => ?_⟩
      simp [quad,entries]
      linear_combination -(x 0 0)^2 * det_entry x
  obtain ⟨r,p,hp⟩ := (h i).mul (h j)
  refine ⟨r+1,p,fun x => ?_⟩
  rw [hp,pow_succ]; ring

end Cleared

private theorem even_recover (hπ : Regular π) (h : π (-1) = 1) :
    ∃ r : ℕ, ∃ P : Fin m → Fin m → MvPolynomial (Fin 4) ℂ,
      ∀ x i j, eval (quad x) (P i j) = (x 0 0 ^ 2) ^ r * (π x).val i j := by
  have heven (x : SL₂) : π (-x) = π x := by
    rw [show -x = (-1 : SL₂) * x by simp, map_mul, h, one_mul]
  have hentry (i j : Fin m) : Cleared (fun x => (π x).val i j) := by
    obtain ⟨p,hp⟩ := hπ i j
    have he := (parity Cleared Cleared.const Cleared.add Cleared.mul Cleared.quad_entry p).1
    simp only [hp, heven] at he
    have he' := (Cleared.const (1/2)).mul he
    convert he' using 1
    funext x; ring
  unfold Cleared at hentry
  choose r P hp using hentry
  let R := Finset.univ.sup fun ij : Fin m × Fin m => r ij.1 ij.2
  refine ⟨R, fun i j => X 0 ^ (R-r i j) * P i j, fun x i j => ?_⟩
  have hr : r i j ≤ R := Finset.le_sup (f := fun ij : Fin m × Fin m => r ij.1 ij.2)
    (Finset.mem_univ (i,j))
  exact Cleared.extend (P i j) (hp i j) hr x

private def standard (x : SL₂) : Fin 4 → ℂ := ![x 0 0,x 1 1,x 0 1,x 1 0]

private theorem odd_recover (hπ : Regular π) :
    ∃ P : Fin m → Fin m → MvPolynomial (Fin 4) ℂ,
      ∀ x i j, eval (standard x) (P i j) = (π x).val i j := by
  let f : Fin 2 × Fin 2 → Fin 4 := fun ij => !![0,2;3,1] ij.1 ij.2
  have he (x : SL₂) : standard x ∘ f = entries x := by
    funext ⟨i,j⟩; fin_cases i <;> fin_cases j <;> rfl
  choose p hp using hπ
  exact ⟨fun i j => rename f (p i j), fun x i j => by rw [eval_rename, he, hp]⟩

private theorem neg_mem : M.quotient B (-1) = 1 ↔ (M.map (-1)).val ∈ Z := by
  conv => rhs; rw [← B.kernel]
  constructor
  · intro h
    exact ⟨_, show M.map (-1) ∈ B.proj.ker from Subtype.ext h, rfl⟩
  · rintro ⟨y,hy,he⟩
    have h : y = M.map (-1) := Subtype.ext he
    subst y
    exact congrArg Subtype.val (show B.proj (M.map (-1)) = 1 from hy)

private theorem obtain_block : ∃ R : RankOneBlock B.group,
    (∀ x, R.cover x = (B.proj (M.map x)).val) ∧ (R.e = 2 ↔ (M.map (-1)).val ∈ Z) := by
  let π := M.quotient B
  have hπ : Regular π := M.quotient_regular B
  have ha := square hπ (M.quotient_nonzero B)
  rw [← M.neg_mem B]
  by_cases hn : π (-1) = 1
  · have hread (k : Fin 4) : Read π (fun x => quad x k) := by
      fin_cases k
      · exact ha
      · change Read π (fun x => (x 1 1)^2)
        simp only [sq]
        exact quadratics ha (1,1) (1,1)
      · exact quadratics ha (0,0) (0,1)
      · exact quadratics ha (0,0) (1,0)
    unfold Read at hread
    choose read hr using hread
    obtain ⟨r,P,hP⟩ := even_recover hπ hn
    refine ⟨⟨π,M.quotient_image B,M.quotient_signs B,2,Or.inr rfl,read,?_,r,P,?_⟩,
      fun _ => rfl, ⟨fun _ => hn, fun _ => rfl⟩⟩
    · intro x
      exact (funext fun k => hr k x).trans (by simp [quad])
    · intro x i j
      simpa [quad] using hP x i j
  · have hread (k : Fin 4) : Read π (fun x => standard x k) := by
      fin_cases k
      · exact linear hπ ha hn (0,0)
      · exact linear hπ ha hn (1,1)
      · exact linear hπ ha hn (0,1)
      · exact linear hπ ha hn (1,0)
    unfold Read at hread
    choose read hr using hread
    obtain ⟨P,hP⟩ := odd_recover hπ
    refine ⟨⟨π,M.quotient_image B,M.quotient_signs B,1,Or.inl rfl,read,?_,0,P,?_⟩,
      fun _ => rfl, iff_of_false (by change (1 : ℕ) ≠ 2; decide) hn⟩
    · intro x
      exact (funext fun k => hr k x).trans (by simp [standard])
    · intro x i j
      simpa [standard] using hP x i j

end RankOneCover

theorem rankOneCover : RankOneCoverStatement := by
  intro n S Z M B
  exact M.obtain_block B

end Langlands.Stabilization.StandardModel
