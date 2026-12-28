import Langlands.Stabilization.StandardModel.SigmaStatement
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Order

/-! # Exponential curves and the polynomial tangent condition -/

noncomputable section
open scoped Classical Matrix.Norms.Operator Topology
namespace Langlands.Stabilization.StandardModel.TangentExp

open Endoscopy.Parameter Coefficient MvPolynomial NormedSpace

variable {ι : Type} {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Pol (n : ℕ) := MvPolynomial (Fin n × Fin n) ℂ

def vec (M : Mat n) (ij : Fin n × Fin n) := M ij.1 ij.2

def first (a v : ι → ℂ) (p : MvPolynomial ι ℂ) : ℂ :=
  (aeval (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) p).coeff 1

private theorem constant (a v : ι → ℂ) (p : MvPolynomial ι ℂ) :
    (aeval (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) p).eval 0 =
      eval a p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add,Polynomial.eval_add,hp,hq]
  | mul_X p i hp => rw [map_mul,Polynomial.eval_mul,hp]; simp

private theorem first_mul (a v : ι → ℂ) (p q : MvPolynomial ι ℂ) :
    first a v (p * q) = first a v p * eval a q + eval a p * first a v q := by
  have hd (r : Polynomial ℂ) : r.coeff 1 = r.derivative.eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative]
    simp
  simp only [first,hd,map_mul,Polynomial.derivative_mul,Polynomial.eval_add,
    Polynomial.eval_mul,constant]

theorem first_add (a v w : ι → ℂ) (p : MvPolynomial ι ℂ) :
    first a (v+w) p = first a v p + first a w p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [first]
  | add p q hp hq =>
    have h (u) : first a u (p+q) = first a u p + first a u q := by simp [first]
    rw [h,h,h,hp,hq]
    abel
  | mul_X p i hp =>
    have h (u) : first a u (X i) = u i := by simp [first]
    rw [first_mul,first_mul,first_mul,hp,h,h,h,Pi.add_apply]
    ring

theorem eval_deriv {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (p : MvPolynomial ι ℂ) {f : 𝕜 → ι → ℂ} {v : ι → ℂ} {t : 𝕜}
    (hf : ∀ i, HasDerivAt (fun u => f u i) (v i) t) :
    HasDerivAt (fun u => eval (f u) p) (first (f t) v p) t := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa [first] using hasDerivAt_const t r
  | add p q hp hq => simpa [first] using hp.fun_add hq
  | mul_X p i hp =>
    rw [first_mul]
    have hi : first (f t) v (X i) = v i := by
      simp [first]
    simpa only [hi,map_mul,eval_X] using hp.fun_mul (hf i)

theorem entry {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {f : 𝕜 → Mat n} {M : Mat n} {t : 𝕜} (h : HasDerivAt f M t)
    (ij : Fin n × Fin n) : HasDerivAt (fun u => vec (f u) ij) (vec M ij) t := by
  let L := (Matrix.entryLinearMap ℂ ℂ ij.1 ij.2).toContinuousLinearMap.restrictScalars 𝕜
  exact L.hasFDerivAt.comp_hasDerivAt t h

theorem differential (V : Mat n) (p : Pol n) :
    ∃ q : Pol n, ∀ M : Mat n, eval (vec M) q = first (vec M) (vec (M * V)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨0,fun _ => by simp [first]⟩
  | add p q hp hq =>
    obtain ⟨p',hp'⟩ := hp
    obtain ⟨q',hq'⟩ := hq
    exact ⟨p' + q',fun M => by rw [map_add,hp',hq']; simp [first]⟩
  | mul_X p ij hp =>
    obtain ⟨p',hp'⟩ := hp
    refine ⟨p' * X ij + p * ∑ k, X (ij.1,k) * C (V k ij.2),fun M => ?_⟩
    rw [map_add,map_mul,hp',first_mul]
    congr 1
    rw [map_mul]
    congr 1
    simp [first,vec,Matrix.mul_apply]

theorem translate (M : Mat n) (p : Pol n) :
    ∃ q : Pol n, ∀ N : Mat n, eval (vec N) q = eval (vec (M * N)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨C r,fun _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨p',hp'⟩ := hp
    obtain ⟨q',hq'⟩ := hq
    exact ⟨p' + q',fun M => by rw [map_add,hp',hq',map_add]⟩
  | mul_X p ij hp =>
    obtain ⟨p',hp'⟩ := hp
    refine ⟨p' * ∑ k, C (M ij.1 k) * X (k,ij.2),fun N => ?_⟩
    rw [map_mul,hp']
    simp [vec,Matrix.mul_apply]

variable {G : Subgroup (ComplexGL n)} {V : Mat n}

private theorem translated (hv : Tangent G V) {p : Pol n}
    (hp : ∀ g ∈ G, eval (vec g.val) p = 0) (g : ComplexGL n) (hg : g ∈ G) :
    first (vec g.val) (vec (g.val * V)) p = 0 := by
  obtain ⟨q,hq⟩ := translate g.val p
  have hz : first (vec 1) (vec V) q = 0 :=
    hv q fun y hy => (hq y.val).trans (hp (g * y) (G.mul_mem hg hy))
  let F := fun t : ℂ => exp (t • V)
  have h0 : F 0 = 1 := by simp [F]
  have hd : HasDerivAt F V 0 := by
    have hd' := hasDerivAt_exp_smul_const V (0 : ℂ)
    rw [zero_smul,exp_zero,one_mul] at hd'
    exact hd'
  have h := eval_deriv q (f := fun u => vec (F u)) (entry hd)
  have h' := eval_deriv p (f := fun u => vec (g.val * F u)) (entry (hd.const_mul g.val))
  simp only [hq,h0,mul_one,hz] at h h'
  exact h'.unique h

def Stable (S : Set (ComplexGL n)) (V : Mat n) : Prop :=
  ∀ p : Pol n, (∀ g ∈ S, eval (vec g.val) p = 0) →
    ∀ g ∈ S, first (vec g.val) (vec (g.val * V)) p = 0

private theorem vanish {S : Set (ComplexGL n)} (h1 : 1 ∈ S) (hv : Stable S V)
    (k : ℕ) (p : Pol n) (hp : ∀ g ∈ S, eval (vec g.val) p = 0) :
    iteratedDeriv k (fun t : ℂ => eval (vec (exp (t • V))) p) 0 = 0 := by
  induction k generalizing p with
  | zero => simpa using hp 1 h1
  | succ k ih =>
    obtain ⟨q,hq⟩ := differential V p
    have hd : deriv (fun t : ℂ => eval (vec (exp (t • V))) p) =
        fun t : ℂ => eval (vec (exp (t • V))) q := by
      funext t
      rw [hq]
      exact (eval_deriv p (f := fun u => vec (exp (u • V)))
        (entry (hasDerivAt_exp_smul_const V t))).deriv
    rw [iteratedDeriv_succ',hd]
    exact ih q fun g hg => (hq g.val).trans (hv p hp g hg)

def curve (V : Mat n) (t : ℂ) : ComplexGL n := (isUnit_exp (t • V)).unit

@[simp] theorem curve_val (V : Mat n) (t : ℂ) : (curve V t).val = exp (t • V) := rfl

@[simp] theorem curve_zero (V : Mat n) : curve V 0 = 1 := Units.ext (by simp)

theorem Stable.zero {S : Set (ComplexGL n)} (hv : Stable S V) (h1 : 1 ∈ S)
    {p : Pol n} (hp : ∀ g ∈ S, eval (vec g.val) p = 0) (z : ℂ) :
    eval (vec (curve V z).val) p = 0 := by
  let f := fun t : ℂ => eval (vec (exp (t • V))) p
  have hf : Differentiable ℂ f := fun t =>
    (eval_deriv p (f := fun u => vec (exp (u • V)))
      (entry (hasDerivAt_exp_smul_const V t))).differentiableAt
  have h : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have ho : analyticOrderAt f 0 = ⊤ := by
    rw [ENat.eq_top_iff_forall_ge]
    intro k
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (h 0 (Set.mem_univ _))]
    exact fun i _ => vanish h1 hv i p hp
  have he : f = fun _ => 0 :=
    h.eq_of_eventuallyEq analyticOnNhd_const (analyticOrderAt_eq_top.mp ho)
  exact congrFun he z

theorem curve_mem (ha : Algebraic G) (hv : Tangent G V) (z : ℂ) : curve V z ∈ G := by
  have h : Stable (G : Set _) V := fun _ hp => translated hv hp
  exact ha _ fun _ hp => h.zero G.one_mem hp z

theorem curve_add (V : Mat n) (a b : ℂ) : curve V (a+b) = curve V a * curve V b := by
  apply Units.ext
  simp only [curve_val,Units.val_mul,add_smul]
  exact exp_add_of_commute (((Commute.refl V).smul_left a).smul_right b)

theorem curve_neg (V : Mat n) (a : ℂ) : curve V (-a) = (curve V a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← curve_add,add_neg_cancel,curve_zero]

theorem curve_deriv (V : Mat n) : HasDerivAt (fun t : ℂ => (curve V t).val) V 0 := by
  have h := hasDerivAt_exp_smul_const V (0 : ℂ)
  rw [zero_smul,exp_zero,one_mul] at h
  exact h

theorem curve_continuous (V : Mat n) : Continuous (curve V) := by
  have h : Continuous (fun t => (curve V t).val) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const V t).continuousAt
  apply Units.continuous_iff.mpr
  exact ⟨h,by simp_rw [← curve_neg]; exact h.comp continuous_neg⟩

theorem tangent_of_deriv {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {f : 𝕜 → G} (h1 : f 0 = 1)
    (hd : HasDerivAt (fun t => (f t).val.val) V 0) : Tangent G V := by
  intro p hp
  have h := eval_deriv p (f := fun u => vec (f u).val.val) (entry hd)
  have he : (fun u => eval (vec (f u).val.val) p) = fun _ => 0 :=
    funext fun u => hp _ (f u).property
  rw [he,h1,Subgroup.coe_one,Units.val_one] at h
  exact h.unique (hasDerivAt_const _ _)

theorem tangent_iff (ha : Algebraic G) :
    Tangent G V ↔ ∀ z, curve V z ∈ G := by
  refine ⟨curve_mem ha,fun h => ?_⟩
  let f (z : ℂ) : G := ⟨_,h z⟩
  exact tangent_of_deriv (f := f) (Subtype.ext (curve_zero V)) (curve_deriv V)

end Langlands.Stabilization.StandardModel.TangentExp
