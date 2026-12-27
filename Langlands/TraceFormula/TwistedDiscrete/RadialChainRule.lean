import Langlands.TraceFormula.TwistedDiscrete.RadialFamilyEquation

/-! # Differentiating a radial family along moving heights -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Polynomial
open Langlands.Analysis

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {J A : Type*} [Fintype J] {V : Submodule ℂ (A → ℂ)}
  {r : J → ℂ} {n : ℕ} {u : ℝ → V}

/-- Interpolation with smooth scalar weights, common to all evaluations. -/
theorem HasRadialFamily.exists_samples (h : HasRadialFamily r n u) :
    ∃ (S : Finset ℝ) (w : S → ℝ → ℂ), (∀ i, ContDiff ℝ 2 (w i)) ∧
      ∀ (t : ℝ) (g : A), (u t).val g = ∑ i : S, w i t * (u i.val).val g := by
  classical
  obtain ⟨S, read, hread⟩ := finiteExponentialPolynomialSamples (-r) n
    (fun _ _ he => h.1 (neg_injective he))
  let L (t : ℝ) : (S → ℂ) →ₗ[ℂ] ℂ :=
    ∑ j : J, ∑ k : Fin (n+1), (Complex.exp (-r j * t) * (t : ℂ) ^ k.val) •
      ((LinearMap.proj k : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ).comp ((LinearMap.proj j).comp read))
  refine ⟨S, fun i t => L t (fun a => if i = a then 1 else 0), ?_, ?_⟩
  · intro i
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have hC : ContDiff ℝ 2 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    fun_prop
  intro t g
  let v (i : S) := (u i.val).val g
  obtain ⟨p, hp, he⟩ := h.2 g
  have hv : v = fun i : S => ∑ j, (p j).eval (i.val : ℂ) * Complex.exp ((-r) j * i.val) := by
    funext i
    rw [show v i = (u i.val).val g by rfl, he, expPolynomial]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm (i.val : ℂ), mul_comm]
  have hl : (u t).val g = L t v := by
    rw [hv, he, expPolynomial]
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply,
      LinearMap.proj_apply, hread _ hp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (t : ℂ), eval_eq_sum_range' (Nat.lt_succ_of_le (hp j)), Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by simp only [Pi.neg_apply]; ring
  rw [hl, LinearMap.pi_apply_eq_sum_univ (L t) v]
  simp only [v, smul_eq_mul, mul_comm]

section Calculus

private theorem deriv_twice_sum {I : Type*} [Fintype I] (f : I → ℝ → ℂ)
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (x : ℝ) :
    deriv (deriv (fun a => ∑ i, f i a)) x = ∑ i, deriv (deriv (f i)) x := by
  have he : deriv (fun a => ∑ i, f i a) = fun a => ∑ i, deriv (f i) a := by
    funext a
    exact (HasDerivAt.fun_sum fun i _ => ((hf i).differentiable (by decide) a).hasDerivAt).deriv
  rw [he]
  exact (HasDerivAt.fun_sum fun i _ =>
    ((show ContDiff ℝ 1 (deriv (f i)) from (hf i).deriv').differentiable (by decide) x).hasDerivAt).deriv

private theorem deriv_twice_path {w v : ℝ → ℂ} {q : ℝ → ℝ}
    (hw : ContDiff ℝ 2 w) (hv : ContDiff ℝ 2 v) (hq : ContDiff ℝ 2 q)
    (hz : q 0 = 0) (t : ℝ) :
    deriv (deriv (fun s => w (t + q s) * v s)) 0 =
      w t * deriv (deriv v) 0 + deriv (deriv w) t * Complex.ofReal (deriv q 0)^2 * v 0 +
        deriv w t * (Complex.ofReal (deriv (deriv q) 0) * v 0 + 2 * Complex.ofReal (deriv q 0) * deriv v 0) := by
  have hw' : ContDiff ℝ 1 (deriv w) := hw.deriv'
  have hv' : ContDiff ℝ 1 (deriv v) := hv.deriv'
  have hq' : ContDiff ℝ 1 (deriv q) := hq.deriv'
  have h₁ (s : ℝ) := ((hq.differentiable (by decide) s).hasDerivAt).const_add t
  have h₂ (s : ℝ) := ((hw.differentiable (by decide) _).hasDerivAt.scomp s (h₁ s))
  have hd : deriv (fun s => w (t + q s) * v s) = fun s =>
      (Complex.ofReal (deriv q s) * deriv w (t + q s)) * v s + w (t + q s) * deriv v s := by
    funext s
    have hh := ((h₂ s).mul (hv.differentiable (by decide) s).hasDerivAt).deriv
    rw [Complex.real_smul] at hh
    exact hh
  have hh := ((((hq'.differentiable (by decide) 0).hasDerivAt.ofReal_comp).mul
    ((hw'.differentiable (by decide) _).hasDerivAt.scomp 0 (h₁ 0))).mul
    (hv.differentiable (by decide) 0).hasDerivAt).add
      ((h₂ 0).mul (hv'.differentiable (by decide) 0).hasDerivAt)
  rw [hd]
  refine hh.deriv.trans ?_
  simp only [Function.comp_apply, Pi.mul_apply, hz, add_zero, Complex.real_smul]
  ring

private theorem deriv_twice_const_mul {v : ℝ → ℂ} (hv : ContDiff ℝ 2 v) (c : ℂ) (t : ℝ) :
    deriv (deriv (fun y => c * v y)) t = c * deriv (deriv v) t := by
  have h : deriv (fun y => c * v y) = fun y => c * deriv v y := by
    funext y
    exact ((hv.differentiable (by decide) y).hasDerivAt.const_mul c).deriv
  rw [h]
  exact (((show ContDiff ℝ 1 (deriv v) from hv.deriv').differentiable (by decide) t).hasDerivAt.const_mul c).deriv

variable {I : Type*} [Fintype I] {q : I → ℝ → ℝ}

private theorem deriv_twice_paths {w : ℝ → ℂ} {v : I → ℝ → ℂ} {z : ℂ}
    (hw : ContDiff ℝ 2 w) (hv : ∀ i, ContDiff ℝ 2 (v i)) (hvz : ∀ i, v i 0 = z)
    (hq : ∀ i, ContDiff ℝ 2 (q i)) (hz : ∀ i, q i 0 = 0)
    (hn : ∑ i, deriv (q i) 0 ^ 2 = 1)
    (hc : ∑ i, (Complex.ofReal (deriv (deriv (q i)) 0) * z +
      2 * Complex.ofReal (deriv (q i) 0) * deriv (v i) 0) = 0) (t : ℝ) :
    ∑ i, deriv (deriv (fun s => w (t + q i s) * v i s)) 0 =
      (∑ i, deriv (deriv (fun s => w t * v i s)) 0) + deriv (deriv (fun a => w a * z)) t := by
  have hn' : ∑ i, Complex.ofReal (deriv (q i) 0) ^ 2 = 1 := by exact_mod_cast hn
  have hz' : (fun a => w a * z) = fun a => z * w a := by funext; exact mul_comm _ _
  simp_rw [fun i => deriv_twice_path hw (hv i) (hq i) (hz i), hvz,
    fun i => deriv_twice_const_mul (hv i) (w t) 0]
  rw [hz', deriv_twice_const_mul hw, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum (a := deriv w t), hc, mul_zero, add_zero, ← Finset.sum_mul,
    ← Finset.mul_sum (a := deriv (deriv w) t),
    hn', mul_one, mul_comm _ z]

/-- Cancellation of the drift of the moving coordinate against the mixed
term from the fixed-height function at the common base point. -/
def RadialPathBalance (q : I → ℝ → ℝ) (γ : I → ℝ → A) (g : A) (f : A → ℂ) : Prop :=
  ∑ i, (Complex.ofReal (deriv (deriv (q i)) 0) * f g +
    2 * Complex.ofReal (deriv (q i) 0) * deriv (fun s => f (γ i s)) 0) = 0

theorem RadialPathBalance.of_gradient {γ : I → ℝ → A} {g : A} {f : A → ℂ} {ρ : ℝ}
    (hd : ∑ i, deriv (deriv (q i)) 0 = -2 * ρ)
    (hg : ∑ i, Complex.ofReal (deriv (q i) 0) * deriv (fun s => f (γ i s)) 0 = ρ * f g) :
    RadialPathBalance q γ g f := by
  unfold RadialPathBalance
  simp only [mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Complex.ofReal_sum, hd, hg, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring

/-- The sum of second derivatives at a moving height decomposes into the
sum at fixed height and the radial second derivative. The first-order terms
cancel by the last hypothesis on the height increments and the sections. -/
theorem HasRadialFamily.deriv_twice_paths (h : HasRadialFamily r n u)
    {g : A} {γ : I → ℝ → A} (hγ : ∀ i, γ i 0 = g)
    (hu : ∀ (a : ℝ) (i : I), ContDiff ℝ 2 (fun s => (u a).val (γ i s)))
    (hq : ∀ i, ContDiff ℝ 2 (q i)) (hz : ∀ i, q i 0 = 0)
    (hn : ∑ i, deriv (q i) 0 ^ 2 = 1)
    (hc : ∀ a, RadialPathBalance q γ g (u a).val)
    (t : ℝ) :
    ∑ i, deriv (deriv (fun s => (u (t + q i s)).val (γ i s))) 0 =
      (∑ i, deriv (deriv (fun s => (u t).val (γ i s))) 0) +
        deriv (deriv (fun a => (u a).val g)) t := by
  obtain ⟨S, w, hw, he⟩ := h.exists_samples
  have hm (i : I) (j : S) : ContDiff ℝ 2 (fun s => w j (t + q i s) * (u j.val).val (γ i s)) :=
    ((hw j).comp (contDiff_const.add (hq i))).mul (hu j.val i)
  have hf (i : I) (j : S) : ContDiff ℝ 2 (fun s => w j t * (u j.val).val (γ i s)) :=
    contDiff_const.mul (hu j.val i)
  have hb (j : S) : ContDiff ℝ 2 (fun a => w j a * (u j.val).val g) :=
    (hw j).mul contDiff_const
  conv_lhs => arg 2; ext i; arg 1; arg 1; ext s; rw [he]
  conv_rhs => lhs; arg 2; ext i; arg 1; arg 1; ext s; rw [he]
  conv_rhs => rhs; arg 1; arg 1; ext a; rw [he]
  simp_rw [fun i => deriv_twice_sum _ (hm i), fun i => deriv_twice_sum _ (hf i),
    deriv_twice_sum _ hb]
  rw [Finset.sum_comm, Finset.sum_comm
    (f := fun (i : I) (j : S) => deriv (deriv (fun s => w j t * (u j.val).val (γ i s))) 0),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => NormalizedDiscrete.deriv_twice_paths (hw j)
    (hu j.val) (fun i => by rw [hγ]) hq hz hn (hc j.val) t

end Calculus

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
