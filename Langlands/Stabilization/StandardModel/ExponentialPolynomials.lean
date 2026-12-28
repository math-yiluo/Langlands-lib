import Langlands.Stabilization.StandardModel.ShiftPolynomials
import Mathlib.LinearAlgebra.DFinsupp

/-! # Interpolation of exponential polynomials on a group of frequencies -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.ExponentialPolynomials

open ShiftPolynomials

structure Logarithms (Γ : Subgroup ℂˣ) where
  log : Γ → ℂ
  mul : ∀ a b, log (a*b) = log a + log b
  exp : ∀ a, Complex.exp (log a) = a.val.val

variable {Γ : Subgroup ℂˣ} (L : Logarithms Γ)

def term (a : Γ) (p : Pol) (z : ℂ) := Complex.exp (z * L.log a) * p.eval z

def space : Submodule ℂ (ℂ → ℂ) :=
  Submodule.span ℂ (Set.range fun u : Γ × Pol => term L u.1 u.2)

theorem term_mem (a : Γ) (p : Pol) : term L a p ∈ space L :=
  Submodule.subset_span ⟨(a,p),rfl⟩

theorem const_mem (a : ℂ) : (fun _ => a) ∈ space L := by
  have h1 : L.log 1 = 0 := by
    have h := L.mul 1 1
    rw [one_mul] at h
    exact (add_eq_left.mp h.symm)
  rw [show (fun _ : ℂ => a) = term L 1 (Polynomial.C a) by ext; simp [term,h1]]
  exact term_mem _ _ _

theorem mul_mem {f g : ℂ → ℂ} (hf : f ∈ space L) (hg : g ∈ space L) :
    f * g ∈ space L := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨a,p⟩,rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨⟨b,q⟩,rfl⟩ := hg
      have he : term L a p * term L b q = term L (a*b) (p*q) := by
        ext z
        simp only [Pi.mul_apply,term,L.mul,mul_add,Complex.exp_add,Polynomial.eval_mul]
        ring
      rw [he]; exact term_mem _ _ _
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add u v _ _ hu hv => rw [mul_add]; exact Submodule.add_mem _ hu hv
    | smul c u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hu
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [add_mul]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hu

theorem continuous {f} (hf : f ∈ space L) : Continuous f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨a,p⟩,rfl⟩ := hf
    exact (Complex.continuous_exp.comp (continuous_id.mul continuous_const)).mul p.continuous
  | zero => exact continuous_const
  | add _ _ _ _ h h' => exact h.add h'
  | smul _ _ _ h => exact continuous_const.smul h

private theorem expand {f} (hf : f ∈ space L) :
    ∃ (p : Γ → Pol) (s : Finset Γ), ∀ t : Finset Γ, s ⊆ t → (∑ a ∈ t, term L a (p a)) = f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨a,p⟩,rfl⟩ := hf
    refine ⟨fun b => if b = a then p else 0,{a},fun t ht => ?_⟩
    rw [Finset.sum_eq_single_of_mem a (ht (Finset.mem_singleton_self a))]
    · simp
    · intro b _ hn
      ext z
      simp [term,hn]
  | zero =>
    refine ⟨0,∅,fun t _ => Finset.sum_eq_zero fun a _ => ?_⟩
    ext z
    simp [term]
  | add f g _ _ hf hg =>
    obtain ⟨p,s,hp⟩ := hf
    obtain ⟨q,r,hq⟩ := hg
    refine ⟨p+q,s ∪ r,fun t ht => ?_⟩
    rw [← hp t (Finset.subset_union_left.trans ht),← hq t (Finset.subset_union_right.trans ht),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ext z
    simp [term,mul_add]
  | smul c f _ hf =>
    obtain ⟨p,s,hp⟩ := hf
    refine ⟨fun a => Polynomial.C c * p a,s,fun t ht => ?_⟩
    rw [← hp t ht,Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ext z
    simp [term]
    ring

theorem term_nat (a : Γ) (p : Pol) (n : ℕ) : term L a p n = weighted a.val.val p n := by
  rw [term,Complex.exp_nat_mul,L.exp]
  rfl

theorem zero {f} (hf : f ∈ space L) (hz : ∀ n : ℕ, f n = 0) : f = 0 := by
  obtain ⟨p,s,he⟩ := expand L hf
  have h : (∑ a ∈ s, weighted a.val.val (p a)) = 0 := by
    ext n
    have h' := congrFun (he s le_rfl) (n : ℂ)
    simpa only [Finset.sum_apply,term_nat,hz,Pi.zero_apply] using h'
  have hi := shift.independent_maxGenEigenspace.comp
    (show Function.Injective (fun a : Γ => a.val.val) from Units.val_injective.comp Subtype.val_injective)
  have ha := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hi s
    (fun a => weighted a.val.val (p a)) (fun a _ => gen _ _) h
  rw [← he s le_rfl]
  refine Finset.sum_eq_zero fun a hmem => ?_
  have hp : p a = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ)) |>.mono ?_
    rintro _ ⟨n,rfl⟩
    have ht : a.val.val ^ n * (p a).eval (n : ℂ) = 0 := congrFun (ha a hmem) n
    exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ a.val.ne_zero)
  ext z
  simp [hp,term]

/-- Interpolate the matrix coefficients of powers using one compatible system of logarithms. -/
theorem interpolate {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (A : Module.End ℂ M) (hA : ∀ a, A.HasEigenvalue a → ∃ b : Γ, b.val.val = a)
    (l : M →ₗ[ℂ] ℂ) (v : M) :
    ∃ f ∈ space L, ∀ n : ℕ, f n = l ((A ^ n) v) := by
  let φ : M →ₗ[ℂ] Seq := LinearMap.pi (fun n => l.comp (A ^ n))
  have hφ : shift.comp φ = φ.comp A := by
    ext x n
    change l ((A ^ (n+1)) x) = l ((A ^ n) (A x))
    rw [pow_succ, Module.End.mul_apply]
  let S : Submodule ℂ M :=
    { carrier := {x | ∃ f ∈ space L, ∀ n : ℕ, f n = φ x n}
      zero_mem' := ⟨0, (space L).zero_mem, by simp⟩
      add_mem' := by
        rintro x y ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
        exact ⟨f+g, (space L).add_mem hf hg, fun n => by simp [ef,eg]⟩
      smul_mem' := by
        rintro c x ⟨f,hf,ef⟩
        exact ⟨c • f, (space L).smul_mem c hf, fun n => by simp [ef]⟩ }
  have htop : ⊤ ≤ S := by
    rw [← A.iSup_maxGenEigenspace_eq_top]
    apply iSup_le
    intro a x hx
    by_cases hx0 : x = 0
    · exact hx0 ▸ S.zero_mem
    have he : A.HasEigenvalue a := by
      rw [A.maxGenEigenspace_eq] at hx
      apply Module.End.hasEigenvalue_of_hasGenEigenvalue (k := A.maxGenEigenspaceIndex a)
      rw [Module.End.hasGenEigenvalue_iff]
      intro h
      rw [h] at hx
      exact hx0 (by simpa using hx)
    obtain ⟨b,rfl⟩ := hA a he
    obtain ⟨p,hp⟩ := of_gen b.val.ne_zero
      (Module.End.mapsTo_genEigenspace_of_comp φ hφ b.val.val ⊤ hx)
    exact ⟨term L b p, term_mem L b p, fun n => by rw [hp,term_nat]⟩
  exact htop (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ M))

end Langlands.Stabilization.StandardModel.ExponentialPolynomials
