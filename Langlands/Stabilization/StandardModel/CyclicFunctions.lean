import Langlands.Stabilization.StandardModel.CyclicCoordinates

/-! # Laurent polynomials with an additive parameter -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.CyclicCoordinates

open LaurentImage WeylCoordinates ShiftPolynomials

abbrev Domain (d : ℕ) := Points d × Multiplicative ℂ

variable {d : ℕ} {Γ : Subgroup ℂˣ}

def term (a : Lattice d) (p : Pol) (x : Domain d) := torusCharacter a x.1 * p.eval x.2.toAdd

def regular (d : ℕ) : Submodule ℂ (Domain d → ℂ) :=
  Submodule.span ℂ (Set.range fun u : Lattice d × Pol => term u.1 u.2)

theorem term_mem (a : Lattice d) (p : Pol) : term a p ∈ regular d :=
  Submodule.subset_span ⟨(a,p),rfl⟩

theorem const_mem (c : ℂ) : (fun _ => c) ∈ regular d := by
  rw [show (fun _ : Domain d => c) = term 0 (Polynomial.C c) by
    ext; simp [term,torusCharacter]]
  exact term_mem _ _

theorem mul_mem {f g} (hf : f ∈ regular d) (hg : g ∈ regular d) : f * g ∈ regular d := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨a,p⟩,rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨⟨b,q⟩,rfl⟩ := hg
      have he : term a p * term b q = term (a+b) (p*q) := by
        funext x
        simp only [Pi.mul_apply,term,character_add,Polynomial.eval_mul]
        ring
      rw [he]
      exact term_mem _ _
    | zero => simp
    | add _ _ _ _ h k => rw [mul_add]; exact (regular d).add_mem h k
    | smul c _ _ h => rw [mul_smul_comm]; exact (regular d).smul_mem c h
  | zero => simp
  | add _ _ _ _ h k => rw [add_mul]; exact (regular d).add_mem h k
  | smul c _ _ h => rw [smul_mul_assoc]; exact (regular d).smul_mem c h

theorem translated {f} (hf : f ∈ regular d) (y : Domain d) :
    (fun x => f (x*y)) ∈ regular d := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨a,p⟩,rfl⟩ := hf
    have he : (fun x => term a p (x*y)) =
        torusCharacter a y.1 • term a (p.comp (Polynomial.X + Polynomial.C y.2.toAdd)) := by
      funext x
      simp [term,Polynomial.eval_comp,torusCharacter,mul_zpow,Finset.prod_mul_distrib]
      ring
    rw [he]
    exact (regular d).smul_mem _ (term_mem _ _)
  | zero => exact (regular d).zero_mem
  | add _ _ _ _ h k => exact (regular d).add_mem h k
  | smul c _ _ h => exact (regular d).smul_mem c h

theorem torus {f} (hf : f ∈ regular d) :
    (fun z => f (z,1)) ∈ functions d := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨a,p⟩,rfl⟩ := hf
    have he : (fun z => term a p (z,1)) = p.eval 0 • torusCharacter a := by
      funext z
      simp [term,mul_comm]
    rw [he]
    exact (functions d).smul_mem _ (Submodule.subset_span ⟨a,rfl⟩)
  | zero => exact (functions d).zero_mem
  | add _ _ _ _ h k => exact (functions d).add_mem h k
  | smul c _ _ h => exact (functions d).smul_mem c h

theorem line {f} (hf : f ∈ regular d) :
    ∃ p : Pol, ∀ z : ℂ, f (1,Multiplicative.ofAdd z) = p.eval z := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨a,p⟩,rfl⟩ := hf
    exact ⟨p, by simp [term,torusCharacter]⟩
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := k
    exact ⟨p+q,by simp [hp,hq]⟩
  | smul c _ _ h =>
    obtain ⟨p,hp⟩ := h
    exact ⟨Polynomial.C c * p,by simp [hp]⟩

variable (D : Chart Γ)

def generator : Domain D.d := (D.point, Multiplicative.ofAdd 1)

theorem term_pow (a : Lattice D.d) (p : Pol) (n : ℕ) :
    term a p (generator D ^ n) = weighted (torusCharacter a D.point) p n := by
  let χ : Points D.d →* ℂ :=
    { toFun := torusCharacter a
      map_one' := by simp [torusCharacter]
      map_mul' := by intros; simp [torusCharacter,mul_zpow,Finset.prod_mul_distrib] }
  have he : torusCharacter a (D.point ^ n) = torusCharacter a D.point ^ n := map_pow χ _ _
  simp [term, generator, weighted, he]

theorem lift {L : ExponentialPolynomials.Logarithms Γ} {f : ℂ → ℂ}
    (hf : f ∈ ExponentialPolynomials.space L) :
    ∃ g ∈ regular D.d, ∀ n : ℕ, g (generator D ^ n) = f n := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨a,p⟩,rfl⟩ := hf
    obtain ⟨b,hb⟩ := D.realizes a
    exact ⟨term b p,term_mem _ _,fun n => by
      rw [term_pow,hb]
      exact (ExponentialPolynomials.term_nat L a p n).symm⟩
  | zero => exact ⟨0,(regular _).zero_mem,fun _ => rfl⟩
  | add _ _ _ _ h k =>
    obtain ⟨g,hg,eg⟩ := h
    obtain ⟨j,hj,ej⟩ := k
    exact ⟨g+j,(regular _).add_mem hg hj,by simp [eg,ej]⟩
  | smul c _ _ h =>
    obtain ⟨g,hg,eg⟩ := h
    exact ⟨c • g,(regular _).smul_mem _ hg,by simp [eg]⟩

theorem expand {f} (hf : f ∈ regular d) :
    ∃ (s : Finset (Lattice d)) (p : Lattice d → Pol), (∑ a ∈ s, term a (p a)) = f := by
  obtain ⟨u,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  let s := u.support.image Prod.fst
  let p (a : Lattice d) := ∑ b ∈ u.support, if b.1 = a then Polynomial.C (u b) * b.2 else 0
  refine ⟨s,p,?_⟩
  funext x
  simp only [Finsupp.sum,Finset.sum_apply,term,p,Polynomial.eval_finsetSum,Finset.mul_sum,
    Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.sum_eq_single_of_mem b.1 (show b.1 ∈ s from Finset.mem_image_of_mem _ hb)]
  · simp
    ring
  · intro a _ ha
    simp [Ne.symm ha]

theorem zero {f} (hf : f ∈ regular D.d) (hz : ∀ k : ℕ, f (generator D ^ k) = 0) : f = 0 := by
  obtain ⟨s,p,he⟩ := expand hf
  have hw : (∑ a ∈ s, weighted (torusCharacter a D.point) (p a)) = 0 := by
    funext k
    have h := congrFun he (generator D ^ k)
    simpa only [Finset.sum_apply,term_pow,hz,Pi.zero_apply] using h
  have hi := shift.independent_maxGenEigenspace.comp D.inj
  have h := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hi s
    (fun a => weighted (torusCharacter a D.point) (p a)) (fun _ _ => gen _ _) hw
  rw [← he]
  refine Finset.sum_eq_zero fun a ha => ?_
  have hn : torusCharacter a D.point ≠ 0 := by
    rw [← TorusLattice.evaluate_val]
    exact Units.ne_zero _
  have hp : p a = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ)) |>.mono ?_
    rintro _ ⟨k,rfl⟩
    exact (mul_eq_zero.mp (show torusCharacter a D.point ^ k * (p a).eval (k : ℂ) = 0
      from congrFun (h a ha) k)).resolve_left (pow_ne_zero _ hn)
  funext x
  simp [term,hp]

theorem ext {f g} (hf : f ∈ regular D.d) (hg : g ∈ regular D.d)
    (h : ∀ k : ℕ, f (generator D ^ k) = g (generator D ^ k)) : f = g :=
  sub_eq_zero.mp (zero D ((regular _).sub_mem hf hg) fun k => sub_eq_zero.mpr (h k))

end Langlands.Stabilization.StandardModel.CyclicCoordinates
