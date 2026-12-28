import Langlands.Stabilization.StandardModel.ExponentialLift
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv

/-! # Tangent vectors of finite central quotients -/

noncomputable section
open scoped Classical Matrix.Norms.Operator
namespace Langlands.Stabilization.StandardModel.ExponentialQuotient

open Endoscopy.Parameter Coefficient TangentExp ExponentialLift SigmaRecursion

variable {n m : ℕ}

theorem unique (f : ℂ → ComplexGL n) (h0 : f 0 = 1)
    (hm : ∀ x y, f (x+y) = f x * f y) {V : Mat n}
    (hd : HasDerivAt (fun t => (f t).val) V 0) : f = curve V := by
  let g (t : ℂ) := (f t).val * (curve V (-t)).val
  have hg (x : ℂ) : HasDerivAt g 0 x := by
    have hx : HasDerivAt (fun t => (f t).val) V (-x + x) := by rwa [neg_add_cancel]
    have h := (hx.comp_const_add (-x) x).const_mul (f x).val
    simp only [← Units.val_mul,← hm,add_neg_cancel_left] at h
    have he := (hasDerivAt_exp_smul_const' V ((0 : ℂ) - x)).comp_const_sub 0 x
    simp only [zero_sub] at he
    have hp := h.fun_mul he
    rw [mul_assoc,mul_neg,add_neg_cancel] at hp
    exact hp
  have hc := is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt)
    (fun x => (hg x).deriv)
  funext x
  have he : f x * curve V (-x) = 1 := Units.ext ((hc x 0).trans (by simp [g,h0]))
  rw [curve_neg,mul_inv_eq_one] at he
  exact he

theorem deriv_entries {f : ℂ → Mat n} {V : Mat n}
    (h : ∀ i j, HasDerivAt (fun t => f t i j) (V i j) 0) :
    HasDerivAt f V 0 := by
  have hd : HasDerivAt (fun t i j => f t i j) (fun i j => V i j) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i)
  exact hd

variable {A : Subgroup (ComplexGL n)} {B : Subgroup (ComplexGL m)} {q : A →* B}
  {V : Mat n} {W : Mat m}

def Push (q : A →* B) (V : Mat n) (W : Mat m) : Prop :=
  ∀ i j (p : MvPolynomial (Bool × Fin n × Fin n) ℂ),
    (∀ x : A, MvPolynomial.eval (matrixCoords x.val) p = (q x).val.val i j) →
      first (matrixCoords (1 : ComplexGL n)) (fun b => if b.1 then vec V b.2 else -vec V b.2) p =
        W i j

private theorem velocity {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {f : 𝕜 → A} (h0 : f 0 = 1) (hi : ∀ t, f (-t) = (f t)⁻¹)
    (hd : HasDerivAt (fun t => (f t).val.val) V 0)
    (i j) (p : MvPolynomial (Bool × Fin n × Fin n) ℂ)
    (hp : ∀ x : A, MvPolynomial.eval (matrixCoords x.val) p = (q x).val.val i j) :
    HasDerivAt (fun t => (q (f t)).val.val i j)
      (first (matrixCoords (1 : ComplexGL n)) (fun b => if b.1 then vec V b.2 else -vec V b.2) p)
      0 := by
  let v := fun b : Bool × Fin n × Fin n => if b.1 then vec V b.2 else -vec V b.2
  have h (b) : HasDerivAt (fun t => matrixCoords (f t).val b) (v b) 0 := by
    rcases b with ⟨_|_,ij⟩
    · have ht : HasDerivAt (fun t => (f t).val.val) V ((0 : 𝕜) - 0) := by simpa using hd
      have he := ht.comp_const_sub 0 0
      simp only [zero_sub,hi,Subgroup.coe_inv] at he
      exact entry he ij
    · exact entry hd ij
  have he := eval_deriv p (f := fun t => matrixCoords (f t).val) h
  simp only [hp,h0,Subgroup.coe_one] at he
  exact he

structure Matches (q : A →* B) (V : Mat n) (W : Mat m) : Prop where
  source : Tangent A V
  target : Tangent B W
  maps : ∀ t, ∃ x : A, x.val = curve V t ∧ (q x).val = curve W t

theorem matches_of_push (ha : Algebraic A) (hq : CentralQuotient q)
    (hv : Tangent A V) (hp : Push q V W) : Matches q V W := by
  let f (t : ℂ) : A := ⟨_,curve_mem ha hv t⟩
  have h0 : f 0 = 1 := Subtype.ext (curve_zero _)
  have hi (t) : f (-t) = (f t)⁻¹ := Subtype.ext (curve_neg _ _)
  have hm (x y) : f (x+y) = f x * f y := Subtype.ext (curve_add _ _ _)
  have hd : HasDerivAt (fun t => (q (f t)).val.val) W 0 := by
    apply deriv_entries
    intro i j
    obtain ⟨p,h⟩ := hq.2.2 i j
    rw [← hp i j p h]
    exact velocity h0 hi (curve_deriv _) i j p h
  have hz : q (f 0) = 1 := by rw [h0,map_one]
  have he : (fun t => (q (f t)).val) = curve W :=
    unique _ (by rw [hz,Subgroup.coe_one]) (fun x y => by rw [hm,map_mul,Subgroup.coe_mul]) hd
  exact ⟨hv,tangent_of_deriv (f := fun t => q (f t)) hz hd,
    fun t => ⟨f t,rfl,congrFun he t⟩⟩

theorem forward (ha : Algebraic A) (hq : CentralQuotient q)
    (hv : Tangent A V) : ∃ Y, Matches q V Y := by
  let f (t : ℂ) : A := ⟨_,curve_mem ha hv t⟩
  have h0 : f 0 = 1 := Subtype.ext (curve_zero _)
  have hi (t) : f (-t) = (f t)⁻¹ := Subtype.ext (curve_neg _ _)
  let Y : Mat m := Matrix.of fun i j => deriv (fun t => (q (f t)).val.val i j) 0
  refine ⟨Y,matches_of_push ha hq hv ?_⟩
  intro i j p hp
  exact (velocity h0 hi (curve_deriv _) i j p hp).deriv.symm

theorem backward (ha : Eligible A) (hb : Eligible B) (hq : CentralQuotient q)
    (hw : Tangent B W) : ∃ X, Matches q X W := by
  obtain ⟨X,g,hx,h0,hi,hd,he⟩ := lift_deriv ha hb hq hw
  refine ⟨X,matches_of_push ha.1.1 hq hx ?_⟩
  intro i j p hp
  have h := velocity (q := q) h0 hi hd i j p hp
  simp_rw [he] at h
  have h' := entry (curve_deriv W) (i,j)
  rw [← Complex.ofReal_zero] at h'
  exact h.unique h'.comp_ofReal

theorem Matches.map (h : Matches q V W) (t : ℂ) (x : A) (hx : x.val = curve V t) :
    (q x).val = curve W t := by
  obtain ⟨y,hy,he⟩ := h.maps t
  rwa [show x = y from Subtype.ext (hx.trans hy.symm)]

theorem curve_inj {U : Mat n} (h : curve V = curve U) : V = U := by
  have hv := curve_deriv V
  rw [h] at hv
  exact hv.unique (curve_deriv U)

theorem Matches.injective [Finite q.ker] {U : Mat n} (h : Matches q V W)
    (h' : Matches q U W) : V = U := by
  choose f hf he using h.maps
  choose g hg he' using h'.maps
  have cf : Continuous f := continuous_induced_rng.mpr (by
    change Continuous (fun t => (f t).val)
    simp_rw [hf]; exact curve_continuous _)
  have cg : Continuous g := continuous_induced_rng.mpr (by
    change Continuous (fun t => (g t).val)
    simp_rw [hg]; exact curve_continuous _)
  have hfg : f = g := agree (q := q) cf cg (Subtype.ext (by rw [hf,hg,curve_zero,curve_zero]))
    (fun t => Subtype.ext ((he t).trans (he' t).symm))
  apply curve_inj
  funext t
  rw [← hf,← hg,hfg]

theorem Matches.single {Y : Mat m} (h : Matches q V W) (h' : Matches q V Y) : W = Y := by
  apply curve_inj
  funext t
  obtain ⟨x,hx,he⟩ := h.maps t
  exact he.symm.trans (h'.map t x hx)

private theorem conj_curve (a : ComplexGL n) (V : Mat n) (t : ℂ) :
    curve (a.val * V * a⁻¹.val) t = a * curve V t * a⁻¹ := by
  apply Units.ext
  simp only [curve_val,Units.val_mul]
  rw [← smul_mul_assoc,← mul_smul_comm]
  exact NormedSpace.exp_units_conj a (t • V)

theorem Matches.conjugate (ha : Algebraic A) (hb : Algebraic B)
    (h : Matches q V W) (a : A) :
    Matches q (a.val.val * V * a.val⁻¹.val)
      ((q a).val.val * W * (q a).val⁻¹.val) := by
  refine ⟨(tangent_iff ha).mpr ?_,(tangent_iff hb).mpr ?_,?_⟩
  · intro t
    rw [conj_curve]
    exact A.mul_mem (A.mul_mem a.property (curve_mem ha h.source t)) (A.inv_mem a.property)
  · intro t
    rw [conj_curve]
    exact B.mul_mem (B.mul_mem (q a).property (curve_mem hb h.target t))
      (B.inv_mem (q a).property)
  · intro t
    obtain ⟨x,hx,he⟩ := h.maps t
    refine ⟨a*x*a⁻¹,?_,?_⟩
    · rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,hx,conj_curve]
    · rw [map_mul,map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,he,conj_curve]

theorem Matches.scale (ha : Algebraic A) (hb : Algebraic B)
    (h : Matches q V W) (c : ℂ) : Matches q (c • V) (c • W) := by
  have hc {k : ℕ} (M : Mat k) (t : ℂ) : curve (c • M) t = curve M (t*c) :=
    Units.ext (by simp [mul_smul])
  refine ⟨(tangent_iff ha).mpr ?_,(tangent_iff hb).mpr ?_,?_⟩
  · intro t; rw [hc]; exact curve_mem ha h.source _
  · intro t; rw [hc]; exact curve_mem hb h.target _
  · intro t; simp_rw [hc]; exact h.maps _

theorem Matches.zero_iff (ha : Algebraic A) (hb : Algebraic B)
    [Finite q.ker] (h : Matches q V W) : V = 0 ↔ W = 0 := by
  have hz := h.scale ha hb 0
  rw [zero_smul,zero_smul] at hz
  constructor
  · rintro rfl
    exact h.single hz
  · rintro rfl
    exact h.injective hz

private theorem eigen (a : ComplexGL n) (V : Mat n) (c : ℂ) :
    a.val * V = c • (V * a.val) ↔ a.val * V * a⁻¹.val = c • V := by
  rw [← smul_mul_assoc]
  constructor
  · intro he
    rw [he,mul_assoc,Units.mul_inv,mul_one]
  · intro he
    rw [← he,mul_assoc,Units.inv_mul,mul_one]

theorem Matches.weight (ha : Algebraic A) (hb : Algebraic B) [Finite q.ker]
    (h : Matches q V W) (a : A) (c : ℂ) :
    a.val.val * V = c • (V * a.val.val) ↔
      (q a).val.val * W = c • (W * (q a).val.val) := by
  rw [eigen,eigen]
  have h1 := h.conjugate ha hb a
  have h2 := h.scale ha hb c
  constructor
  · intro he
    rw [he] at h1
    exact h1.single h2
  · intro he
    rw [he] at h1
    exact h1.injective h2

end Langlands.Stabilization.StandardModel.ExponentialQuotient
