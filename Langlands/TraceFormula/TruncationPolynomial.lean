import Langlands.Global.AdelicExponentPolynomials

/-! # Recovering a truncation polynomial from its values in the positive chamber -/

noncomputable section

open Filter

namespace Langlands.TraceFormula.Truncation

open Global

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

/-- The initial value of a polynomial sequence from the next `d + 1` samples.
Sample zero is taken one step after the point to be recovered. -/
def extrapolate : ℕ → (ℕ → ℂ) → ℂ
  | 0, s => s 0
  | d + 1, s => s 0 - extrapolate d (fun k => s (k + 1) - s k)

theorem extrapolate_eq {d : ℕ} {p : E → ℂ} (hp : p ∈ polynomialFunctions E d)
    (x h : E) (s : ℕ → ℂ) (hs : ∀ k ≤ d, s k = p (x + (k + 1) • h)) :
    extrapolate d s = p x := by
  induction d generalizing p s with
  | zero =>
    have he := congrFun (polynomialDifference_eq_zero_of_mem_degree_zero h hp) x
    simpa only [extrapolate, hs 0 le_rfl, zero_add, one_smul] using
      (show p (x + h) = p x from sub_eq_zero.mp he)
  | succ d ih =>
    have he : ∀ k ≤ d, s (k + 1) - s k =
        polynomialDifference h p (x + (k + 1) • h) := by
      intro k hk
      rw [hs (k + 1) (Nat.succ_le_succ hk), hs k (Nat.le_succ_of_le hk),
        polynomialDifference_apply, add_smul, one_smul, add_assoc]
    rw [extrapolate, ih (polynomialDifference_mem h hp) _ he, polynomialDifference_apply,
      hs 0 (Nat.zero_le _), zero_add, one_smul, sub_sub_cancel]

/-- Linear inequalities bounding a truncation parameter, with a common strictly
positive direction. The empty simple system is allowed. -/
structure Chamber (E ι : Type*) [AddCommGroup E] [Module ℝ E] where
  root : ι → E →ₗ[ℝ] ℝ
  finite : Finite ι
  direction : E
  positive : ∀ a, 0 < root a direction

namespace Chamber

variable (C : Chamber E ι)

def Deep (c : ℝ) (x : E) : Prop := ∀ a, c ≤ C.root a x

theorem Deep.mono {C : Chamber E ι} {c b : ℝ} {x : E} (hx : C.Deep c x) (h : b ≤ c) :
    C.Deep b x := fun a => h.trans (hx a)

/-- The step depends only on the chamber, threshold and desired evaluation point. -/
theorem exists_step (c : ℝ) (x : E) :
    ∃ h : E, ∀ k : ℕ, C.Deep c (x + (k + 1) • h) := by
  let := C.finite
  have hev : ∀ᶠ t : ℝ in atTop, ∀ a, (c - C.root a x) / C.root a C.direction ≤ t :=
    eventually_all.mpr fun a => eventually_ge_atTop _
  obtain ⟨t, ht, hpos⟩ := (hev.and (eventually_ge_atTop 0)).exists
  refine ⟨t • C.direction, fun k a => ?_⟩
  rw [map_add, add_smul, one_smul, map_add, map_nsmul, map_smul, smul_eq_mul]
  have h := (div_le_iff₀ (C.positive a)).mp (ht a)
  exact sub_le_iff_le_add'.mp (h.trans (le_add_of_nonneg_left
    (nsmul_nonneg (mul_nonneg hpos (C.positive a).le) _)))

/-- `p` continues `J` from sufficiently regular parameters, with the indicated
degree bound. No assumption is made on `J` at smaller parameters. -/
def Continues (d : ℕ) (J p : E → ℂ) : Prop :=
  p ∈ polynomialFunctions E d ∧ ∃ c : ℝ, ∀ x, C.Deep c x → J x = p x

/-- Extract the polynomial if one exists, with zero as a default off the domain. -/
def polynomial (d : ℕ) (J : E → ℂ) : E → ℂ := by
  classical
  exact if h : ∃ p, C.Continues d J p then h.choose else 0

variable {C} {d : ℕ} {J K p q : E → ℂ}

theorem Continues.unique (hp : C.Continues d J p) (hq : C.Continues d J q) : p = q := by
  obtain ⟨hp, b, hb⟩ := hp
  obtain ⟨hq, c, hc⟩ := hq
  funext x
  obtain ⟨h, hh⟩ := C.exists_step (max b c) x
  let s := fun k : ℕ => J (x + (k + 1) • h)
  exact (extrapolate_eq hp x h s fun k _ => hb _ ((hh k).mono (le_max_left _ _))).symm.trans
    (extrapolate_eq hq x h s fun k _ => hc _ ((hh k).mono (le_max_right _ _)))

theorem Continues.polynomial_eq (hp : C.Continues d J p) : C.polynomial d J = p := by
  have h : ∃ q, C.Continues d J q := ⟨p, hp⟩
  rw [polynomial, dite_eq_left h]
  exact Continues.unique h.choose_spec hp

theorem Continues.congr (hp : C.Continues d J p)
    (he : ∃ c : ℝ, ∀ x, C.Deep c x → J x = K x) : C.Continues d K p := by
  obtain ⟨hm, c, hc⟩ := hp
  obtain ⟨b, hb⟩ := he
  exact ⟨hm, max b c, fun x hx => (hb x (hx.mono (le_max_left _ _))).symm.trans
    (hc x (hx.mono (le_max_right _ _)))⟩

theorem Continues.add (hp : C.Continues d J p) (hq : C.Continues d K q) :
    C.Continues d (J + K) (p + q) := by
  obtain ⟨hp, b, hb⟩ := hp
  obtain ⟨hq, c, hc⟩ := hq
  exact ⟨Submodule.add_mem _ hp hq, max b c, fun x hx =>
    congrArg₂ (· + ·) (hb x (hx.mono (le_max_left _ _))) (hc x (hx.mono (le_max_right _ _)))⟩

theorem Continues.smul (hp : C.Continues d J p) (z : ℂ) :
    C.Continues d (z • J) (z • p) := by
  obtain ⟨hp, b, hb⟩ := hp
  exact ⟨Submodule.smul_mem _ _ hp, b, fun x hx => congrArg (z • ·) (hb x hx)⟩

theorem Continues.sum {α : Type*} (s : Finset α) {J p : α → E → ℂ}
    (h : ∀ a ∈ s, C.Continues d (J a) (p a)) :
    C.Continues d (∑ a ∈ s, J a) (∑ a ∈ s, p a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨Submodule.zero_mem _, 0, fun _ _ => rfl⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- Constancy along the common kernel of the simple roots passes to all
parameters, including any choice of representative of the evaluation point. -/
theorem Continues.translate (hp : C.Continues d J p) (z : E)
    (hz : ∀ a, C.root a z = 0) (hJ : ∀ x, J (x + z) = J x) (x : E) :
    p (x + z) = p x := by
  obtain ⟨hp, b, hb⟩ := hp
  obtain ⟨h, hh⟩ := C.exists_step b x
  let s := fun k : ℕ => J (x + (k + 1) • h)
  refine Eq.trans ?_ (extrapolate_eq hp x h s fun k _ => hb _ (hh k))
  symm
  apply extrapolate_eq hp
  intro k _
  rw [add_right_comm x z, ← hb _ (show C.Deep b (x + (k + 1) • h + z) from ?_), hJ]
  intro a
  rw [map_add, hz, add_zero]
  exact hh k a

end Chamber
end Langlands.TraceFormula.Truncation
