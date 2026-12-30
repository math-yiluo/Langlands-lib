import Langlands.Stabilization.TwistedElliptic.SpecialPrenormObstruction
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormNorm

/-! # The degree-four unitary matrix obstruction -/

noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SpecialPrenormObstruction

open GroupScheme Endoscopy Centralizer

universe u v

variable {k : Type v} [Field k] [CharZero k]

local notation "Mat" => Matrix (Fin 4) (Fin 4) k

private def form : Mat := diagonal ![1, 1, 1, -1]

private def shift (i : k) : Mat :=
  !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, i; i, 0, 0, 0]

private def origin (a : k) : Mat :=
  !![0, 0, 0, -a; 0, 0, a, 0; 0, -a, 0, 0; -a, 0, 0, 0]

omit [CharZero k] in
private theorem form_sq : (form : Mat) * form = 1 := by
  rw [form, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext j
  fin_cases j <;> simp

private theorem scalar_of_commute (X : Mat) (i : k) (hi : i ≠ 0)
    (h₁ : X * diagonal ![1, 1, -1, -1] = diagonal ![1, 1, -1, -1] * X)
    (h₂ : X * diagonal ![1, -1, 1, -1] = diagonal ![1, -1, 1, -1] * X)
    (h₃ : X * shift i = shift i * X) : ∃ a : k, X = a • (1 : Mat) := by
  have ho : ∀ r s, r ≠ s → X r s = 0 := by
    intro r s hrs
    by_contra hn
    have e₁ := congrArg (fun Y : Mat => Y r s) h₁
    have e₂ := congrArg (fun Y : Mat => Y r s) h₂
    simp only [mul_diagonal, diagonal_mul, mul_comm (X r s), mul_left_inj' hn] at e₁ e₂
    fin_cases r <;> fin_cases s <;> first | exact hrs rfl | solve | norm_num at e₁ | norm_num at e₂
  have he (r s : Fin 4) := congrArg (fun Y : Mat => Y r s) h₃
  have ha : X 0 0 = X 1 1 := by
    simpa [shift, Matrix.mul_apply, Fin.sum_univ_succ] using he 0 1
  have hb : X 1 1 = X 2 2 := by
    simpa [shift, Matrix.mul_apply, Fin.sum_univ_succ] using he 1 2
  have hc : X 2 2 = X 3 3 := by
    apply mul_left_cancel₀ hi
    simpa [shift, Matrix.mul_apply, Fin.sum_univ_succ, mul_comm i] using he 2 3
  refine ⟨X 3 3, ?_⟩
  ext r s
  by_cases hrs : r = s
  · subst s
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    fin_cases r <;> simp [ha, hb, hc]
  · simp [ho _ _ hrs, hrs]

omit [CharZero k] in
private theorem bar_fourth (bar : k →+* k) (a : k) (ha : a ^ 4 = -1)
    (hb : bar a * a = 1) (c : k) (hc : c ^ 4 = 1) : bar c * c = 1 := by
  have hs : (c ^ 2) ^ 2 = (1 : k) ^ 2 := by rw [← pow_mul, one_pow]; exact hc
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · have h' : c ^ 2 = (1 : k) ^ 2 := by rw [one_pow, h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with rfl|rfl <;> simp
  · have h' : c ^ 2 = (a ^ 2) ^ 2 := by rw [← pow_mul, h]; exact ha.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with rfl|rfl <;> simp [← mul_pow, hb]

omit [CharZero k] in
private theorem origin_norm (bar : k →+* k) (a : k) (hb : bar a * a = 1)
    (X : Mat) (h : X * form * ((origin a).map bar)ᵀ = form) :
    X * origin a = -(a ^ 2) • (1 : Mat) := by
  have ht : (form : Mat) * ((origin a).map bar)ᵀ = (-bar a) • (origin 1 * form : Mat) := by
    ext r s
    simp only [form, Matrix.smul_apply, diagonal_mul, mul_diagonal, Matrix.transpose_apply,
      Matrix.map_apply, smul_eq_mul]
    fin_cases r <;> fin_cases s <;> simp [origin]
  have hu : origin a = a • (origin 1 : Mat) := by
    ext r s
    fin_cases r <;> fin_cases s <;> simp [origin]
  rw [mul_assoc, ht, Matrix.mul_smul, ← mul_assoc] at h
  have h' := congrArg (fun Y : Mat => Y * form) h
  simp only [Matrix.smul_mul, mul_assoc, form_sq, mul_one] at h'
  calc X * origin a = a • (X * origin 1) := by rw [hu, Matrix.mul_smul]
    _ = -(a ^ 2) • ((-bar a) • (X * origin 1)) := by
      rw [smul_smul, neg_mul_neg, sq, mul_assoc, mul_comm a (bar a), hb, mul_one]
    _ = _ := by rw [h']

variable {M : Type*} [Group M]

private def preservesForm (ρ : M →* Mat) : Subgroup M where
  carrier := {g | ρ g * form * (ρ g)ᵀ = form}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change ρ x * form * (ρ x)ᵀ = form at hx
    change ρ y * form * (ρ y)ᵀ = form at hy
    change ρ (x * y) * form * (ρ (x * y))ᵀ = form
    rw [map_mul, transpose_mul, mul_assoc, mul_assoc, ← mul_assoc (ρ y),
      ← mul_assoc (ρ y * form), hy, ← mul_assoc, hx]
  inv_mem' := by
    intro x hx
    change ρ x * form * (ρ x)ᵀ = form at hx
    change ρ x⁻¹ * form * (ρ x⁻¹)ᵀ = form
    calc ρ x⁻¹ * form * (ρ x⁻¹)ᵀ = ρ x⁻¹ * (ρ x * form * (ρ x)ᵀ) * (ρ x⁻¹)ᵀ := by rw [hx]
      _ = form := by
        rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul,
          mul_assoc, ← transpose_mul, ← map_mul, inv_mul_cancel, map_one, transpose_one, mul_one]

omit [CharZero k] in
private theorem scalar_norm_mem (ρ : M →* Mat) (x y : M) (bar : k →+* k)
    (hg : ρ y * form * ((ρ x).map bar)ᵀ = form)
    (c : k) (hx : ρ x = c • (1 : Mat)) (hc : c ^ 4 = 1) (hb : bar c * c = 1) :
    y * x ∈ preservesForm ρ := by
  have hmap : ((ρ x).map bar)ᵀ = bar c • (1 : Mat) := by
    rw [hx]
    ext r s
    by_cases h : r = s <;> simp [h, Ne.symm]
  rw [hmap, Matrix.mul_smul, mul_one] at hg
  have hy : ρ y = c • (1 : Mat) := by
    have he := congrArg (fun Y : Mat => c • (Y * form)) hg
    simpa only [Matrix.smul_mul, mul_assoc, form_sq, mul_one, smul_smul, mul_comm c (bar c), hb,
      one_smul] using he
  change ρ (y * x) * form * (ρ (y * x))ᵀ = form
  rw [map_mul, hx, hy, Matrix.smul_mul, one_mul, smul_smul, ← sq, Matrix.smul_mul, one_mul,
    transpose_smul, transpose_one, Matrix.mul_smul, mul_one, smul_smul, ← pow_add, hc, one_smul]

private theorem scalar_not_mem (ρ : M →* Mat) (x : M) (a : k) (ha : a ^ 4 = -1)
    (hx : ρ x = -(a ^ 2) • (1 : Mat)) : x ∉ preservesForm ρ := by
  intro h
  change ρ x * form * (ρ x)ᵀ = form at h
  rw [hx, Matrix.smul_mul, one_mul, transpose_smul, transpose_one, Matrix.mul_smul, mul_one,
    smul_smul, neg_mul_neg, ← pow_add, ha] at h
  have hb := congrArg (fun Y : Mat => Y 0 0) h
  norm_num [form] at hb

variable {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F}

private theorem scalar_of_stable (hG : IsConnectedReductive G) (θ : G ≅ G)
    (p : rationalPoints G) (ρ : Geom G →* Mat) (a : k) (ha : a ^ 4 = -1)
    (hdet : ∀ t, (ρ t).det = 1)
    (h₁ : ∃ t ∈ geomStable hG θ p, ρ t = diagonal ![1, 1, -1, -1])
    (h₂ : ∃ t ∈ geomStable hG θ p, ρ t = diagonal ![1, -1, 1, -1])
    (h₃ : ∃ t ∈ geomStable hG θ p, ρ t = shift (a ^ 2))
    (z : Geom G) (hz : ∀ t ∈ geomStable hG θ p, z * t = t * z) :
    ∃ c : k, ρ z = c • (1 : Mat) ∧ c ^ 4 = 1 := by
  have hc (Y : Mat) (h : ∃ t ∈ geomStable hG θ p, ρ t = Y) : ρ z * Y = Y * ρ z := by
    obtain ⟨t, ht, rfl⟩ := h
    rw [← map_mul, hz t ht, map_mul]
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  obtain ⟨c, hcz⟩ := scalar_of_commute (ρ z) _ (pow_ne_zero 2 ha0) (hc _ h₁) (hc _ h₂) (hc _ h₃)
  have hc4 : c ^ 4 = 1 := by simpa [hcz, det_smul] using hdet z
  exact ⟨c, hcz, hc4⟩

/-- Matrix data sufficient for the degree-four obstruction. Only three specified
matrices have to belong to the image of the stable subgroup. -/
private theorem degree_four (hG : IsConnectedReductive G) (p : rationalPoints G)
    (D : TwistedInnerForm θ L)
    (σ : Gal F) (hσ : σ * σ = 1) (ρ : Geom G →* Mat)
    (bar : k →+* k) (a : k) (ha : a ^ 4 = -1) (hb : bar a * a = 1)
    (hdet : ∀ t, (ρ t).det = 1)
    (hgal : ∀ t, ρ (σ • t) * form * ((ρ t).map bar)ᵀ = form)
    (horig : ρ ((geomIso D.groupIso).symm (D.u σ)) = origin a)
    (hfix : ∀ t ∈ geomStable hG θ p, ρ t * form * (ρ t)ᵀ = form)
    (h₁ : ∃ t ∈ geomStable hG θ p, ρ t = diagonal ![1, 1, -1, -1])
    (h₂ : ∃ t ∈ geomStable hG θ p, ρ t = diagonal ![1, -1, 1, -1])
    (h₃ : ∃ t ∈ geomStable hG θ p, ρ t = shift (a ^ 2)) :
    ∀ q : Geom L.group, ¬ D.SpecialPrenorm p q := by
  intro q hq
  suffices hu : (geomIso D.groupIso).symm (D.u σ * (σ • D.u σ)) ∉ preservesForm ρ by
    refine hu (norm_mem hG p σ hσ (preservesForm ρ) (fun {t} => hfix t) ?_ hq)
    intro z hz
    obtain ⟨c, hcz, hc4⟩ := scalar_of_stable hG θ p ρ a ha hdet h₁ h₂ h₃ z hz
    exact scalar_norm_mem ρ z (σ • z) bar (hgal z) c hcz hc4 (bar_fourth bar a ha hb c hc4)
  let g := (geomIso D.groupIso).symm (D.u σ)
  have he : (geomIso D.groupIso).symm (D.u σ * (σ • D.u σ)) = (σ • g) * g := by
    apply (geomIso D.groupIso).injective
    rw [MulEquiv.apply_symm_apply, map_mul, D.group_descent, show geomIso D.groupIso g = D.u σ
      from MulEquiv.apply_symm_apply _ _, inv_mul_cancel_right]
  rw [he]
  apply scalar_not_mem ρ _ a ha
  have h := hgal g
  change ρ g = origin a at horig
  rw [horig] at h
  rw [map_mul, horig, origin_norm bar a hb _ h]

/-! The two-dimensional split tori mixing a positive coordinate with the last one. -/

private def block (j : Fin 3) (x y : k) : Mat :=
  match j with
  | 0 => !![x, 0, 0, y; 0, 1, 0, 0; 0, 0, 1, 0; y, 0, 0, x]
  | 1 => !![1, 0, 0, 0; 0, x, 0, y; 0, 0, 1, 0; 0, y, 0, x]
  | 2 => !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, x, y; 0, 0, y, x]

omit [CharZero k] in
set_option maxHeartbeats 800000 in
private theorem block_mul (j : Fin 3) (x y z w : k) :
    block j x y * block j z w = block j (x * z + y * w) (x * w + y * z) := by
  fin_cases j <;> ext r s <;> fin_cases r <;> fin_cases s <;>
    simp [block, Matrix.mul_apply, Fin.sum_univ_succ, add_comm]

omit [CharZero k] in
private theorem block_one (j : Fin 3) : block j (1 : k) 0 = 1 := by
  fin_cases j <;> ext r s <;> fin_cases r <;> fin_cases s <;> simp [block]

omit [CharZero k] in
private theorem block_det (j : Fin 3) (x y : k) : (block j x y).det = x ^ 2 - y ^ 2 := by
  fin_cases j <;> simp [block, det_succ_row_zero, Fin.sum_univ_succ,
    Matrix.submatrix_apply, Fin.succAbove] <;> ring

omit [CharZero k] in
set_option maxHeartbeats 800000 in
private theorem block_form (j : Fin 3) (x y : k) (h : x ^ 2 - y ^ 2 = 1) :
    block j x y * form * (block j x y)ᵀ = form := by
  have ht : (form : Mat) * (block j x y)ᵀ = block j x (-y) * form := by
    fin_cases j <;> ext r s <;> simp only [form, diagonal_mul, mul_diagonal, transpose_apply] <;>
      fin_cases r <;> fin_cases s <;> simp [block]
  rw [mul_assoc, ht, ← mul_assoc, block_mul, show x * x + y * -y = 1 by linear_combination h,
    show x * -y + y * x = 0 by ring, block_one, one_mul]

private def plane (j : Fin 3) (t : k) : Mat :=
  block j ((t + t⁻¹) / 2) ((t - t⁻¹) / 2)

private theorem plane_pow (j : Fin 3) (t : k) (n : ℕ) :
    plane j t ^ n = plane j (t ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, plane, inv_one, sub_self, zero_div,
      show ((1 : k) + 1) / 2 = 1 by norm_num, block_one]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, plane, plane, plane, block_mul, _root_.mul_inv_rev]
    congr 1 <;> ring

private theorem plane_properties (j : Fin 3) (t : k) (ht : t ≠ 0) :
    (plane j t).det = 1 ∧ plane j t * form * (plane j t)ᵀ = form := by
  have h : ((t + t⁻¹) / 2) ^ 2 - ((t - t⁻¹) / 2) ^ 2 = 1 := by
    field_simp
    ring
  unfold plane
  exact ⟨(block_det ..).trans h, block_form _ _ _ h⟩

open StableIndexCount

private theorem plane_mem [IsAlgClosed k] (hG : IsConnectedReductive G) (θ : G ≅ G)
    (p : rationalPoints G) (ρ : Geom G →* Mat)
    (hlift : ∀ X : Mat, X.det = 1 → X * form * Xᵀ = form → ∃ g ∈ geomFull hG θ p, ρ g = X)
    (j : Fin 3) (t : k) (ht : t ≠ 0) : ∃ g ∈ geomStable hG θ p, ρ g = plane j t := by
  let H := fullStable hG θ p
  have hfin : H.FiniteIndex := Subgroup.finiteIndex_of_le (ker_le_fullStable hG θ p)
  let n := Nat.factorial H.index
  have hn : 0 < n := Nat.factorial_pos _
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq t hn
  have hs0 : s ≠ 0 := fun h => ht (by rw [← hs, h, zero_pow hn.ne'])
  obtain ⟨hd, he⟩ := plane_properties j s hs0
  obtain ⟨g, hg, hρ⟩ := hlift _ hd he
  obtain ⟨w, hw⟩ := (mem_geomFull_range hG θ p g).mp hg
  have hpow : w ^ n ∈ H := H.pow_mem_of_index_ne_zero_of_dvd hfin.index_ne_zero w
    (fun _ hm hle => Nat.dvd_factorial hm hle)
  refine ⟨g ^ n, ?_, ?_⟩
  · rw [← hw, ← map_pow]
    exact hpow
  · rw [map_pow, hρ, plane_pow, hs]

private theorem plane_neg_one (j : Fin 3) : plane j (-1 : k) = block j (-1) 0 := by
  unfold plane
  congr 1 <;> norm_num

private theorem plane_fourth (j : Fin 3) (i : k) (hi : i ^ 2 = -1) :
    plane j i = block j 0 i := by
  have he : i⁻¹ = -i := inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, hi, neg_neg])
  rw [plane, he, add_neg_cancel, zero_div, sub_neg_eq_add, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]

set_option maxHeartbeats 800000 in
private theorem shift_eq (i : k) (hi : i ^ 2 = -1) :
    plane 0 i * plane 1 (-i) * plane 2 i = shift i := by
  rw [plane_fourth _ _ hi, plane_fourth _ (-i) (by rw [neg_sq, hi]), plane_fourth _ _ hi]
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [block, shift, Matrix.mul_apply, Fin.sum_univ_succ, ← sq, hi]

private theorem stable_matrices [IsAlgClosed k] (hG : IsConnectedReductive G) (θ : G ≅ G)
    (p : rationalPoints G) (ρ : Geom G →* Mat) (a : k) (ha : a ^ 4 = -1)
    (hsurj : ∀ X : Mat, X.det = 1 → ∃ t, ρ t = X)
    (hfull : ∀ t, t ∈ geomFull hG θ p ↔ ρ t * form * (ρ t)ᵀ = form) :
    (∃ t ∈ geomStable hG θ p, ρ t = diagonal ![1, 1, -1, -1]) ∧
    (∃ t ∈ geomStable hG θ p, ρ t = diagonal ![1, -1, 1, -1]) ∧
    (∃ t ∈ geomStable hG θ p, ρ t = shift (a ^ 2)) := by
  have hlift : ∀ X : Mat, X.det = 1 → X * form * Xᵀ = form → ∃ g ∈ geomFull hG θ p, ρ g = X := by
    intro X hd he
    obtain ⟨g, rfl⟩ := hsurj X hd
    exact ⟨g, (hfull g).mpr he, rfl⟩
  have ht := plane_mem hG θ p ρ hlift
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨g, hg, he⟩ := ht 2 (-1) (by simp)
    refine ⟨g, hg, ?_⟩
    rw [he, plane_neg_one]
    ext r s
    fin_cases r <;> fin_cases s <;> simp [block]
  · obtain ⟨g, hg, he⟩ := ht 1 (-1) (by simp)
    refine ⟨g, hg, ?_⟩
    rw [he, plane_neg_one]
    ext r s
    fin_cases r <;> fin_cases s <;> simp [block]
  · have hi : (a ^ 2) ^ 2 = -1 := by rw [← pow_mul]; exact ha
    have hi0 : a ^ 2 ≠ 0 := by intro h; rw [h] at hi; simp at hi
    obtain ⟨x, hx, ex⟩ := ht 0 (a ^ 2) hi0
    obtain ⟨y, hy, ey⟩ := ht 1 (-(a ^ 2)) (neg_ne_zero.mpr hi0)
    obtain ⟨z, hz, ez⟩ := ht 2 (a ^ 2) hi0
    refine ⟨x * y * z, (geomStable hG θ p).mul_mem ((geomStable hG θ p).mul_mem hx hy) hz, ?_⟩
    rw [map_mul, map_mul, ex, ey, ez, shift_eq _ hi]

/-- For a faithful representation satisfying the matrix test, the commutant
of the stable subgroup has exponent dividing four. -/
theorem unitary_commutant [IsAlgClosed k] (hG : IsConnectedReductive G) (θ : G ≅ G)
    (p : rationalPoints G) (ρ : Geom G →* Mat) (a : k) (ha : a ^ 4 = -1)
    (hi : Function.Injective ρ) (hdet : ∀ t, (ρ t).det = 1)
    (hsurj : ∀ X : Mat, X.det = 1 → ∃ t, ρ t = X)
    (hfull : ∀ t, t ∈ geomFull hG θ p ↔
      ρ t * diagonal ![1, 1, 1, -1] * (ρ t)ᵀ = diagonal ![1, 1, 1, -1])
    (z : Geom G) (hz : ∀ t ∈ geomStable hG θ p, z * t = t * z) : z ^ 4 = 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := stable_matrices hG θ p ρ a ha hsurj hfull
  obtain ⟨c, hcz, hc4⟩ := scalar_of_stable hG θ p ρ a ha hdet h₁ h₂ h₃ z hz
  apply hi
  rw [map_pow, map_one, hcz, smul_pow, hc4, one_smul, one_pow]

/-- The degree-four matrix data on the geometric points imply failure of
special prenorm existence. The fixed subgroup only enters via the full
centralizer, without a connectedness hypothesis. -/
theorem unitary_obstruction [IsAlgClosed k] (hG : IsConnectedReductive G)
    (p : rationalPoints G) (D : TwistedInnerForm θ L)
    (σ : Gal F) (hσ : σ * σ = 1) (ρ : Geom G →* Mat)
    (bar : k →+* k) (a : k) (ha : a ^ 4 = -1) (hb : bar a * a = 1)
    (hdet : ∀ t, (ρ t).det = 1) (hsurj : ∀ X : Mat, X.det = 1 → ∃ t, ρ t = X)
    (hgal : ∀ t, ρ (σ • t) * diagonal ![1, 1, 1, -1] * ((ρ t).map bar)ᵀ = diagonal ![1, 1, 1, -1])
    (horig : ρ ((geomIso D.groupIso).symm (D.u σ)) =
      !![0, 0, 0, -a; 0, 0, a, 0; 0, -a, 0, 0; -a, 0, 0, 0])
    (hfull : ∀ t, t ∈ geomFull hG θ p ↔
      ρ t * diagonal ![1, 1, 1, -1] * (ρ t)ᵀ = diagonal ![1, 1, 1, -1]) :
    ∀ q : Geom L.group, ¬ D.SpecialPrenorm p q := by
  obtain ⟨h₁, h₂, h₃⟩ := stable_matrices hG θ p ρ a ha hsurj hfull
  exact degree_four hG p D σ hσ ρ bar a ha hb hdet hgal horig
    (fun t h => (hfull t).mp (geomStable_le_geomFull hG θ p h)) h₁ h₂ h₃

end Langlands.Stabilization.TwistedElliptic.SpecialPrenormObstruction

namespace Langlands.Stabilization.TwistedElliptic

universe u v

/-- The obstruction at a Galois involution and the unitary matrix test. -/
theorem specialPrenormObstruction : SpecialPrenormObstructionStatement.{u,v} := by
  constructor
  · intro F _ _ G hG θ L D p σ hσ K hK hn q hq
    exact SpecialPrenormObstruction.norm_mem hG p σ hσ K hK hn hq
  · intro F _ _ G hG θ L D p σ hσ k _ _ _ ρ bar a
    exact SpecialPrenormObstruction.unitary_obstruction hG p D σ hσ ρ bar a

end Langlands.Stabilization.TwistedElliptic
