import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Basic.Complex.Basic

/-! # Weights of the proper Levi terms

Labesse–Waldspurger, *La formule des traces tordue d'après le Friday Morning Seminar*,
section *Développement spectral fin* (proposition `spectrediscret`), and Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.5.1, p. 1205.

* The determinant `det(e | V/W)` of an endomorphism preserving a subspace, its
  multiplicativity along `Z ≤ W ≤ V`, and its value when `e` acts on `V/W` by a scalar.
  For `V = 𝔞_M`, `W = 𝔞_G`, `Z = 𝔞_{G̃}` this separates the determinant
  `det(u - 1 | 𝔞_M/𝔞_G)` of the coefficient from the central factor
  `det(θ - 1 | 𝔞_G/𝔞_{G̃})`.
* The orbit count: for a finite group `W` acting on a finite set `L` and subgroups
  `W^M ≤ Stab_W(M)`, the semistandard weights `|W^M|/|W|` summed over an orbit give
  `1/[Stab_W(M) : W^M]`.
* The diagonal Levi subgroup of `GL₂`, ordinary and twisted by `g ↦ ᵗg⁻¹`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

section Determinant

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The determinant `det(e | V/W)` of the endomorphism induced on `V/W`. -/
def quotientDet (W : Submodule ℝ V) (e : V →ₗ[ℝ] V) (he : W ≤ W.comap e) : ℝ :=
  LinearMap.det (W.mapQ W e he)

omit [FiniteDimensional ℝ V] in
/-- If `e v - c v ∈ W` for every `v`, then `e` preserves `W`. -/
theorem le_comap_of_sub_smul_mem (W : Submodule ℝ V) (e : V →ₗ[ℝ] V) (c : ℝ)
    (hc : ∀ v, e v - c • v ∈ W) : W ≤ W.comap e := by
  intro w hw
  rw [Submodule.mem_comap]
  simpa using W.add_mem (hc w) (W.smul_mem c hw)

omit [FiniteDimensional ℝ V] in
/-- If `e` acts on `V/W` as the scalar `c`, then `det(e | V/W) = c ^ dim(V/W)`. -/
theorem quotientDet_eq_pow (W : Submodule ℝ V) (e : V →ₗ[ℝ] V) (he : W ≤ W.comap e) (c : ℝ)
    (hc : ∀ v, e v - c • v ∈ W) :
    quotientDet W e he = c ^ Module.finrank ℝ (V ⧸ W) := by
  have hmap : W.mapQ W e he = c • LinearMap.id := by
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      rw [Submodule.mapQ_apply, LinearMap.smul_apply, LinearMap.id_apply,
        ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      exact hc v
  rw [quotientDet, hmap, LinearMap.det_smul, LinearMap.det_id, mul_one]

omit [FiniteDimensional ℝ V] in
/-- The image `W/Z` of `W` in `V/Z` is preserved by the map induced by `e`. -/
theorem map_mkQ_le_comap (Z W : Submodule ℝ V) (e : V →ₗ[ℝ] V) (hZ : Z ≤ Z.comap e)
    (hW : W ≤ W.comap e) :
    W.map Z.mkQ ≤ (W.map Z.mkQ).comap (Z.mapQ Z e hZ) := by
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨e w, hW hw, rfl⟩

/-- **Multiplicativity** along `Z ≤ W ≤ V`:
`det(e | V/Z) = det(e | W/Z) · det(e | V/W)`, where `W/Z` is the image of `W` in `V/Z`. -/
theorem quotientDet_mul (Z W : Submodule ℝ V) (hZW : Z ≤ W) (e : V →ₗ[ℝ] V)
    (hZ : Z ≤ Z.comap e) (hW : W ≤ W.comap e) :
    quotientDet Z e hZ =
      LinearMap.det ((Z.mapQ Z e hZ).restrict (map_mkQ_le_comap Z W e hZ hW)) *
        quotientDet W e hW := by
  rw [quotientDet, LinearMap.det_eq_det_mul_det (W.map Z.mkQ) (Z.mapQ Z e hZ)
    (map_mkQ_le_comap Z W e hZ hW)]
  congr 1
  let E := Submodule.quotientQuotientEquivQuotient Z W hZW
  rw [quotientDet, ← LinearMap.det_conj _ E]
  congr 1
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | H v => rfl

/-- **Regularity**: `det(e | V/Z) ≠ 0` exactly when both `det(e | W/Z)` and `det(e | V/W)`
are nonzero. For `e = u - 1` on `V = 𝔞_M ⊇ W = 𝔞_G ⊇ Z = 𝔞_{G̃}`, the first factor is the
central factor `det(θ - 1 | 𝔞_G/𝔞_{G̃})`. -/
theorem quotientDet_ne_zero_iff (Z W : Submodule ℝ V) (hZW : Z ≤ W) (e : V →ₗ[ℝ] V)
    (hZ : Z ≤ Z.comap e) (hW : W ≤ W.comap e) :
    quotientDet Z e hZ ≠ 0 ↔
      LinearMap.det ((Z.mapQ Z e hZ).restrict (map_mkQ_le_comap Z W e hZ hW)) ≠ 0 ∧
        quotientDet W e hW ≠ 0 := by
  rw [quotientDet_mul Z W hZW e hZ hW, mul_ne_zero_iff]

/-- `det(e | V/W) ≠ 0` exactly when the map induced on `V/W` is injective. For `e = u - 1`
this says that `u` has no nonzero fixed vector in `V/W`, the regularity of
Mœglin–Waldspurger. -/
theorem quotientDet_ne_zero_iff_ker (W : Submodule ℝ V) (e : V →ₗ[ℝ] V) (he : W ≤ W.comap e) :
    quotientDet W e he ≠ 0 ↔ LinearMap.ker (W.mapQ W e he) = ⊥ := by
  rw [quotientDet, Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not]

end Determinant

section Orbits

open MulAction

/-- **The Weyl weight by orbit counting.** Let a finite group `W` act on a finite set `L`, with
subgroups `W^M ≤ Stab_W(M)` whose orders are constant on orbits, and let `J` be constant on
orbits. Then `∑_{M ∈ L} |W^M|/|W| J(M) = ∑_{orbits} J(M)/[Stab_W(M) : W^M]`, with `M` the
chosen representative of each orbit. For the semistandard Levi subgroups `L` of a minimal
Levi subgroup `M₀`, `W = W^G`, `W^M` the Weyl group of `M` and `Stab_W(M)/W^M = W^G(M)`, this
turns the weights `|W^M|/|W^G|` of the semistandard expansion into `1/|W^G(M)|` on conjugacy
classes. -/
theorem sum_semistandard_weight {W : Type*} [Group W] [Fintype W] {L : Type*} [MulAction W L]
    [Fintype L] [DecidableEq (orbitRel.Quotient W L)] [Fintype (orbitRel.Quotient W L)]
    (WM : L → Subgroup W) (hWM : ∀ M, WM M ≤ stabilizer W M)
    (hcard : ∀ (w : W) (M : L), Nat.card (WM (w • M)) = Nat.card (WM M))
    (J : L → ℂ) (hJ : ∀ (w : W) (M : L), J (w • M) = J M) :
    ∑ M, (Nat.card (WM M) : ℂ) / Nat.card W * J M =
      ∑ o : orbitRel.Quotient W L,
        ((WM o.out).relIndex (stabilizer W o.out) : ℂ)⁻¹ * J o.out := by
  classical
  set F : L → ℂ := fun M => (Nat.card (WM M) : ℂ) / Nat.card W * J M with hFdef
  have hF : ∀ (w : W) (M : L), F (w • M) = F M := by
    intro w M
    simp only [F, hcard, hJ]
  rw [← Finset.sum_fiberwise Finset.univ (fun M => (⟦M⟧ : orbitRel.Quotient W L)) F]
  refine Finset.sum_congr rfl fun o _ => ?_
  have hmem : ∀ M : L, (⟦M⟧ : orbitRel.Quotient W L) = o ↔ M ∈ orbit W o.out := by
    intro M
    conv_lhs => rw [← Quotient.out_eq o]
    rw [Quotient.eq]
    exact orbitRel_apply
  have hfib : ∀ M ∈ Finset.univ.filter (fun M : L => (⟦M⟧ : orbitRel.Quotient W L) = o),
      F M = F o.out := by
    intro M hM
    rw [Finset.mem_filter] at hM
    obtain ⟨w, hw⟩ := (hmem M).mp hM.2
    rw [← hw, hF]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]
  have hfilter : Finset.univ.filter (fun M : L => (⟦M⟧ : orbitRel.Quotient W L) = o) =
      (orbit W o.out).toFinset := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
    exact hmem M
  rw [hfilter, Set.toFinset_card]
  have horbit := card_orbit_mul_card_stabilizer_eq_card_group W o.out
  have hrel := Subgroup.relIndex_mul_card (WM o.out) (stabilizer W o.out)
  rw [inf_of_le_left (hWM o.out)] at hrel
  have hS : (Fintype.card (stabilizer W o.out) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have : Nonempty (orbit W o.out) := ⟨⟨o.out, mem_orbit_self o.out⟩⟩
  have hO : (Fintype.card (orbit W o.out) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hM : (Nat.card (WM o.out) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have horbitC : (Fintype.card (orbit W o.out) : ℂ) * Fintype.card (stabilizer W o.out) =
      Fintype.card W := by exact_mod_cast horbit
  have hrelC : ((WM o.out).relIndex (stabilizer W o.out) : ℂ) * Nat.card (WM o.out) =
      Fintype.card (stabilizer W o.out) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast hrel
  simp only [F]
  rw [Nat.card_eq_fintype_card (α := W), ← horbitC, ← hrelC]
  have hR : ((WM o.out).relIndex (stabilizer W o.out) : ℂ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hrelC
    exact hS hrelC.symm
  field_simp

end Orbits

section GL2

/-! ### The diagonal Levi subgroup of `GL₂`

Here `𝔞_T = ℝ²` (the cocharacters `t ↦ diag(t^x, t^y)`), `𝔞_G` is the diagonal line
`ℝ(1,1)`, the reflection `s` of `W^G(T) = S₂` swaps the coordinates, and the twist
`θ(g) = ᵗg⁻¹` acts on `𝔞_T` by `-1`. -/

/-- The diagonal line `𝔞_G = ℝ(1, 1)` in `𝔞_T = ℝ²`. -/
def diagonalLine : Submodule ℝ (Fin 2 → ℝ) :=
  Submodule.span ℝ {![1, 1]}

/-- The reflection `s`, swapping the two coordinates. -/
def swapCoordinates : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![v 1, v 0]
  map_add' v w := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

theorem mem_diagonalLine (t : ℝ) : ![t, t] ∈ diagonalLine :=
  Submodule.mem_span_singleton.mpr ⟨t, by ext i; fin_cases i <;> simp⟩

theorem finrank_quotient_diagonalLine :
    Module.finrank ℝ ((Fin 2 → ℝ) ⧸ diagonalLine) = 1 := by
  have h := Submodule.finrank_quotient_add_finrank diagonalLine
  have h1 : Module.finrank ℝ diagonalLine = 1 :=
    finrank_span_singleton (by intro h0; simpa using congrFun h0 0)
  rw [h1, Module.finrank_fin_fun] at h
  omega

/-- `(s - 1) v + 2 v ∈ 𝔞_G`: the reflection acts by `-1` on `𝔞_T/𝔞_G`. -/
theorem swap_sub_one_sub_smul_mem (v : Fin 2 → ℝ) :
    (swapCoordinates - 1) v - (-2 : ℝ) • v ∈ diagonalLine := by
  convert mem_diagonalLine (v 0 + v 1) using 1
  ext i
  fin_cases i <;> simp [swapCoordinates, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- **The reflection is regular**: `det(s - 1 | 𝔞_T/𝔞_G) = -2`. -/
theorem quotientDet_swap_sub_one :
    quotientDet diagonalLine (swapCoordinates - 1)
      (le_comap_of_sub_smul_mem _ _ _ swap_sub_one_sub_smul_mem) = -2 := by
  rw [quotientDet_eq_pow _ _ _ (-2) swap_sub_one_sub_smul_mem,
    finrank_quotient_diagonalLine, pow_one]

/-- **The identity is not regular**: `det(1 - 1 | 𝔞_T/𝔞_G) = 0`. -/
theorem quotientDet_one_sub_one (h : diagonalLine ≤ diagonalLine.comap (1 - 1)) :
    quotientDet diagonalLine (1 - 1) h = 0 := by
  rw [quotientDet_eq_pow _ _ _ 0 (fun v => by simp), finrank_quotient_diagonalLine, pow_one]

/-- `w(T) = [W : W^T] = |S₂| = 2` for the diagonal torus of `GL₂`, where `W^T = 1` and the
stabilizer of `T` is all of `W = S₂`. -/
theorem weylOrder_diagonal :
    (⊥ : Subgroup (Equiv.Perm (Fin 2))).relIndex ⊤ = 2 := by
  rw [Subgroup.relIndex_top_right, Subgroup.index_bot, Nat.card_perm, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  rfl

/-- **The coefficient of the diagonal term of ordinary `GL₂`**: the only regular element of
`W^G(T)` is the reflection, and `w(T)⁻¹ |det(s - 1 | 𝔞_T/𝔞_G)|⁻¹ = 1/2 · 1/2 = 1/4`. The
printed factor `w(T)` in place of `w(T)⁻¹` would give `1`. -/
theorem coefficient_diagonal :
    ((⊥ : Subgroup (Equiv.Perm (Fin 2))).relIndex ⊤ : ℝ)⁻¹ *
      |quotientDet diagonalLine (swapCoordinates - 1)
        (le_comap_of_sub_smul_mem _ _ _ swap_sub_one_sub_smul_mem)|⁻¹ = 1 / 4 := by
  rw [weylOrder_diagonal, quotientDet_swap_sub_one]
  norm_num

/-- The twist `θ(g) = ᵗg⁻¹` acts by `-1` on `𝔞_T`. -/
def twistTranspose : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  -LinearMap.id

/-- **Twisted, `u = θ`**: `det(θ - 1 | 𝔞_T/𝔞_G) = -2`, so `u = θ` is regular. -/
theorem quotientDet_twist_sub_one (h : diagonalLine ≤ diagonalLine.comap (twistTranspose - 1)) :
    quotientDet diagonalLine (twistTranspose - 1) h = -2 := by
  rw [quotientDet_eq_pow _ _ _ (-2) (fun v => by
      convert diagonalLine.zero_mem using 1
      simp only [twistTranspose, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.id_apply,
        Module.End.one_apply]
      module),
    finrank_quotient_diagonalLine, pow_one]

/-- **Twisted, `u = sθ`**: `det(sθ - 1 | 𝔞_T/𝔞_G) = 0`, so `u = sθ` is not regular. -/
theorem quotientDet_swap_twist_sub_one
    (h : diagonalLine ≤ diagonalLine.comap (swapCoordinates ∘ₗ twistTranspose - 1)) :
    quotientDet diagonalLine (swapCoordinates ∘ₗ twistTranspose - 1) h = 0 := by
  refine (quotientDet_eq_pow _ _ _ 0 (fun v => ?_)).trans
    (by rw [finrank_quotient_diagonalLine, pow_one])
  convert mem_diagonalLine (-(v 0 + v 1)) using 1
  ext i
  fin_cases i <;> simp [swapCoordinates, twistTranspose, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- **The central factor of twisted `GL₂`**: `θ = -1` on `𝔞_G`, so `𝔞_{G̃} = 0` and
`j(G̃) = |det(θ - 1 | 𝔞_G)| = 2`. -/
theorem centralFactor_twist
    (h : ∀ v ∈ diagonalLine, (twistTranspose - 1) v ∈ diagonalLine) :
    |LinearMap.det ((twistTranspose - 1).restrict h)| = 2 := by
  have hmap : (twistTranspose - 1).restrict h = (-2 : ℝ) • LinearMap.id := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    simp only [LinearMap.coe_restrict_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Submodule.coe_smul, twistTranspose]
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.id_apply, Module.End.one_apply]
    module
  have h1 : Module.finrank ℝ diagonalLine = 1 :=
    finrank_span_singleton (by intro h0; simpa using congrFun h0 0)
  rw [hmap, LinearMap.det_smul, LinearMap.det_id, h1]
  norm_num

end GL2

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
