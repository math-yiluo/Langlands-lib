import Langlands.TraceFormula.GeometricKernel.OrbitPairing
import Langlands.TraceFormula.TwistedParabolic.ProjectionProof
import Mathlib.Algebra.Order.Chebyshev

/-! # Pairing twisted indices along a large orbit

This file proves `OrbitPairingStatement` by explicit estimates. The roots of an index with
nonzero coefficient are bounded below through the Cartan signs. For the second part, the
`Q`-part of `H - p` is bounded through a positive coroot form, and the largest term of that
form at the Levi projection selects an orbit. Its roots and its orbit weight are large, so adding
the orbit to an index does not change the coefficient. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global TwistedParabolic

namespace OrbitPairingProof

section Perm

variable {α : Type*} (σ : Equiv.Perm α)

/-- Values along a permutation drift by at most `e` per step. -/
theorem abs_sub_pow_le (f : α → ℝ) {e : ℝ} (h : ∀ a, |f a - f (σ a)| ≤ e) (a : α) (n : ℕ) :
    |f a - f ((σ ^ n) a)| ≤ n * e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    calc |f a - f (σ ((σ ^ n) a))|
        ≤ |f a - f ((σ ^ n) a)| + |f ((σ ^ n) a) - f (σ ((σ ^ n) a))| := abs_sub_le _ _ _
      _ ≤ n * e + e := add_le_add ih (h _)
      _ = ((n + 1 : ℕ) : ℝ) * e := by rw [Nat.cast_succ, add_mul, one_mul]

/-- On one cycle of a permutation of a finite type, values drift by at most the order of the
permutation times the one-step bound. -/
theorem abs_sub_le_of_sameCycle [Finite α] (f : α → ℝ) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ a, |f a - f (σ a)| ≤ e) {a x : α} (hax : σ.SameCycle a x) :
    |f a - f x| ≤ orderOf σ * e := by
  obtain ⟨m, hm, rfl⟩ := hax.exists_pow_eq'
  calc |f a - f ((σ ^ m) a)| ≤ m * e := abs_sub_pow_le σ f h a m
    _ ≤ orderOf σ * e := by
      gcongr

end Perm

section Linear

variable {F : Type*} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (D : RelativeRootReflectionData i)

/-- A root of the abstract root system on the coroot span is the actual root. -/
theorem root'_toCorootSpan (β : RelativeRoot.indivisibleRoots i) (H : V T) :
    (ArthurRelative.rootPairing hG hi D).root' β (ArthurRelative.toCorootSpan hG hi D H) =
      eval T β.1 H := by
  have h := ArthurRelative.eval_sub_toCorootSpan hG hi D β.2.1 H
  rw [map_sub, sub_eq_zero] at h
  rw [h, eval_eq_pair]
  rfl

/-- The sum of the absolute values of the simple roots. -/
def size (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice T)
    (H : V T) : ℝ :=
  ∑ k ∈ ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν), |eval T k.1 H|

theorem size_nonneg (H : V T) : 0 ≤ size hG hi ν H :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_eval_le_size_of_mem {k : RelativeRoot.indivisibleRoots i}
    (hk : k ∈ ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν)) (H : V T) :
    |eval T k.1 H| ≤ size hG hi ν H :=
  Finset.single_le_sum (f := fun k : RelativeRoot.indivisibleRoots i => |eval T k.1 H|)
    (fun _ _ => abs_nonneg _) hk

theorem abs_eval_le_size {α : characterLattice T} (hα : α ∈ simpleRelativeRoots i ν)
    (H : V T) : |eval T α H| ≤ size hG hi ν H := by
  have hαi := ArthurRelative.simpleRelativeRoots_subset_indivisibleRoots hG hi ν hα
  have hk : (⟨α, hαi⟩ : RelativeRoot.indivisibleRoots i) ∈
        ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν) :=
    (ArthurRelative.mem_standardIndex hG hi ν).mpr ⟨hα, hα⟩
  exact abs_eval_le_size_of_mem hG hi hk H

theorem size_add_le (H H' : V T) :
    size hG hi ν (H + H') ≤ size hG hi ν H + size hG hi ν H' := by
  unfold size
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [map_add]; exact abs_add_le _ _

theorem size_neg (H : V T) : size hG hi ν (-H) = size hG hi ν H := by
  unfold size
  simp only [map_neg, abs_neg]

theorem size_sub_le (H H' : V T) :
    size hG hi ν (H - H') ≤ size hG hi ν H + size hG hi ν H' := by
  rw [sub_eq_add_neg]
  exact (size_add_le hG hi _ _).trans (le_of_eq (by rw [size_neg]))

/-- The full weights are bounded by the simple root values, through the inverse
Cartan matrix. -/
theorem weight_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ (H : V T) (α : characterLattice T),
    α ∈ simpleRelativeRoots i ν →
      |ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) α H| ≤ K * size hG hi ν H := by
  let P := ArthurRelative.rootPairing hG hi D
  let Θ := ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν)
  let M := (ArthurCombinatorics.cartanBlock P Θ)⁻¹
  have hM0 : 0 ≤ ∑ a : Θ, ∑ k : Θ, |M a k| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + ∑ a : Θ, ∑ k : Θ, |M a k|, by linarith, ?_⟩
  intro H α hα
  have hαi := ArthurRelative.simpleRelativeRoots_subset_indivisibleRoots hG hi ν hα
  have ha : (⟨α, hαi⟩ : RelativeRoot.indivisibleRoots i) ∈ Θ :=
    (ArthurRelative.mem_standardIndex hG hi ν).mpr ⟨hα, hα⟩
  have hw : ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) α H =
      ∑ k : Θ, M ⟨⟨α, hαi⟩, ha⟩ k * eval T k.1.1 H := by
    rw [ArthurRelative.weight_of_mem hG hi ν D _ hαi, LinearMap.comp_apply,
      ArthurCombinatorics.weightCoordinate, dite_eq_left ha, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.smul_apply, smul_eq_mul, root'_toCorootSpan]
  rw [hw]
  calc |∑ k : Θ, M ⟨⟨α, hαi⟩, ha⟩ k * eval T k.1.1 H|
      ≤ ∑ k : Θ, |M ⟨⟨α, hαi⟩, ha⟩ k| * |eval T k.1.1 H| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp only [abs_mul]
    _ ≤ ∑ k : Θ, (1 + ∑ a : Θ, ∑ k : Θ, |M a k|) * |eval T k.1.1 H| := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have h1 : |M ⟨⟨α, hαi⟩, ha⟩ k| ≤ ∑ k : Θ, |M ⟨⟨α, hαi⟩, ha⟩ k| :=
          Finset.single_le_sum (f := fun k => |M ⟨⟨α, hαi⟩, ha⟩ k|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ k)
        have h2 : ∑ k : Θ, |M ⟨⟨α, hαi⟩, ha⟩ k| ≤ ∑ a : Θ, ∑ k : Θ, |M a k| :=
          Finset.single_le_sum (f := fun a => ∑ k : Θ, |M a k|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ _)
        linarith
    _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_coe_sort Θ (fun k => |eval T k.1 H|)

/-- `X - X_Q` in the simple coroots of `Q`, with the weights of `Q` as coefficients. -/
theorem sub_levelProjection_eq_sum (J : Set (characterLattice T)) (X : V T) :
    X - ArthurRelative.levelProjection hG hi ν D J X =
      ∑ j : ArthurRelative.standardIndex hG hi ν J,
        ArthurRelative.weight hG hi ν D J j.1 X • D.realCoroot ⟨j.1.1, j.1.2.1⟩ := by
  simp only [ArthurRelative.levelProjection, LinearMap.sub_apply, LinearMap.id_apply,
    sub_sub_cancel, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
    ArthurRelative.weight_coe]

variable (hν : IsGenericCocharacter i ν)

include hν in
/-- A simple root outside `Q` is at least as large on `X` as on `X_Q` when the weights of
`Q` are nonpositive on `X`: the off-diagonal Cartan entries are nonpositive. -/
theorem eval_sub_levelProjection_nonneg {Q : Set (characterLattice T)} {α : characterLattice T}
    (hα : α ∈ simpleRelativeRoots i ν) (hαQ : α ∉ Q) {X : V T}
    (hX : ∀ β ∈ Q, ArthurRelative.weight hG hi ν D Q β X ≤ 0) :
    0 ≤ eval T α (X - ArthurRelative.levelProjection hG hi ν D Q X) := by
  rw [sub_levelProjection_eq_sum hG hi D, map_sum]
  apply Finset.sum_nonneg
  intro j _
  have hj := (ArthurRelative.mem_standardIndex hG hi ν).mp j.2
  rw [map_smul, smul_eq_mul]
  apply mul_nonneg_of_nonpos_of_nonpos (hX j.1.1 hj.2)
  have hne : (⟨α, hα⟩ : simpleRelativeRoots i ν) ≠ ⟨j.1.1, hj.1⟩ := by
    intro he
    have he' : α = j.1.1 := congrArg Subtype.val he
    exact hαQ (he' ▸ hj.2)
  rw [eval_eq_pair, D.pair_tmul_realCoroot, one_mul]
  exact_mod_cast D.simple_pairing_nonpos i ν hi.isSplitSubtorus.1
    (ArthurRelative.finite_relativeRoots hG hi) hν ⟨α, hα⟩ ⟨j.1.1, hj.1⟩ hne

include hν in
theorem eval_levelProjection_of_mem {Q : Set (characterLattice T)}
    (hQ : Q ⊆ simpleRelativeRoots i ν) {α : characterLattice T} (hα : α ∈ Q) (X : V T) :
    eval T α (ArthurRelative.levelProjection hG hi ν D Q X) = 0 :=
  (mem_rootAnnihilator Q _).mp
    (ArthurRelative.levelProjection_mem_rootAnnihilator hG hi D hν hQ X) α hα

include hν in
theorem weight_qpart_of_mem {Q : Set (characterLattice T)} (hQ : Q ⊆ simpleRelativeRoots i ν)
    {α : characterLattice T} (hα : α ∈ Q) (X : V T) :
    ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) α
        (X - ArthurRelative.levelProjection hG hi ν D Q X) =
      ArthurRelative.weight hG hi ν D Q α X := by
  have hz := ArthurRelative.sub_levelProjection_mem_span hG hi (ν := ν) D Q X
  rw [← ArthurRelative.weight_eq_of_mem_corootSubspace hG hi D hν hQ Set.Subset.rfl hα hz,
    map_sub, ArthurRelative.weight_eq_zero_of_mem_rootAnnihilator hG hi ν D Q α
      (ArthurRelative.levelProjection_mem_rootAnnihilator hG hi D hν hQ X), sub_zero]

include hν in
theorem weight_qpart_of_not_mem {Q : Set (characterLattice T)} {α : characterLattice T}
    (hα : α ∈ simpleRelativeRoots i ν) (hαQ : α ∉ Q) (X : V T) :
    ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) α
        (X - ArthurRelative.levelProjection hG hi ν D Q X) = 0 := by
  rw [sub_levelProjection_eq_sum hG hi D, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := (ArthurRelative.mem_standardIndex hG hi ν).mp j.2
  have hne : ¬ α = (⟨j.1.1, j.1.2.1⟩ : relativeRoots i).1 := by
    intro he
    exact hαQ (he ▸ hj.2)
  rw [map_smul, ArthurRelative.weight_coroot hG hi D hν Set.Subset.rfl hα ⟨j.1.1, j.1.2.1⟩ hj.1]
  simp only [hne, ↓reduceIte, smul_zero]

include hi in
/-- For a Weyl-invariant inner product `C`, `2 C(v, α^∨) = α(v) C(α^∨, α^∨)`. -/
theorem two_mul_form {C : LinearMap.BilinForm ℝ (V T)}
    (hC : IsWeylInvariantCocharacterInnerProduct i C) (α : relativeRoots i) (v : V T) :
    2 * C v (D.realCoroot α) = eval T α.1 v * C (D.realCoroot α) (D.realCoroot α) := by
  let w : relativeWeylGroup i := QuotientGroup.mk (D.representative α)
  have he (x : V T) : relativeWeylRealAction i w x = x - eval T α.1 x • D.realCoroot α := by
    simpa only [eval_eq_pair] using D.real_coreflection hi.isSplitSubtorus.1 α x
  have hn : relativeWeylRealAction i w (D.realCoroot α) = -D.realCoroot α := by
    rw [he, eval_eq_pair, D.pair_root_realCoroot]
    module
  have h := hC.2.2 w v (D.realCoroot α)
  rw [he v, hn] at h
  simp only [map_sub, map_neg, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul] at h
  linarith

/-- The coroot form `q(H) = ∑_k d_k ϖ_k(H) α_k(H)` over the simple roots, for coefficients `d`. -/
def qform (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice T)
    (D : RelativeRootReflectionData i) (d : RelativeRoot.indivisibleRoots i → ℝ) (H : V T) : ℝ :=
  ∑ j ∈ ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν),
    d j * (ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) j.1 H * eval T j.1 H)

include hν in
/-- **Positivity of the coroot form.** For the coefficients `d_k = C(α_k^∨, α_k^∨)/2`, the form
`q(H) = ∑ d_k ϖ_k(H) α_k(H)` is `C(H^G, H^G)`, which dominates every `α_k(H)^2`. -/
theorem qform_dominates : ∃ (d : RelativeRoot.indivisibleRoots i → ℝ) (Λ : ℝ), (∀ k, 0 < d k) ∧
    1 ≤ Λ ∧ ∀ (H : V T), ∀ k ∈ ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν),
      eval T k.1 H ^ 2 ≤ Λ * qform hG hi ν D d H := by
  obtain ⟨C, hC⟩ := (relativeRealCoroot F G hG T i hi D).2.1
  let Θ := ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν)
  let c : RelativeRoot.indivisibleRoots i → V T := fun k => D.realCoroot ⟨k.1, k.2.1⟩
  have hnn (x : V T) : 0 ≤ C x x := by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hC.2.1 x hx).le
  have hcf (k : RelativeRoot.indivisibleRoots i) : 0 < C (c k) (c k) := by
    refine hC.2.1 _ fun h0 => ?_
    have h2 := D.pair_root_realCoroot ⟨k.1, k.2.1⟩
    change pair T _ (c k) = 2 at h2
    rw [h0, map_zero] at h2
    norm_num at h2
  refine ⟨fun k => C (c k) (c k) / 2, 1 + ∑ k ∈ Θ, 4 / C (c k) (c k),
    fun k => by have := hcf k; positivity, ?_, ?_⟩
  · have : 0 ≤ ∑ k ∈ Θ, 4 / C (c k) (c k) :=
      Finset.sum_nonneg fun k _ => by have := hcf k; positivity
    linarith
  intro H k hk
  let z := H - ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν) H
  have hev : ∀ j ∈ Θ, eval T j.1 z = eval T j.1 H := by
    intro j hj
    have hj' := ((ArthurRelative.mem_standardIndex hG hi ν).mp hj).1
    change eval T j.1 (H - _) = _
    rw [map_sub, eval_levelProjection_of_mem hG hi D hν Set.Subset.rfl hj' H, sub_zero]
  have hexp : z = ∑ j : Θ, ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) j.1 H •
      c j.1 := sub_levelProjection_eq_sum hG hi D _ H
  have hzz : C z z = ∑ j ∈ Θ, C (c j) (c j) / 2 *
      (ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) j.1 H * eval T j.1 H) := by
    have h1 : C z z = C (∑ j : Θ, ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) j.1 H •
        c j.1) z := by rw [← hexp]
    rw [h1]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [← Finset.sum_coe_sort Θ]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 := two_mul_form hi D hC ⟨j.1.1, j.1.2.1⟩ z
    change 2 * C z (c j.1) = eval T j.1.1 z * C (c j.1) (c j.1) at h2
    rw [hC.1 (c j.1) z, ← hev j.1 j.2,
      show C z (c j.1) = eval T j.1.1 z * C (c j.1) (c j.1) / 2 by linarith]
    ring
  have hk2 : eval T k.1 H ^ 2 * C (c k) (c k) / 4 ≤ C z z := by
    have h0 := hnn (z - (eval T k.1 H / 2) • c k)
    have h2 := two_mul_form hi D hC ⟨k.1, k.2.1⟩ z
    change 2 * C z (c k) = eval T k.1 z * C (c k) (c k) at h2
    rw [hev k hk] at h2
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h0
    rw [hC.1 (c k) z] at h0
    have h3 : eval T k.1 H / 2 * C z (c k) = eval T k.1 H ^ 2 * C (c k) (c k) / 4 := by
      rw [show C z (c k) = eval T k.1 H * C (c k) (c k) / 2 by linarith]
      ring
    nlinarith [h3]
  have hle : 4 / C (c k) (c k) ≤ 1 + ∑ k ∈ Θ, 4 / C (c k) (c k) := by
    have := Finset.single_le_sum (f := fun k => 4 / C (c k) (c k))
      (fun k _ => by have := hcf k; positivity) hk
    linarith
  have hq : qform hG hi ν D (fun k => C (c k) (c k) / 2) H = C z z := hzz.symm
  rw [hq]
  have hck := hcf k
  calc eval T k.1 H ^ 2 = 4 / C (c k) (c k) * (eval T k.1 H ^ 2 * C (c k) (c k) / 4) := by
        field_simp
    _ ≤ 4 / C (c k) (c k) * C z z := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (hnn z)

/-- Cauchy–Schwarz: the square of the size is at most `n^2 Λ q(H)` for `n` simple roots. -/
theorem size_sq_le {d : RelativeRoot.indivisibleRoots i → ℝ} {Λ : ℝ}
    (hpos : ∀ (H : V T), ∀ k ∈ ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν),
      eval T k.1 H ^ 2 ≤ Λ * qform hG hi ν D d H) (H : V T) :
    size hG hi ν H ^ 2 ≤
      ((ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν)).card : ℝ) ^ 2 *
        (Λ * qform hG hi ν D d H) := by
  have h1 := sq_sum_le_card_mul_sum_sq
    (s := ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν))
    (f := fun k => |eval T k.1 H|)
  have h2 : ∑ k ∈ ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν),
      |eval T k.1 H| ^ 2 ≤
        ∑ _k ∈ ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν),
          Λ * qform hG hi ν D d H :=
    Finset.sum_le_sum fun k hk => by rw [sq_abs]; exact hpos H k hk
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have hn : (0 : ℝ) ≤
      ((ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν)).card : ℝ) :=
    Nat.cast_nonneg _
  unfold size
  calc _ ≤ _ := h1
    _ ≤ _ * (_ * (Λ * qform hG hi ν D d H)) := mul_le_mul_of_nonneg_left h2 hn
    _ = _ := by ring

include hν in
/-- **The `Q`-part is bounded.** If the roots of `Q` are bounded below by `-c` on `X` and the
weights of `Q` are nonpositive on `X`, then `X - X_Q` has size at most `n^2 Λ K (∑ d) c`. -/
theorem qpart_bound {d : RelativeRoot.indivisibleRoots i → ℝ} {Λ K c : ℝ} (hΛ : 0 ≤ Λ)
    (hK : 0 ≤ K)
    (hpos : ∀ (H : V T), ∀ k ∈ ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν),
      eval T k.1 H ^ 2 ≤ Λ * qform hG hi ν D d H)
    (hKb : ∀ (H : V T) (α : characterLattice T), α ∈ simpleRelativeRoots i ν →
      |ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) α H| ≤ K * size hG hi ν H)
    (hd : ∀ k, 0 < d k)
    {Q : Set (characterLattice T)} (hQ : Q ⊆ simpleRelativeRoots i ν) (hc : 0 ≤ c) {X : V T}
    (hXc : ∀ α ∈ Q, -c ≤ eval T α X)
    (hXw : ∀ α ∈ Q, ArthurRelative.weight hG hi ν D Q α X ≤ 0) :
    size hG hi ν (X - ArthurRelative.levelProjection hG hi ν D Q X) ≤
      ((ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν)).card : ℝ) ^ 2 * Λ *
        (K * ∑ k ∈ ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν), d k) * c := by
  obtain ⟨z, hz⟩ : ∃ x : V T, x = X - ArthurRelative.levelProjection hG hi ν D Q X := ⟨_, rfl⟩
  rw [← hz]
  have hS0 := size_nonneg hG hi (ν := ν) z
  have hterm : ∀ j ∈ ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν),
      d j * (ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) j.1 z * eval T j.1 z) ≤
        d j * (K * size hG hi ν z * c) := by
    intro j hj
    have hjΔ := ((ArthurRelative.mem_standardIndex hG hi ν).mp hj).1
    refine mul_le_mul_of_nonneg_left ?_ (hd j).le
    by_cases hjQ : j.1 ∈ Q
    · have hw1 : ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) j.1 z =
          ArthurRelative.weight hG hi ν D Q j.1 X := by
        rw [hz]; exact weight_qpart_of_mem hG hi D hν hQ hjQ X
      have he1 : eval T j.1 z = eval T j.1 X := by
        rw [hz, map_sub, eval_levelProjection_of_mem hG hi D hν hQ hjQ X, sub_zero]
      have hb := hKb z j.1 hjΔ
      have hwn := hXw j.1 hjQ
      have hec := hXc j.1 hjQ
      rw [← hw1] at hwn
      rw [he1]
      have habs : -(ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) j.1 z) ≤
          K * size hG hi ν z := (neg_le_abs _).trans hb
      have h1 := mul_nonneg (neg_nonneg.mpr hwn) (by linarith : 0 ≤ eval T j.1 X + c)
      have h2 := mul_le_mul_of_nonneg_right habs hc
      linarith
    · have hw0 : ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) j.1 z = 0 := by
        rw [hz]; exact weight_qpart_of_not_mem hG hi D hν hjΔ hjQ X
      rw [hw0, zero_mul]
      exact mul_nonneg (mul_nonneg hK hS0) hc
  have hq : qform hG hi ν D d z ≤
      (K * ∑ k ∈ ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν), d k) * c *
        size hG hi ν z := by
    unfold qform
    calc _ ≤ ∑ j ∈ ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν),
          d j * (K * size hG hi ν z * c) := Finset.sum_le_sum hterm
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hsq := size_sq_le hG hi D hpos z
  have hn2 := sq_nonneg
    ((ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν)).card : ℝ)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hΛ) hn2
  have hsum : 0 ≤ ∑ k ∈ ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν), d k :=
    Finset.sum_nonneg fun k _ => (hd k).le
  have hM : 0 ≤ ((ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν)).card : ℝ) ^ 2 *
      Λ * (K * ∑ k ∈ ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν), d k) * c :=
    mul_nonneg (mul_nonneg (mul_nonneg hn2 hΛ) (mul_nonneg hK hsum)) hc
  rcases hS0.eq_or_lt with h0 | hpos'
  · rw [← h0]; exact hM
  · have h3 : size hG hi ν z * size hG hi ν z ≤
        (((ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν)).card : ℝ) ^ 2 * Λ *
          (K * ∑ k ∈ ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν), d k) * c) *
          size hG hi ν z := by
      nlinarith [hsq, h2]
    exact le_of_mul_le_mul_right h3 hpos'

end Linear

section Orbits

variable {F : Type*} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T} {θ : G ≅ G}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i) (b : BasedAction i ν θ)

omit [Mono i.hom.hom.left] in
/-- The simple roots are transported by the action of `b` on the cocharacter space. -/
theorem eval_perm_map (a : simpleRelativeRoots i ν) (u : V T) :
    eval T (b.perm a).val (cocharacterMapReal b.torus.hom u) = eval T a.val u := by
  rw [BasedAction.perm_val, eval_eq_pair, eval_eq_pair]
  exact pair_congr b.torus (TensorProduct.tmul ℤ (1 : ℝ) a.val) u

omit [Mono i.hom.hom.left] in
theorem roots_insert (o : Orbit b.perm) (I : Index b.perm) :
    roots b.perm (insert o I) = roots b.perm {o} ∪ roots b.perm I := by
  ext x
  constructor
  · rintro ⟨h, h' | h'⟩
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨h, Or.inl h'⟩
    · exact ⟨h, Or.inr h'⟩

include hν in
/-- **One step of the full weights.** If the simple roots on `v` differ from their successors
under `b` by at most `e`, the full weights differ by at most `K n e`. -/
theorem weight_step {K : ℝ} (hK : 0 ≤ K)
    (hKb : ∀ (H : V T) (α : characterLattice T), α ∈ simpleRelativeRoots i ν →
      |ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) α H| ≤ K * size hG hi ν H)
    {v : V T} {e : ℝ}
    (he : ∀ a : simpleRelativeRoots i ν, |eval T a.val v - eval T (b.perm a).val v| ≤ e)
    (a : simpleRelativeRoots i ν) :
    |ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) a.val v -
        ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) (b.perm a).val v| ≤
      K * ((ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν)).card * e) := by
  obtain ⟨u, hu_def⟩ : ∃ x : V T,
      x = v - ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν) v := ⟨_, rfl⟩
  have hu := ArthurRelative.sub_levelProjection_mem_span hG hi (ν := ν) D
    (simpleRelativeRoots i ν) v
  rw [← hu_def] at hu
  have hwu (β : characterLattice T) :
      ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) β u =
        ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) β v := by
    rw [hu_def, map_sub, ArthurRelative.weight_eq_zero_of_mem_rootAnnihilator hG hi ν D _ β
      (ArthurRelative.levelProjection_mem_rootAnnihilator hG hi D hν Set.Subset.rfl v), sub_zero]
  have heu (a' : simpleRelativeRoots i ν) : eval T a'.val u = eval T a'.val v := by
    rw [hu_def, map_sub, eval_levelProjection_of_mem hG hi D hν Set.Subset.rfl a'.property v,
      sub_zero]
  have hperm := ProjectionProof.weight_perm hG hi hν D b a hu
  have hdiff : ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) a.val v -
      ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) (b.perm a).val v =
      ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) (b.perm a).val
        (cocharacterMapReal b.torus.hom u - u) := by
    rw [map_sub, ← hwu a.val, ← hwu (b.perm a).val, ← hperm]
  rw [hdiff]
  refine (hKb _ _ (b.perm a).property).trans (mul_le_mul_of_nonneg_left ?_ hK)
  have hterm : ∀ k ∈ ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν),
      |eval T k.1 (cocharacterMapReal b.torus.hom u - u)| ≤ e := by
    intro k hk
    have hk' := ((ArthurRelative.mem_standardIndex hG hi ν).mp hk).1
    have hka : (b.perm (b.perm.symm ⟨k.1, hk'⟩)).val = k.1 := by rw [Equiv.apply_symm_apply]
    rw [← hka, map_sub, eval_perm_map b, heu, heu]
    exact he _
  unfold size
  calc _ ≤ ∑ _k ∈ ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν), e :=
        Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Orbit means.** If the full weights move by at most `E` per step of `b`, the mean over an
orbit differs from each member by at most `ord(b) E`. -/
theorem orbitWeight_close {v : V T} {E : ℝ} (hE : 0 ≤ E)
    (hstep : ∀ a : simpleRelativeRoots i ν,
      |ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) a.val v -
        ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) (b.perm a).val v| ≤ E)
    (a : simpleRelativeRoots i ν) :
    |orbitWeight hG hi D b.perm (orbit b.perm a) v -
        ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) a.val v| ≤
      orderOf b.perm * E := by
  have : Finite (simpleRelativeRoots i ν) := ((ArthurRelative.finite_relativeRoots hG hi).subset
    (simpleRelativeRoots_subset_relativeRoots i ν)).to_subtype
  have hc : ((members hG hi b.perm (orbit b.perm a)).card : ℝ) ≠ 0 :=
    ProjectionProof.card_ne hG hi b _
  have hterm : ∀ x ∈ members hG hi b.perm (orbit b.perm a),
      |ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) x v -
        ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) a.val v| ≤
          orderOf b.perm * E := by
    intro x hx
    have hx' : x ∈ simpleRelativeRoots i ν := roots_subset b.perm {orbit b.perm a}
      (by simpa only [members, Set.Finite.mem_toFinset] using hx)
    have ho := (ProjectionProof.mem_members hG hi b _ ⟨x, hx'⟩).mp hx
    have hcy : b.perm.SameCycle a ⟨x, hx'⟩ := Quotient.exact ho.symm
    rw [abs_sub_comm]
    exact abs_sub_le_of_sameCycle b.perm
      (fun t => ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) t.val v) hE hstep hcy
  have heq : orbitWeight hG hi D b.perm (orbit b.perm a) v -
      ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) a.val v =
      ((members hG hi b.perm (orbit b.perm a)).card : ℝ)⁻¹ *
        ∑ x ∈ members hG hi b.perm (orbit b.perm a),
          (ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) x v -
            ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) a.val v) := by
    rw [orbitWeight, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hc, one_mul]
  rw [heq, abs_mul, abs_inv, Nat.abs_cast]
  calc _ ≤ ((members hG hi b.perm (orbit b.perm a)).card : ℝ)⁻¹ *
        ∑ _x ∈ members hG hi b.perm (orbit b.perm a), ((orderOf b.perm : ℝ) * E) :=
      mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

include hG hi in
/-- Along one `b`-orbit of simple roots, the values of the roots at `v` drift by at most the order
of `b` times the one-step bound. -/
theorem abs_eval_sub_le_of_mem_roots {v : V T} {E : ℝ} (hE : 0 ≤ E)
    (hstep : ∀ a : simpleRelativeRoots i ν, |eval T a.val v - eval T (b.perm a).val v| ≤ E)
    (a : simpleRelativeRoots i ν) {x : characterLattice T}
    (hx : x ∈ roots b.perm {orbit b.perm a}) :
    |eval T a.val v - eval T x v| ≤ orderOf b.perm * E := by
  have : Finite (simpleRelativeRoots i ν) := ((ArthurRelative.finite_relativeRoots hG hi).subset
    (simpleRelativeRoots_subset_relativeRoots i ν)).to_subtype
  have hxΔ : x ∈ simpleRelativeRoots i ν := roots_subset b.perm {orbit b.perm a} hx
  have hxo : orbit b.perm ⟨x, hxΔ⟩ = orbit b.perm a :=
    Set.mem_singleton_iff.mp ((mem_roots b.perm _ ⟨x, hxΔ⟩).mp hx)
  have hcy : b.perm.SameCycle a ⟨x, hxΔ⟩ := Quotient.exact hxo.symm
  have h := abs_sub_le_of_sameCycle b.perm (fun t : simpleRelativeRoots i ν => eval T t.val v) hE
    hstep hcy
  exact h

end Orbits

section Coefficients

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T} {θ : G ≅ G}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i) (b : BasedAction i ν θ)

/-- **Active coefficients.** A nonzero coefficient forces `Q ⊆ Δ_I`, positivity of the roots of
`I` outside `Q` on `v_Q`, and positivity of the orbit weights outside `I` on `v`. -/
theorem active_facts {Q : Finset (characterLattice T)} {I : Index b.perm} {v : V T}
    (h : relativeCoefficient hG hi D b Q I v ≠ 0) :
    (Q : Set (characterLattice T)) ⊆ roots b.perm I ∧
    (∀ β ∈ roots b.perm I \ (Q : Set (characterLattice T)),
      0 < eval T β (ArthurRelative.levelProjection hG hi ν D Q v)) ∧
    ∀ o, o ∉ I → 0 < orbitWeight hG hi D b.perm o v := by
  have hQ : (Q : Set (characterLattice T)) ⊆ roots b.perm I := by
    by_contra hQ
    exact h (by rw [relativeCoefficient, ite_eq_right hQ])
  rw [relativeCoefficient, ite_eq_left hQ,
    ArthurRelative.tau_eq hG hi D _ (roots_subset b.perm I)] at h
  unfold TwistedParabolic.tauHat strict at h
  refine ⟨hQ, ?_, ?_⟩
  · by_contra h1
    rw [ite_eq_right h1, zero_mul] at h
    exact h rfl
  · intro o ho
    by_contra h2
    have h3 : ¬ ∀ o' : ↥(Iᶜ : Set (Orbit b.perm)), 0 < project hG hi D b.perm I v o' :=
      fun h4 => h2 (h4 ⟨o, ho⟩)
    rw [ite_eq_right h3, mul_zero] at h
    exact h rfl

/-- **Inserting an orbit.** If the roots of the orbit `o` avoid `Q` and are positive on `v_Q`,
and the weight of `o` is positive on `v`, then adding `o` to `I` does not change the
coefficient. -/
theorem coefficient_insert {Q : Finset (characterLattice T)} {I : Index b.perm} {v : V T}
    {o : Orbit b.perm} (hdisj : Disjoint (Q : Set (characterLattice T)) (roots b.perm {o}))
    (hroots : ∀ β ∈ roots b.perm {o},
      0 < eval T β (ArthurRelative.levelProjection hG hi ν D Q v))
    (hw : 0 < orbitWeight hG hi D b.perm o v) :
    relativeCoefficient hG hi D b Q I v = relativeCoefficient hG hi D b Q (insert o I) v := by
  have hr := roots_insert b o I
  have hQ : (Q : Set (characterLattice T)) ⊆ roots b.perm (insert o I) ↔
      (Q : Set (characterLattice T)) ⊆ roots b.perm I := by
    rw [hr]
    constructor
    · intro h x hx
      rcases h hx with h1 | h1
      · exact absurd h1 (Set.disjoint_left.mp hdisj hx)
      · exact h1
    · intro h x hx
      exact Or.inr (h hx)
  unfold relativeCoefficient
  by_cases hQI : (Q : Set (characterLattice T)) ⊆ roots b.perm I
  · rw [ite_eq_left hQI, ite_eq_left (hQ.mpr hQI)]
    congr 1
    · rw [ArthurRelative.tau_eq hG hi D _ (roots_subset b.perm I),
        ArthurRelative.tau_eq hG hi D _ (roots_subset b.perm (insert o I)), hr]
      refine if_congr ⟨fun h x hx => ?_, fun h x hx => h x ⟨Or.inr hx.1, hx.2⟩⟩ rfl rfl
      rcases hx.1 with h1 | h1
      · exact hroots x h1
      · exact h x ⟨h1, hx.2⟩
    · unfold TwistedParabolic.tauHat strict
      refine if_congr ⟨fun h o' => ?_, fun h o' => ?_⟩ rfl rfl
      · exact h ⟨o'.val, fun h' => o'.2 (Set.mem_insert_of_mem _ h')⟩
      · by_cases ho : o'.val = o
        · change 0 < orbitWeight hG hi D b.perm o'.val v
          rw [ho]
          exact hw
        · exact h ⟨o'.val, fun h' => (Set.mem_insert_iff.mp h').elim ho o'.2⟩
  · rw [ite_eq_right hQI, ite_eq_right (fun h => hQI (hQ.mp h))]

include hν in
/-- Positivity of the projected roots off `Q` suffices for the lower bound on Levi roots. -/
theorem levi_root_lower {T₁ p : V T} {Q : Finset (characterLattice T)} {H : V T}
    (hT : ∀ α ∈ Q, 0 < eval T α (H - T₁))
    (hw : ∀ α ∈ Q, ArthurRelative.weight hG hi ν D Q α (H - p) ≤ 0) {I : Index b.perm}
    (hτ : ∀ β ∈ roots b.perm I \ (Q : Set (characterLattice T)),
      0 < eval T β (ArthurRelative.levelProjection hG hi ν D Q (H - p))) {α : characterLattice T}
    (hα : α ∈ roots b.perm I) :
    -(size hG hi ν T₁ + size hG hi ν p + 1) ≤ eval T α H := by
  have hαΔ := roots_subset b.perm I hα
  obtain ⟨h1, -⟩ := abs_le.mp (abs_eval_le_size hG hi hαΔ T₁)
  obtain ⟨h2, -⟩ := abs_le.mp (abs_eval_le_size hG hi hαΔ p)
  have h3 := size_nonneg hG hi (ν := ν) T₁
  have h4 := size_nonneg hG hi (ν := ν) p
  by_cases hαQ : α ∈ Q
  · have h := hT α hαQ
    rw [map_sub] at h
    linarith
  · have h5 := hτ α ((Set.mem_sdiff α).mpr ⟨hα, hαQ⟩)
    have h6 := eval_sub_levelProjection_nonneg hG hi D hν hαΔ
      (Q := (Q : Set (characterLattice T))) hαQ hw
    simp only [map_sub] at h5 h6
    linarith

include hν in
/-- **Part one.** Every root in the Levi of a twisted index with nonzero coefficient is bounded
below on `H` by `-(size T₁ + size p + 1)`, where `size` is the sum of the absolute values of the
simple roots. -/
theorem part_one {T₁ p : V T} {Q : Finset (characterLattice T)} {H : V T}
    (hT : ∀ α ∈ Q, 0 < eval T α (H - T₁))
    (hw : ∀ α ∈ Q, ArthurRelative.weight hG hi ν D Q α (H - p) ≤ 0) {I : Index b.perm}
    (hI : relativeCoefficient hG hi D b Q I (H - p) ≠ 0) {α : characterLattice T}
    (hα : α ∈ roots b.perm I) :
    -(size hG hi ν T₁ + size hG hi ν p + 1) ≤ eval T α H := by
  exact levi_root_lower hG hi hν D b hT hw (active_facts hG hi D b hI).2.1 hα

include hν in
/-- Orbit selection with slack `C` in the weight inequalities. The selected orbit
has weight strictly greater than `C` and positive projected roots. -/
theorem large_orbit (T₁ p : V T) (d t₀ C : ℝ) (hC : 0 ≤ C) : ∃ B : ℝ, 0 < B ∧
    ∀ Q : Finset (characterLattice T), (Q : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν →
    ∀ H : V T, (∀ α ∈ Q, 0 < eval T α (H - T₁)) →
    (∀ α ∈ Q, ArthurRelative.weight hG hi ν D Q α (H - p) ≤ 0) →
    (∀ α : simpleRelativeRoots i ν, |eval T α.val H - eval T (b.perm α).val H| ≤ d) →
    (∃ I : Index b.perm,
      (∀ β ∈ roots b.perm I \ (Q : Set (characterLattice T)),
        0 < eval T β (ArthurRelative.levelProjection hG hi ν D Q (H - p))) ∧
      ∀ o, o ∉ I → -C ≤ orbitWeight hG hi D b.perm o (H - p)) →
    (∀ α ∈ simpleRelativeRoots i ν, |eval T α H| ≤ B) ∨
    ∃ (o : Orbit b.perm) (t : ℝ), max 1 t₀ ≤ t ∧
      Disjoint (Q : Set (characterLattice T)) (roots b.perm {o}) ∧
      (∀ α ∈ roots b.perm {o}, t ≤ eval T α H) ∧
      (∀ α ∈ simpleRelativeRoots i ν, |eval T α H| ≤ B * t) ∧
      (∀ β ∈ roots b.perm {o}, 0 < eval T β (ArthurRelative.levelProjection hG hi ν D Q (H - p))) ∧
      C < orbitWeight hG hi D b.perm o (H - p) := by
  obtain ⟨w, Λ, hw0, hΛ, hpos⟩ := qform_dominates hG hi D hν
  obtain ⟨K, hK, hKb⟩ := weight_bound hG hi D (ν := ν)
  have hK0 : (0 : ℝ) ≤ K := le_trans zero_le_one hK
  have hΛ0 : (0 : ℝ) ≤ Λ := le_trans zero_le_one hΛ
  -- the constants
  obtain ⟨n, hn⟩ : ∃ x : ℝ,
      x = ((ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν)).card : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ x : ℝ,
      x = ∑ k ∈ ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν), w k := ⟨_, rfl⟩
  obtain ⟨Sp, hSp⟩ : ∃ x : ℝ, x = size hG hi ν p := ⟨_, rfl⟩
  obtain ⟨St, hSt⟩ : ∃ x : ℝ, x = size hG hi ν T₁ := ⟨_, rfl⟩
  obtain ⟨ord, hord⟩ : ∃ x : ℝ, x = (orderOf b.perm : ℝ) := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  have hW0 : 0 ≤ W := by rw [hW]; exact Finset.sum_nonneg fun k _ => (hw0 k).le
  have hSp0 : 0 ≤ Sp := by rw [hSp]; exact size_nonneg hG hi p
  have hSt0 : 0 ≤ St := by rw [hSt]; exact size_nonneg hG hi T₁
  have hord0 : 0 ≤ ord := by rw [hord]; exact Nat.cast_nonneg _
  obtain ⟨C₁, hC₁⟩ : ∃ x : ℝ, x = n ^ 2 * Λ * (K * W) * (St + Sp) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by
    rw [hC₁]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg n) hΛ0) (mul_nonneg hK0 hW0))
      (add_nonneg hSt0 hSp0)
  obtain ⟨e₀, he₀⟩ : ∃ x : ℝ, x = |d| + 2 * Sp := ⟨_, rfl⟩
  have he₀0 : 0 ≤ e₀ := by rw [he₀]; have := abs_nonneg d; linarith
  obtain ⟨e₁, he₁⟩ : ∃ x : ℝ, x = e₀ + 2 * C₁ := ⟨_, rfl⟩
  have he₁0 : 0 ≤ e₁ := by rw [he₁]; linarith
  obtain ⟨er, her⟩ : ∃ x : ℝ, x = ord * e₁ := ⟨_, rfl⟩
  have her0 : 0 ≤ er := by rw [her]; exact mul_nonneg hord0 he₁0
  obtain ⟨ew, hew⟩ : ∃ x : ℝ, x = ord * (K * (n * e₀)) := ⟨_, rfl⟩
  have hew0 : 0 ≤ ew := by
    rw [hew]; exact mul_nonneg hord0 (mul_nonneg hK0 (mul_nonneg hn0 he₀0))
  obtain ⟨E₃, hE₃⟩ : ∃ x : ℝ, x = ew + K * C₁ + C := ⟨_, rfl⟩
  have hE₃0 : 0 ≤ E₃ := by rw [hE₃]; have := mul_nonneg hK0 hC₁0; linarith
  obtain ⟨Ds, hDs⟩ : ∃ x : ℝ, x = 1 + W := ⟨_, rfl⟩
  have hDs1 : 1 ≤ Ds := by rw [hDs]; linarith
  have hDs0 : 0 ≤ Ds := by linarith
  obtain ⟨L, hL⟩ : ∃ x : ℝ, x = n ^ 3 * Λ := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; exact mul_nonneg (pow_nonneg hn0 3) hΛ0
  obtain ⟨Lk, hLk⟩ : ∃ x : ℝ, x = L * Ds * K := ⟨_, rfl⟩
  have hLk0 : 0 ≤ Lk := by rw [hLk]; exact mul_nonneg (mul_nonneg hL0 hDs0) hK0
  have hmax := le_max_left (1 : ℝ) t₀
  obtain ⟨Z, hZ⟩ : ∃ x : ℝ, x = er + C₁ + Sp + E₃ + max 1 t₀ + 1 := ⟨_, rfl⟩
  have hZ1 : max 1 t₀ + 1 ≤ Z := by rw [hZ]; linarith
  have hLkZ : 0 ≤ Lk * Z := mul_nonneg hLk0 (by linarith)
  obtain ⟨B, hB⟩ : ∃ x : ℝ, x = 2 * Lk * Z + C₁ + Sp + 4 * Lk + 1 := ⟨_, rfl⟩
  refine ⟨B, by rw [hB]; linarith, ?_⟩
  rintro Q hQ H hT hwQ hd ⟨I, hτ, hτh⟩
  by_cases hBall : ∀ α ∈ simpleRelativeRoots i ν, |eval T α H| ≤ B
  · exact Or.inl hBall
  right
  push Not at hBall
  obtain ⟨α₀, hα₀, hα₀B⟩ := hBall
  -- the decomposition `H - p = y + z` with `y = (H - p)_Q`
  obtain ⟨y, hy⟩ : ∃ x : V T, x = ArthurRelative.levelProjection hG hi ν D Q (H - p) :=
    ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ x : V T, x = H - p - y := ⟨_, rfl⟩
  have hHyz : H = y + z + p := by rw [hz]; abel
  have hvyz : H - p = y + z := by rw [hz]; abel
  have hXc : ∀ α ∈ (Q : Set (characterLattice T)), -(St + Sp) ≤ eval T α (H - p) := by
    intro α hα
    have hαΔ := hQ hα
    have h1 := hT α hα
    obtain ⟨h2, -⟩ := abs_le.mp (abs_eval_le_size hG hi hαΔ T₁)
    obtain ⟨-, h3⟩ := abs_le.mp (abs_eval_le_size hG hi hαΔ p)
    rw [map_sub] at h1 ⊢
    rw [← hSt] at h2
    rw [← hSp] at h3
    linarith
  have hzS : size hG hi ν z ≤ C₁ := by
    have h := qpart_bound hG hi D hν hΛ0 hK0 hpos hKb hw0 hQ (add_nonneg hSt0 hSp0) hXc hwQ
    rw [← hy, ← hz, ← hn, ← hW, ← hC₁] at h
    exact h
  have hSH : size hG hi ν H ≤ size hG hi ν y + C₁ + Sp := by
    have h1 := size_add_le hG hi (ν := ν) (y + z) p
    have h2 := size_add_le hG hi (ν := ν) y z
    rw [← hHyz, ← hSp] at h1
    linarith
  obtain ⟨s, hs⟩ : ∃ x : ℝ, x = size hG hi ν y := ⟨_, rfl⟩
  rw [← hs] at hSH
  have hHB : B < size hG hi ν H := lt_of_lt_of_le hα₀B (abs_eval_le_size hG hi hα₀ H)
  have hs_big : 2 * Lk * Z + 4 * Lk + 1 < s := by rw [hB] at hHB; linarith
  have hs0 : 0 < s := by linarith
  -- at least one simple root
  have hα₀i := ArthurRelative.simpleRelativeRoots_subset_indivisibleRoots hG hi ν hα₀
  have hα₀Θ : (⟨α₀, hα₀i⟩ : RelativeRoot.indivisibleRoots i) ∈
      ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν) :=
    (ArthurRelative.mem_standardIndex hG hi ν).mpr ⟨hα₀, hα₀⟩
  have hne : (ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν)).Nonempty :=
    ⟨_, hα₀Θ⟩
  have hn1 : 1 ≤ n := by rw [hn]; exact Nat.one_le_cast.mpr (Finset.card_pos.mpr hne)
  have hL1 : 1 ≤ L := by rw [hL]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn1) hΛ
  have hLk1 : 1 ≤ Lk := by
    rw [hLk]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL1 hDs1) hK
  -- the largest term of the coroot form of `y`
  obtain ⟨k, hkΘ, hkmax⟩ := Finset.exists_max_image
    (ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν))
    (fun j => w j * (ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) j.1 y *
      eval T j.1 y)) hne
  have hk := ((ArthurRelative.mem_standardIndex hG hi ν).mp hkΘ).1
  obtain ⟨ωk, hωk⟩ : ∃ x : ℝ, x = ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) k.1 y :=
    ⟨_, rfl⟩
  obtain ⟨ek, hek⟩ : ∃ x : ℝ, x = eval T k.1 y := ⟨_, rfl⟩
  have hq : qform hG hi ν D w y ≤ n * (w k * (ωk * ek)) := by
    unfold qform
    calc _ ≤ ∑ _j ∈ ArthurRelative.standardIndex hG hi ν (simpleRelativeRoots i ν),
          w k * (ωk * ek) :=
          Finset.sum_le_sum fun j hj => by rw [hωk, hek]; exact hkmax j hj
      _ = n * (w k * (ωk * ek)) := by rw [Finset.sum_const, nsmul_eq_mul, hn]
  have hsq := size_sq_le hG hi D hpos y
  rw [← hs, ← hn] at hsq
  have hstk : s ^ 2 ≤ L * (w k * (ωk * ek)) := by
    have h1 : n ^ 2 * (Λ * qform hG hi ν D w y) ≤ n ^ 2 * (Λ * (n * (w k * (ωk * ek)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hΛ0) (sq_nonneg n)
    rw [hL]
    linarith
  have hwk0 := hw0 k
  have hwkD : w k ≤ Ds := by
    have := Finset.single_le_sum (f := w) (fun j _ => (hw0 j).le) hkΘ
    rw [← hW] at this
    rw [hDs]
    linarith
  have htk0 : 0 < w k * (ωk * ek) := by
    by_contra h
    push Not at h
    have h1 := mul_nonneg hL0 (neg_nonneg.mpr h)
    have h2 := pow_pos hs0 2
    linarith
  have hprod : 0 < ωk * ek := by
    by_contra h
    push Not at h
    have := mul_nonneg hwk0.le (neg_nonneg.mpr h)
    linarith
  have hωkb : |ωk| ≤ K * s := by rw [hωk, hs]; exact hKb y k.1 hk
  have hekb : |ek| ≤ s := by rw [hek, hs]; exact abs_eval_le_size_of_mem hG hi hkΘ y
  -- one-step estimates on `H - p`
  have hroot_v : ∀ a : simpleRelativeRoots i ν,
      |eval T a.val (H - p) - eval T (b.perm a).val (H - p)| ≤ e₀ := by
    intro a
    obtain ⟨h1, h2⟩ := abs_le.mp (hd a)
    obtain ⟨h3, h4⟩ := abs_le.mp (abs_eval_le_size hG hi a.property p)
    obtain ⟨h5, h6⟩ := abs_le.mp (abs_eval_le_size hG hi (b.perm a).property p)
    have h7 := le_abs_self d
    rw [← hSp] at h3 h4 h5 h6
    rw [abs_le, he₀]
    simp only [map_sub]
    constructor <;> linarith
  have hstep_w : ∀ a : simpleRelativeRoots i ν,
      |ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) a.val (H - p) -
        ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) (b.perm a).val (H - p)| ≤
          K * (n * e₀) := by
    intro a
    have h := weight_step hG hi hν D b hK0 hKb hroot_v a
    rwa [← hn] at h
  have hclose : |orbitWeight hG hi D b.perm (orbit b.perm ⟨k.1, hk⟩) (H - p) -
      ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) k.1 (H - p)| ≤ ew := by
    have h := orbitWeight_close hG hi D b (mul_nonneg hK0 (mul_nonneg hn0 he₀0)) hstep_w
      ⟨k.1, hk⟩
    rw [← hord, ← hew] at h
    exact h
  obtain ⟨hc1, hc2⟩ := abs_le.mp hclose
  have hωz : |ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) k.1 z| ≤ K * C₁ :=
    (hKb z k.1 hk).trans (mul_le_mul_of_nonneg_left hzS hK0)
  obtain ⟨hz1, hz2⟩ := abs_le.mp hωz
  have hωv : ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) k.1 (H - p) =
      ωk + ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) k.1 z := by
    rw [hvyz, map_add, hωk]
  have hlow : ωk - E₃ + C ≤ orbitWeight hG hi D b.perm (orbit b.perm ⟨k.1, hk⟩) (H - p) := by
    rw [hE₃]
    linarith
  -- signs of the largest term
  have hkQ : k.1 ∉ Q := by
    intro hkQ
    have h0 : ek = 0 := by
      rw [hek, hy]; exact eval_levelProjection_of_mem hG hi D hν hQ hkQ (H - p)
    rw [h0, mul_zero] at hprod
    exact lt_irrefl _ hprod
  have hpos2 : 0 < ωk ∧ 0 < ek := by
    by_cases hkI : k.1 ∈ roots b.perm I
    · have he : 0 < ek := by
        rw [hek, hy]; exact hτ k.1 ((Set.mem_sdiff k.1).mpr ⟨hkI, hkQ⟩)
      refine ⟨?_, he⟩
      by_contra h
      push Not at h
      have := mul_nonneg (neg_nonneg.mpr h) he.le
      linarith
    · have hko : orbit b.perm ⟨k.1, hk⟩ ∉ I := fun h =>
        hkI ((mem_roots b.perm I ⟨k.1, hk⟩).mpr h)
      have hpo := hτh _ hko
      have hω : 0 < ωk := by
        by_contra h
        push Not at h
        have hen : ek < 0 := by
          by_contra h'
          push Not at h'
          have := mul_nonneg (neg_nonneg.mpr h) h'
          linarith
        obtain ⟨hek1, -⟩ := abs_le.mp hekb
        have h1 : ωk * ek ≤ E₃ * s := by
          have := mul_le_mul (show -ωk ≤ E₃ by linarith) (show -ek ≤ s by linarith)
            (by linarith) hE₃0
          linarith
        have h2 : w k * (ωk * ek) ≤ Ds * (E₃ * s) := mul_le_mul hwkD h1 hprod.le hDs0
        have h3 : s * s ≤ (L * Ds * E₃) * s := by
          have := mul_le_mul_of_nonneg_left h2 hL0
          linarith
        have h4 : s ≤ L * Ds * E₃ := le_of_mul_le_mul_right h3 hs0
        have h5 : L * Ds * E₃ ≤ Lk * Z := by
          rw [hLk]
          have ha := mul_le_mul_of_nonneg_left hK (mul_nonneg (mul_nonneg hL0 hDs0) hE₃0)
          have hb := mul_le_mul_of_nonneg_left (show E₃ ≤ Z by rw [hZ]; linarith)
            (mul_nonneg (mul_nonneg hL0 hDs0) hK0)
          linarith
        linarith
      refine ⟨hω, ?_⟩
      by_contra h
      push Not at h
      have := mul_nonneg hω.le (neg_nonneg.mpr h)
      linarith
  obtain ⟨hωpos, hepos⟩ := hpos2
  -- both factors of the largest term are of the size of `s`
  have hsek : s ≤ Lk * ek := by
    have h1 : w k * (ωk * ek) ≤ Ds * (K * s * ek) := by
      have : ωk * ek ≤ K * s * ek :=
        mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) hωkb) hepos.le
      exact mul_le_mul hwkD this hprod.le hDs0
    have h2 : s * s ≤ (Lk * ek) * s := by
      have := mul_le_mul_of_nonneg_left h1 hL0
      rw [hLk]
      linarith
    exact le_of_mul_le_mul_right h2 hs0
  have hsωk : s ≤ Lk * ωk := by
    have h1 : w k * (ωk * ek) ≤ Ds * (ωk * s) := by
      have : ωk * ek ≤ ωk * s :=
        mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hekb) hωpos.le
      exact mul_le_mul hwkD this hprod.le hDs0
    have h2 : s * s ≤ (L * Ds * ωk) * s := by
      have := mul_le_mul_of_nonneg_left h1 hL0
      linarith
    have h3 := le_of_mul_le_mul_right h2 hs0
    rw [hLk]
    have := mul_le_mul_of_nonneg_left hK (mul_nonneg (mul_nonneg hL0 hDs0) hωpos.le)
    linarith
  -- the scale `t`
  have hLkpos : 0 < Lk := by linarith
  obtain ⟨t, ht⟩ : ∃ x : ℝ, x = s / (2 * Lk) := ⟨_, rfl⟩
  have hst : s = 2 * Lk * t := by
    rw [ht]
    field_simp
  have htZ : Z < t := by
    by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 2 * Lk)
    linarith
  have hek2 : 2 * t ≤ ek := by
    by_contra h
    push Not at h
    have := mul_lt_mul_of_pos_left h hLkpos
    linarith
  have hωk2 : 2 * t ≤ ωk := by
    by_contra h
    push Not at h
    have := mul_lt_mul_of_pos_left h hLkpos
    linarith
  -- one-step estimates on `y`
  have hroot_y : ∀ a : simpleRelativeRoots i ν,
      |eval T a.val y - eval T (b.perm a).val y| ≤ e₁ := by
    intro a
    have hy' : y = H - p - z := by rw [hz]; abel
    obtain ⟨h1, h2⟩ := abs_le.mp (hroot_v a)
    obtain ⟨h3, h4⟩ := abs_le.mp ((abs_eval_le_size hG hi a.property z).trans hzS)
    obtain ⟨h5, h6⟩ := abs_le.mp ((abs_eval_le_size hG hi (b.perm a).property z).trans hzS)
    rw [abs_le, he₁, hy']
    simp only [map_sub] at h1 h2 ⊢
    constructor <;> linarith
  -- the orbit of the largest term
  have horb : ∀ x ∈ roots b.perm {orbit b.perm ⟨k.1, hk⟩}, 2 * t - er ≤ eval T x y := by
    intro x hx
    have h : |eval T k.1 y - eval T x y| ≤ orderOf b.perm * e₁ :=
      abs_eval_sub_le_of_mem_roots hG hi b he₁0 hroot_y ⟨k.1, hk⟩ hx
    rw [← hord, ← her, ← hek] at h
    obtain ⟨h1, h2⟩ := abs_le.mp h
    linarith
  have hxpos : ∀ x ∈ roots b.perm {orbit b.perm ⟨k.1, hk⟩}, 0 < eval T x y := by
    intro x hx
    have := horb x hx
    linarith
  have hdisj : Disjoint (Q : Set (characterLattice T)) (roots b.perm {orbit b.perm ⟨k.1, hk⟩}) := by
    rw [Set.disjoint_left]
    intro x hxQ hxo
    have h0 : eval T x y = 0 := by
      rw [hy]; exact eval_levelProjection_of_mem hG hi D hν hQ hxQ (H - p)
    have := hxpos x hxo
    linarith
  have hins : ∀ β ∈ roots b.perm {orbit b.perm ⟨k.1, hk⟩},
      0 < eval T β (ArthurRelative.levelProjection hG hi ν D Q (H - p)) := by
    intro β hβ
    rw [← hy]
    exact hxpos β hβ
  have hwo : C < orbitWeight hG hi D b.perm (orbit b.perm ⟨k.1, hk⟩) (H - p) := by linarith
  refine ⟨orbit b.perm ⟨k.1, hk⟩, t, by linarith, hdisj, ?_, ?_,
    hins, hwo⟩
  · intro x hx
    have h1 := horb x hx
    have hxΔ := roots_subset b.perm _ hx
    obtain ⟨h2, -⟩ := abs_le.mp ((abs_eval_le_size hG hi hxΔ z).trans hzS)
    obtain ⟨h3, -⟩ := abs_le.mp (abs_eval_le_size hG hi hxΔ p)
    rw [← hSp] at h3
    have h4 : eval T x H = eval T x y + eval T x z + eval T x p := by
      rw [hHyz, map_add, map_add]
    linarith
  · intro α hα
    have h1 := abs_eval_le_size hG hi hα H
    have h2 : 0 ≤ (C₁ + Sp) * (t - 1) := mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ Lk * Z * t := mul_nonneg hLkZ (by linarith)
    have h4 : 0 ≤ Lk * t := mul_nonneg hLk0 (by linarith)
    have h5 : B * t = 2 * Lk * Z * t + (C₁ + Sp) * t + 4 * Lk * t + t := by rw [hB]; ring
    linarith

include hν in
/-- **Part two.** For a step bound `d` and a threshold `t₀` there is `B` such that, whenever each
simple root value at `H` is within `d` of the value of its successor under `b` and some
coefficient is nonzero, either all simple root values are bounded by `B`, or a whole orbit of
large roots can be added to every index without changing its coefficient. -/
theorem part_two (T₁ p : V T) (d t₀ : ℝ) : ∃ B : ℝ, 0 < B ∧
    ∀ Q : Finset (characterLattice T), (Q : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν →
    ∀ H : V T, (∀ α ∈ Q, 0 < eval T α (H - T₁)) →
    (∀ α ∈ Q, ArthurRelative.weight hG hi ν D Q α (H - p) ≤ 0) →
    (∀ α : simpleRelativeRoots i ν, |eval T α.val H - eval T (b.perm α).val H| ≤ d) →
    (∃ I, relativeCoefficient hG hi D b Q I (H - p) ≠ 0) →
    (∀ α ∈ simpleRelativeRoots i ν, |eval T α H| ≤ B) ∨
    ∃ (o : Orbit b.perm) (t : ℝ), max 1 t₀ ≤ t ∧
      Disjoint (Q : Set (characterLattice T)) (roots b.perm {o}) ∧
      (∀ α ∈ roots b.perm {o}, t ≤ eval T α H) ∧
      (∀ α ∈ simpleRelativeRoots i ν, |eval T α H| ≤ B * t) ∧
      ∀ I : Index b.perm, o ∉ I → relativeCoefficient hG hi D b Q I (H - p) =
        relativeCoefficient hG hi D b Q (insert o I) (H - p) := by
  obtain ⟨B, hB, h⟩ := large_orbit hG hi hν D b T₁ p d t₀ 0 le_rfl
  refine ⟨B, hB, ?_⟩
  rintro Q hQ H hT hwQ hd ⟨I, hI⟩
  obtain ⟨-, hτ, hτh⟩ := active_facts hG hi D b hI
  rcases h Q hQ H hT hwQ hd ⟨I, hτ, fun o ho => by rw [neg_zero]; exact (hτh o ho).le⟩ with
    hsmall | ⟨o,t,ht,hdisj,horb,hbound,hins,hwo⟩
  · exact Or.inl hsmall
  · exact Or.inr ⟨o,t,ht,hdisj,horb,hbound,fun _ _ => coefficient_insert hG hi D b hdisj hins hwo⟩
end Coefficients

end OrbitPairingProof

open OrbitPairingProof in
/-- **Orbit pairing** (`OrbitPairingStatement`): the lower bound `-(size T₁ + size p + 1)` on
the Levi roots of indices with nonzero coefficient, and the insertion of a large orbit, with `B`
depending only on `d` and `t₀` beyond the fixed data. -/
theorem orbitPairing : OrbitPairingStatement := by
  intro F _ _ G _ _ hG T i _ hi ν hν D θ _ b _ T₁ p
  refine ⟨size hG hi ν T₁ + size hG hi ν p + 1, ?_, fun d t₀ => ?_⟩
  · have h1 := size_nonneg hG hi (ν := ν) T₁
    have h2 := size_nonneg hG hi (ν := ν) p
    linarith
  obtain ⟨B, hB, hmain⟩ := part_two hG hi hν D b T₁ p d t₀
  refine ⟨B, hB, fun Q hQ H hT hw => ?_⟩
  exact ⟨fun I hI α hα => part_one hG hi hν D b hT hw hI hα,
    fun hd hex => hmain Q hQ H hT hw hd hex⟩

end Langlands.TraceFormula.GeometricKernel.Adelic
