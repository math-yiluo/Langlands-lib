import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Sign.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-! # Piecewise affine interpolation through finitely many nodes

For nodes `a 0, …, a (n - 1)` and values `b 0, …, b (n - 1)`, the function `interp n a b`
of `s` is `b 0` plus one clamped ramp per pair of consecutive nodes. It is defined for all
data. When the nodes are nondecreasing and coinciding consecutive nodes carry equal values,
it is the piecewise affine function with `interp n a b (a i) = b i` (`interp_node`), affine
between consecutive distinct nodes and constant outside `[a 0, a (n - 1)]`.

A ramp whose two nodes coincide evaluates to `0` everywhere (division by `0` is `0` in
Lean). So at coinciding consecutive nodes with different values the interpolation does not
pass through the prescribed values, and it is in general not continuous in the nodes there:
for `n = 2`, nodes `0, ε`, values `0, 1` and `s = 1`, it equals `1` for `0 < ε ≤ 1` but `0`
for `ε = 0`. Continuity in the data (`continuousWithinAt_interpPiece`,
`continuousOn_interp`) holds at every point where each pair of consecutive nodes is either
distinct or carries equal values. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Topology.SemialgebraicTriangulation.SectionLift

open Finset Filter

/-- The clamp of a real number to the unit interval `[0, 1]`. -/
def clampUnit (u : ℝ) : ℝ := max 0 (min 1 u)

theorem clampUnit_nonneg (u : ℝ) : 0 ≤ clampUnit u := le_max_left _ _

theorem clampUnit_le_one (u : ℝ) : clampUnit u ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem clampUnit_of_nonpos {u : ℝ} (hu : u ≤ 0) : clampUnit u = 0 :=
  max_eq_left (le_trans (min_le_right _ _) hu)

theorem clampUnit_of_one_le {u : ℝ} (hu : 1 ≤ u) : clampUnit u = 1 := by
  unfold clampUnit
  rw [min_eq_left hu]
  exact max_eq_right zero_le_one

theorem clampUnit_of_mem {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : clampUnit u = u := by
  unfold clampUnit
  rw [min_eq_right h1, max_eq_right h0]

theorem clampUnit_mono : Monotone clampUnit := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl h)

theorem continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

/-- For `a₀ < a₁`, the ramp from `0` to `b₁ - b₀` as `s` runs from `a₀` to `a₁`, constant
outside. For `a₀ = a₁` it is identically `0`, since division by `0` gives `0`. -/
def interpPiece (a₀ a₁ b₀ b₁ s : ℝ) : ℝ :=
  (b₁ - b₀) * clampUnit ((s - a₀) / (a₁ - a₀))

theorem interpPiece_of_le_left {a₀ a₁ b₀ b₁ s : ℝ} (ha : a₀ ≤ a₁) (hs : s ≤ a₀) :
    interpPiece a₀ a₁ b₀ b₁ s = 0 := by
  unfold interpPiece
  rw [clampUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    mul_zero]

theorem interpPiece_of_right_le {a₀ a₁ b₀ b₁ s : ℝ} (ha : a₀ ≤ a₁)
    (hb : a₀ = a₁ → b₀ = b₁) (hs : a₁ ≤ s) : interpPiece a₀ a₁ b₀ b₁ s = b₁ - b₀ := by
  unfold interpPiece
  rcases ha.lt_or_eq with h | h
  · rw [clampUnit_of_one_le, mul_one]
    rw [one_le_div (by linarith)]
    linarith
  · rw [hb h, sub_self, zero_mul]

theorem interpPiece_self (a₀ a₁ b s : ℝ) : interpPiece a₀ a₁ b b s = 0 := by
  simp [interpPiece]

theorem interpPiece_mono {a₀ a₁ b₀ b₁ : ℝ} (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁) :
    Monotone (interpPiece a₀ a₁ b₀ b₁) := by
  intro s s' h
  unfold interpPiece
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  exact clampUnit_mono (div_le_div_of_nonneg_right (by linarith) (by linarith))

theorem interpPiece_lt {a₀ a₁ b₀ b₁ s s' : ℝ} (ha : a₀ < a₁) (hb : b₀ < b₁) (hs0 : a₀ ≤ s)
    (hs1 : s < a₁) (h : s < s') : interpPiece a₀ a₁ b₀ b₁ s < interpPiece a₀ a₁ b₀ b₁ s' := by
  unfold interpPiece
  apply mul_lt_mul_of_pos_left _ (by linarith)
  have hd : 0 < a₁ - a₀ := by linarith
  rw [clampUnit_of_mem (div_nonneg (by linarith) hd.le) ((div_le_one hd).2 (by linarith))]
  exact lt_max_of_lt_right (lt_min ((div_lt_one hd).2 (by linarith))
    (div_lt_div_of_pos_right (by linarith) hd))

/-- The sum of `b 0` and the ramps between consecutive nodes `(a i, b i)`, `i < n`. When the
nodes are nondecreasing and coinciding consecutive nodes carry equal values, this is the
piecewise affine interpolation through these points (`interp_node`). -/
def interp (n : ℕ) (a b : ℕ → ℝ) (s : ℝ) : ℝ :=
  b 0 + ∑ i ∈ range (n - 1), interpPiece (a i) (a (i + 1)) (b i) (b (i + 1)) s

theorem continuous_interp (n : ℕ) (a b : ℕ → ℝ) : Continuous (interp n a b) := by
  unfold interp interpPiece
  exact continuous_const.add (continuous_finsetSum _ fun i _ => continuous_const.mul
    (continuous_clampUnit.comp ((continuous_id.sub continuous_const).div_const _)))

/-- The interpolation takes the value `b i` at the node `a i`. -/
theorem interp_node {n : ℕ} {a b : ℕ → ℝ} (ha : ∀ i j, i ≤ j → j < n → a i ≤ a j)
    (hb : ∀ i, i + 1 < n → a i = a (i + 1) → b i = b (i + 1)) {i : ℕ} (hi : i < n) :
    interp n a b (a i) = b i := by
  unfold interp
  have hterm : ∀ k ∈ range (n - 1), interpPiece (a k) (a (k + 1)) (b k) (b (k + 1)) (a i) =
      if k < i then b (k + 1) - b k else 0 := by
    intro k hk
    rw [mem_range] at hk
    have hk' : k + 1 < n := by omega
    split_ifs with h
    · exact interpPiece_of_right_le (ha _ _ (by omega) hk') (hb k hk') (ha _ _ (by omega) hi)
    · exact interpPiece_of_le_left (ha _ _ (by omega) hk') (ha _ _ (by omega) (by omega))
  rw [sum_congr rfl hterm, ← sum_filter]
  have hf : (range (n - 1)).filter (· < i) = range i := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  rw [hf, sum_range_sub (fun k => b k)]
  ring

theorem interp_strictMonoOn {n : ℕ} {a b : ℕ → ℝ} (ha : ∀ i j, i < j → j < n → a i < a j)
    (hb : ∀ i j, i < j → j < n → b i < b j) :
    StrictMonoOn (interp n a b) (Set.Icc (a 0) (a (n - 1))) := by
  intro s hs s' hs' hss'
  have hn : 1 < n := by
    by_contra h
    have h0 : n - 1 = 0 := by omega
    rw [h0] at hs'
    linarith [hs.1, hs'.2]
  have hex : ∃ k, s < a (k + 1) :=
    ⟨n - 2, by rw [show n - 2 + 1 = n - 1 by omega]; linarith [hs'.2]⟩
  classical
  have hk1 : s < a (Nat.find hex + 1) := Nat.find_spec hex
  have hk0 : a (Nat.find hex) ≤ s := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]
      exact hs.1
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
      exact not_lt.mp this
  have hkn : Nat.find hex + 1 < n := by
    have := Nat.find_min' hex (show s < a (n - 2 + 1) by
      rw [show n - 2 + 1 = n - 1 by omega]; linarith [hs'.2])
    omega
  unfold interp
  apply (add_lt_add_iff_left _).2
  apply sum_lt_sum
  · intro i hi
    rw [mem_range] at hi
    exact interpPiece_mono (ha _ _ (by omega) (by omega)).le (hb _ _ (by omega) (by omega)).le
      hss'.le
  · exact ⟨Nat.find hex, mem_range.2 (by omega),
      interpPiece_lt (ha _ _ (by omega) hkn) (hb _ _ (by omega) hkn) hk0 hk1 hss'⟩

theorem interp_node_of_strictMono {n : ℕ} {a b : ℕ → ℝ}
    (ha : ∀ i j, i < j → j < n → a i < a j) {i : ℕ} (hi : i < n) :
    interp n a b (a i) = b i := by
  refine interp_node (fun i j hij hj => ?_) (fun i hi h => ?_) hi
  · rcases hij.lt_or_eq with h | h
    · exact (ha i j h hj).le
    · rw [h]
  · exact absurd h (ha i (i + 1) (by omega) hi).ne

theorem mem_Icc_node {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i j, i < j → j < n → a i < a j) {i : ℕ}
    (hi : i < n) : a i ∈ Set.Icc (a 0) (a (n - 1)) := by
  constructor
  · rcases Nat.eq_zero_or_pos i with h | h
    · rw [h]
    · exact (ha 0 i h hi).le
  · rcases (show i ≤ n - 1 by omega).lt_or_eq with h | h
    · exact (ha i (n - 1) h (by omega)).le
    · rw [h]

/-- Between the extreme nodes, the interpolation lies above or below the value `b i`
exactly as its argument lies above or below the node `a i`. -/
theorem sign_interp_sub {n : ℕ} {a b : ℕ → ℝ} (ha : ∀ i j, i < j → j < n → a i < a j)
    (hb : ∀ i j, i < j → j < n → b i < b j) {s : ℝ} (hs : s ∈ Set.Icc (a 0) (a (n - 1)))
    {i : ℕ} (hi : i < n) :
    SignType.sign (interp n a b s - b i) = SignType.sign (s - a i) := by
  have hnode := interp_node_of_strictMono (b := b) ha hi
  have hai := mem_Icc_node ha hi
  have hmono := interp_strictMonoOn ha hb
  rcases lt_trichotomy s (a i) with h | h | h
  · have := hmono hs hai h
    rw [hnode] at this
    rw [sign_neg (by linarith), sign_neg (by linarith)]
  · rw [h, hnode, sub_self, sub_self]
  · have := hmono hai hs h
    rw [hnode] at this
    rw [sign_pos (by linarith), sign_pos (by linarith)]

/-- Every value between the extreme values is attained between the extreme nodes. -/
theorem exists_interp_eq {n : ℕ} {a b : ℕ → ℝ} (ha : ∀ i j, i < j → j < n → a i < a j)
    (hn : 0 < n) {t : ℝ} (ht : t ∈ Set.Icc (b 0) (b (n - 1))) :
    ∃ s ∈ Set.Icc (a 0) (a (n - 1)), interp n a b s = t := by
  have h0 := interp_node_of_strictMono (b := b) ha hn
  have h1 := interp_node_of_strictMono (b := b) ha (show n - 1 < n by omega)
  have hle : a 0 ≤ a (n - 1) := (mem_Icc_node ha hn).2
  rw [← h0, ← h1] at ht
  exact intermediate_value_Icc hle (continuous_interp n a b).continuousOn ht

/-- A clamped ramp depends continuously on its data at a point where it is either
nondegenerate or has equal end values. -/
theorem continuousWithinAt_interpPiece {Y : Type*} [TopologicalSpace Y]
    {A₀ A₁ B₀ B₁ S : Y → ℝ} {U : Set Y} {p : Y} (hA₀ : ContinuousWithinAt A₀ U p)
    (hA₁ : ContinuousWithinAt A₁ U p) (hB₀ : ContinuousWithinAt B₀ U p)
    (hB₁ : ContinuousWithinAt B₁ U p) (hS : ContinuousWithinAt S U p)
    (h : A₀ p = A₁ p → B₀ p = B₁ p) :
    ContinuousWithinAt (fun q => interpPiece (A₀ q) (A₁ q) (B₀ q) (B₁ q) (S q)) U p := by
  by_cases hp : A₀ p = A₁ p
  · have hB := h hp
    have h0 : interpPiece (A₀ p) (A₁ p) (B₀ p) (B₁ p) (S p) = 0 := by
      rw [hB]
      exact interpPiece_self _ _ _ _
    rw [ContinuousWithinAt, h0]
    apply squeeze_zero_norm (a := fun q => |B₁ q - B₀ q|)
    · intro q
      simp only [interpPiece, Real.norm_eq_abs, abs_mul]
      have h1 : |clampUnit ((S q - A₀ q) / (A₁ q - A₀ q))| ≤ 1 := by
        rw [abs_of_nonneg (clampUnit_nonneg _)]
        exact clampUnit_le_one _
      calc _ ≤ |B₁ q - B₀ q| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = _ := mul_one _
    · have hc : ContinuousWithinAt (fun q => |B₁ q - B₀ q|) U p := (hB₁.sub hB₀).abs
      have h2 : |B₁ p - B₀ p| = 0 := by rw [hB, sub_self, abs_zero]
      rw [ContinuousWithinAt, h2] at hc
      exact hc
  · apply ContinuousWithinAt.mul (hB₁.sub hB₀)
    exact continuous_clampUnit.continuousAt.comp_continuousWithinAt
      ((hS.sub hA₀).div (hA₁.sub hA₀) (sub_ne_zero.2 (Ne.symm hp)))

/-- The interpolation depends continuously on nodes, values and argument, on a set where
nodes and values depend continuously on a parameter and coinciding consecutive nodes carry
coinciding values. -/
theorem continuousOn_interp {X : Type*} [TopologicalSpace X] {n : ℕ} {a b : ℕ → X → ℝ}
    {T : Set X} (ha : ∀ i, ContinuousOn (a i) T) (hb : ∀ i, ContinuousOn (b i) T)
    (hab : ∀ x ∈ T, ∀ i, i + 1 < n → a i x = a (i + 1) x → b i x = b (i + 1) x) :
    ContinuousOn (fun p : X × ℝ => interp n (fun i => a i p.1) (fun i => b i p.1) p.2)
      (T ×ˢ Set.univ) := by
  intro p hp
  have hp1 : p.1 ∈ T := hp.1
  have hfst : ContinuousWithinAt Prod.fst (T ×ˢ Set.univ) p := continuousWithinAt_fst
  have hA : ∀ i, ContinuousWithinAt (fun q : X × ℝ => a i q.1) (T ×ˢ Set.univ) p :=
    fun i => ((ha i) p.1 hp1).comp hfst fun q hq => hq.1
  have hB : ∀ i, ContinuousWithinAt (fun q : X × ℝ => b i q.1) (T ×ˢ Set.univ) p :=
    fun i => ((hb i) p.1 hp1).comp hfst fun q hq => hq.1
  unfold interp
  apply ContinuousWithinAt.add (hB 0)
  apply tendsto_finsetSum
  intro i hi
  rw [mem_range] at hi
  exact continuousWithinAt_interpPiece (hA i) (hA (i + 1)) (hB i) (hB (i + 1))
    continuousWithinAt_snd (hab p.1 hp1 i (by omega))

/-- Reindexing a telescoped sum along a map that starts at `0` and moves by steps `0` or
`1`. -/
theorem sum_reindex_steps {κ : ℕ → ℕ} (h0 : κ 0 = 0) (f : ℕ → ℕ → ℝ) (hf : ∀ k, f k k = 0)
    (N : ℕ) (hstep : ∀ i, i < N → κ (i + 1) = κ i ∨ κ (i + 1) = κ i + 1) :
    ∑ i ∈ range N, f (κ i) (κ (i + 1)) = ∑ k ∈ range (κ N), f k (k + 1) := by
  induction N with
  | zero => simp [h0]
  | succ N ih =>
    rw [sum_range_succ, ih fun i hi => hstep i (by omega)]
    rcases hstep N (by omega) with h | h
    · rw [h, hf, add_zero]
    · rw [h, sum_range_succ]

/-- Interpolation through nodes and values obtained by reindexing along a map moving by
steps `0` or `1` from the first to the last index equals the original interpolation. -/
theorem interp_reindex {n n' : ℕ} {a b a' b' : ℕ → ℝ} {κ : ℕ → ℕ} (h0 : κ 0 = 0)
    (hstep : ∀ i, i + 1 < n' → κ (i + 1) = κ i ∨ κ (i + 1) = κ i + 1)
    (hlast : κ (n' - 1) = n - 1) (ha : ∀ i, i < n' → a' i = a (κ i))
    (hb : ∀ i, i < n' → b' i = b (κ i)) (hb0 : b' 0 = b 0) :
    interp n' a' b' = interp n a b := by
  funext s
  unfold interp
  rw [hb0]
  congr 1
  have hsum : ∑ i ∈ range (n' - 1), interpPiece (a' i) (a' (i + 1)) (b' i) (b' (i + 1)) s =
      ∑ i ∈ range (n' - 1), (fun k k' => interpPiece (a k) (a k') (b k) (b k') s)
        (κ i) (κ (i + 1)) := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [ha i (by omega), ha (i + 1) (by omega), hb i (by omega), hb (i + 1) (by omega)]
  rw [hsum]
  exact (sum_reindex_steps h0 (fun k k' => interpPiece (a k) (a k') (b k) (b k') s)
    (fun k => interpPiece_self _ _ _ _) (n' - 1) (fun i hi => hstep i (by omega))).trans
    (by rw [hlast])

end Langlands.Topology.SemialgebraicTriangulation.SectionLift
