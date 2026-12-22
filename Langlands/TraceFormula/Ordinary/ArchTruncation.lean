import Langlands.TraceFormula.Ordinary.ArchCutoff
import Langlands.TraceFormula.Ordinary.ArchCompactInclusion

/-! # Compact truncation in the central-character Schwartz topology -/

noncomputable section

open Filter Topology Function
open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
open Langlands.HarishChandraSchwartz
open scoped ContDiff Manifold ENNReal NNReal

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary

universe u v w t

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)

namespace Arch

section ProductRule

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
local notation "I" => 𝓘(ℝ, R.lieAlgebra)
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞

open private curve_diff smooth_line from Langlands.TraceFormula.Ordinary.Archimedean

def pointwise (f g : smooth R) : smooth R := by
  have h : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2) := contDiff_fst.mul contDiff_snd
  exact ⟨f.val * g.val, h.contMDiff.comp
    (((mem_smooth R).mp f.2).prodMk_space ((mem_smooth R).mp g.2))⟩

theorem left_pointwise (X : R.lieAlgebra) (f g : smooth R) :
    left R X (pointwise R f g) =
      pointwise R (left R X f) g + pointwise R f (left R X g) := by
  refine Subtype.ext (funext fun x => ?_)
  have h (k : smooth R) :
      DifferentiableAt ℝ (fun t : ℝ => k.val (x * R.exp (t • X))) 0 :=
    curve_diff R (q := fun p => p.1 * R.exp (p.2 • X))
      (contMDiff_fst.mul (smooth_line R X)) k x
  simpa only [zero_smul, R.exp_zero, mul_one] using! deriv_mul (h f) (h g)

theorem right_pointwise (X : R.lieAlgebra) (f g : smooth R) :
    right R X (pointwise R f g) =
      pointwise R (right R X f) g + pointwise R f (right R X g) := by
  refine Subtype.ext (funext fun x => ?_)
  have h (k : smooth R) :
      DifferentiableAt ℝ (fun t : ℝ => k.val (R.exp (t • X) * x)) 0 :=
    curve_diff R (q := fun p => R.exp (p.2 • X) * p.1)
      ((smooth_line R X).mul contMDiff_fst) k x
  simpa only [zero_smul, R.exp_zero, one_mul] using! deriv_mul (h f) (h g)

end ProductRule

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {B : Type w} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B]
    {Q : Type t} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    {π : G →* Q} {S : RealReductiveGroup B Q} (d : S.IwasawaCoordinates)

namespace Cutoff

open Langlands.RealReductive.SchwartzCutoff
open private Decays Decays.finite Decays.limit weight_shift from
  Langlands.Representation.RealReductive.SchwartzCompactApproximation

variable {R}

private theorem decay_add (Ξ σ : G → ℝ) (i : Words R × ℝ≥0) {f g : ℕ → smooth R}
    (hf : Decays fun n => bound R Ξ σ i (f n))
    (hg : Decays fun n => bound R Ξ σ i (g n)) :
    Decays fun n => bound R Ξ σ i (f n + g n) := by
  obtain ⟨C, hC, u⟩ := hf
  obtain ⟨D, hD, v⟩ := hg
  refine ⟨C + D, ENNReal.add_lt_top.mpr ⟨hC, hD⟩, fun n => ?_⟩
  rw [mul_add]
  exact (bound_add R Ξ σ i (f n) (g n)).trans (add_le_add (u n) (v n))

private theorem mixed_append_left (l : List R.lieAlgebra) (X : R.lieAlgebra) (f : smooth R) :
    mixed R (l ++ [X], []) f = mixed R (l, []) (left R X f) := by
  induction l with
  | nil => rfl
  | cons Y l ih => exact congrArg (left R Y) ih

private theorem mixed_append_right (l r : List R.lieAlgebra) (X : R.lieAlgebra) (f : smooth R) :
    mixed R (l, r ++ [X]) f = mixed R (l, r) (right R X f) := by
  induction l with
  | cons Y l ih => exact congrArg (left R Y) ih
  | nil =>
    induction r with
    | nil => rfl
    | cons Y r ih => exact congrArg (right R Y) ih

variable {a : ℕ → ℝ} (hc : Continuous π)
  (ha : ∀ n : ℕ, ∀ g, S.cartanLength (π g) ≤ n → ‖scaled S (a n) (π g)‖ < 1)

local notation "Ξ" => sphericalXi d ∘ π
local notation "σ" => S.cartanLength ∘ π

include ha in
private theorem decay_empty (s : ℝ≥0) {k : smooth R}
    (hk : bound R (Ξ) (σ) (([], []), s + 1) k < ⊤)
    {e : ℕ → smooth R} (he : IsError R S π a e) :
    Decays fun n => bound R (Ξ) (σ) (([], []), s) (pointwise R (e n) k) := by
  obtain ⟨M, hM, hbound⟩ := he.bounded
  refine ⟨M * bound R (Ξ) (σ) (([], []), s + 1) k, ENNReal.mul_lt_top hM hk, fun n => ?_⟩
  change nu (Ξ) (σ) s ((e n).val * k.val) ≤
    ENNReal.ofReal ((1 + (n : ℝ))⁻¹) * (M * nu (Ξ) (σ) ((s : ℝ) + 1) k.val)
  refine iSup_le fun g => ?_
  rw [Pi.mul_apply, enorm_mul]
  rcases le_or_gt ((σ) g) (n : ℝ) with hg | hg
  · rw [he.zero n g (ha n g hg), enorm_zero, zero_mul, zero_mul]
    exact bot_le
  calc
    _ ≤ M * ‖k.val g‖ₑ * (ENNReal.ofReal ((1 + (n : ℝ))⁻¹) *
        weight (Ξ) (σ) ((s : ℝ) + 1) g) :=
      mul_le_mul' (mul_le_mul' (hbound n g) le_rfl) (weight_shift (Ξ) (σ) s g n hg)
    _ = ENNReal.ofReal ((1 + (n : ℝ))⁻¹) *
        (M * (‖k.val g‖ₑ * weight (Ξ) (σ) ((s : ℝ) + 1) g)) := by ac_rfl
    _ ≤ _ := by gcongr; exact enorm_mul_weight_le_nu k.val g

include ha hc in
private theorem decay_left (s : ℝ≥0) (l : List R.lieAlgebra) {k : smooth R}
    (hk : ∀ L, bound R (Ξ) (σ) ((L, []), s + 1) k < ⊤)
    {e : ℕ → smooth R} (he : IsError R S π a e) :
    Decays fun n => bound R (Ξ) (σ) ((l, []), s) (pointwise R (e n) k) := by
  induction l using List.reverseRecOn generalizing k e with
  | nil => exact decay_empty d ha s (hk []) he
  | append_singleton l X ih =>
    have hk' (L) : bound R (Ξ) (σ) ((L, []), s + 1) (left R X k) < ⊤ := by
      simpa only [bound, mixed_append_left] using hk (L ++ [X])
    have h := decay_add (Ξ) (σ) ((l, []), s) (ih hk (he.left hc X)) (ih hk' he)
    simpa only [bound, mixed_append_left, left_pointwise] using h

include ha hc in
private theorem decay_mixed (s : ℝ≥0) (l r : List R.lieAlgebra) {k : smooth R}
    (hk : ∀ L M, bound R (Ξ) (σ) ((L, M), s + 1) k < ⊤)
    {e : ℕ → smooth R} (he : IsError R S π a e) :
    Decays fun n => bound R (Ξ) (σ) ((l, r), s) (pointwise R (e n) k) := by
  induction r using List.reverseRecOn generalizing k e with
  | nil => exact decay_left d hc ha s l (fun L => hk L []) he
  | append_singleton r X ih =>
    have hk' (L M) : bound R (Ξ) (σ) ((L, M), s + 1) (right R X k) < ⊤ := by
      simpa only [bound, mixed_append_right] using hk L (M ++ [X])
    have h := decay_add (Ξ) (σ) ((l, r), s) (ih hk (he.right hc X)) (ih hk' he)
    simpa only [bound, mixed_append_right, right_pointwise] using h

include ha hc in
theorem tendsto_error (i : Words R × ℝ≥0) {k : smooth R}
    (hk : ∀ j, bound R (Ξ) (σ) j k < ⊤)
    {e : ℕ → smooth R} (he : IsError R S π a e) :
    Tendsto (fun n => (bound R (Ξ) (σ) i (pointwise R (e n) k)).toReal) atTop (𝓝 0) := by
  obtain ⟨⟨l, r⟩, s⟩ := i
  have h := decay_mixed d hc ha s l r (k := k) (fun _ _ => hk _) he
  exact (ENNReal.tendsto_toReal_zero_iff (fun n => (Decays.finite h n).ne)).mpr (Decays.limit h)

end Cutoff

variable {Z : Subgroup G} (ζ : Z →* Circle)

local notation "D" => archSchwartz R Z ζ π d
local notation "A₀" => archCompact R Z ζ

/-- Multiplication by `1 - e`, for a smooth invariant error with compactly supported
complement modulo `Z`. -/
def truncate (e : smooth R) (hinv : ∀ (z : Z) (x : G), e.val (z.val * x) = e.val x)
    (hcmp : CompactModulo Z (fun x => 1 - e.val x)) :
    (D).Tests →ₗ[ℂ] (A₀).Tests := by
  let L : (D).Tests →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun f x => (1 - e.val x) * f x
      map_add' := fun f g => funext fun x => mul_add _ (f x) (g x)
      map_smul' := fun c f => funext fun x => mul_left_comm _ c (f x) }
  refine L.codRestrict (A₀).carrier ?_
  intro f
  obtain ⟨hf, hs, _⟩ := TestModel.mem f
  obtain ⟨C, hC, hc⟩ := hcmp
  refine ⟨?_, ?_, C, hC, fun x hx => hc x (left_ne_zero_of_mul hx)⟩
  · let k : smooth R := ⟨_, hs⟩
    have h := (k - pointwise R e k).property
    have heq : L f = (k - pointwise R e k).val := by
      funext x
      change (1 - e.val x) * f x = f x - e.val x * f x
      rw [sub_mul, one_mul]
    exact heq.symm ▸ h
  · intro z x
    change (1 - e.val (z.val * x)) * f (z.val * x) = _ * ((1 - e.val x) * f x)
    rw [hinv, hf z x, mul_left_comm]

@[simp] theorem truncate_apply (e : smooth R) (hinv hcmp) (f : (D).Tests) (x : G) :
    truncate R d ζ e hinv hcmp f x = (1 - e.val x) * f x := rfl

variable (hZ : Z ≤ Subgroup.center G) (hc : Continuous π) (hk : π.ker = Z)

/-- There is a single sequence of linear compact truncations converging to the
identity at every test in the full Schwartz topology. -/
theorem exists_truncation (ho : IsOpenMap π) (hs : Surjective π) :
    ∃ T : ℕ → (D).Tests →ₗ[ℂ] (A₀).Tests, ∀ f,
      Tendsto (fun n => archCompactInclusion R ζ d hZ hc hk (T n f)) atTop (𝓝 f) := by
  obtain ⟨a, e, he, ha, hcmp⟩ := Cutoff.exists_error R S hc ho hs hk
  have hi (n : ℕ) (z : Z) (x : G) : (e n).val (z.val * x) = (e n).val x :=
    he.invariant n z.val x (MonoidHom.mem_ker.mp (hk.symm ▸ z.property))
  let T (n : ℕ) : (D).Tests →ₗ[ℂ] (A₀).Tests := truncate R d ζ (e n) (hi n) (hcmp n)
  let j := archCompactInclusion R ζ d hZ hc hk
  refine ⟨T, fun f => ((archSchwartz_withSeminorms R Z ζ π d).tendsto_nhds _ _).mpr ?_⟩
  intro i ε hε
  let L : (D).Tests →ₗ[ℂ] smooth R :=
    asSmooth R Z ζ (sphericalXi d ∘ π) (S.cartanLength ∘ π)
  have hb (i) : bound R (sphericalXi d ∘ π) (S.cartanLength ∘ π) i (L f) < ⊤ :=
    lt_top_iff_ne_top.mpr (bound_ne_top R Z ζ _ _ i f)
  have hlim := Cutoff.tendsto_error d hc ha i hb he
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
  have heq : L (f - j (T n f)) = pointwise R (e n) (L f) := by
    refine Subtype.ext (funext fun x => ?_)
    change f x - (1 - (e n).val x) * f x = (e n).val x * f x
    rw [sub_mul, one_mul, sub_sub_cancel]
  rw [← neg_sub, map_neg_eq_map]
  change (bound R (sphericalXi d ∘ π) (S.cartanLength ∘ π) i (L (f - j (T n f)))).toReal < ε
  rw [heq]
  exact hn

theorem denseRange_archCompactInclusion (ho : IsOpenMap π) (hs : Surjective π) :
    DenseRange (archCompactInclusion R ζ d hZ hc hk) := by
  obtain ⟨T, hT⟩ := exists_truncation R d ζ hZ hc hk ho hs
  exact fun f => mem_closure_of_tendsto (hT f) (Eventually.of_forall fun n => ⟨T n f, rfl⟩)

end Arch

end Langlands.TraceFormula.Ordinary
