import Langlands.TraceFormula.Ordinary.ArchProductHecke
import Langlands.TraceFormula.Ordinary.ArchTruncation

/-! # Truncation of two-factor archimedean Schwartz tests -/

noncomputable section

open Filter Topology Function
open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
open Langlands.HarishChandraSchwartz
open scoped ContDiff Manifold ENNReal NNReal

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary

universe u v w t a b c e

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)
  {B : Type w} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace B] [IsModuleTopology ℝ B]
  {H : Type t} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (T : RealReductiveGroup B H)

namespace ArchProduct

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "J" => 𝓘(ℝ, T.lieAlgebra)
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : ChartedSpace T.lieAlgebra H := T.expChartedSpace

/-- Multiplication by a smooth function of the first variable. -/
def scale (e : Arch.smooth R) (f : smooth R T) : smooth R T := by
  have h : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2) := contDiff_fst.mul contDiff_snd
  exact ⟨fun x => e.val x.1 * f.val x, h.contMDiff.comp
    ((((Arch.mem_smooth R).mp e.property).comp contMDiff_fst).prodMk_space
      ((mem_smooth R T).mp f.property))⟩

@[simp] theorem scale_val (e : Arch.smooth R) (f : smooth R T) (x : G × H) :
    (scale R T e f).val x = e.val x.1 * f.val x := rfl

theorem slice_scale (y : H) (e : Arch.smooth R) (f : smooth R T) :
    slice R T y (scale R T e f) = Arch.pointwise R e (slice R T y f) := rfl

theorem slice_first (y : H) (p : Arch.Words R) (f : smooth R T) :
    slice R T y (first R T p f) = Arch.mixed R p (slice R T y f) := rfl

theorem first_nil (f : smooth R T) : first R T ([], []) f = f := rfl

private theorem mixed_append_left (l : List R.lieAlgebra) (X : R.lieAlgebra) (f : Arch.smooth R) :
    Arch.mixed R (l ++ [X], []) f = Arch.mixed R (l, []) (Arch.left R X f) := by
  induction l with
  | nil => rfl
  | cons Y l ih => exact congrArg (Arch.left R Y) ih

private theorem mixed_append_right (l r : List R.lieAlgebra) (X : R.lieAlgebra)
    (f : Arch.smooth R) :
    Arch.mixed R (l, r ++ [X]) f = Arch.mixed R (l, r) (Arch.right R X f) := by
  induction l with
  | cons Y l ih => exact congrArg (Arch.left R Y) ih
  | nil =>
    induction r with
    | nil => rfl
    | cons Y r ih => exact congrArg (Arch.right R Y) ih

theorem first_append_left (l : List R.lieAlgebra) (X : R.lieAlgebra) (f : smooth R T) :
    first R T (l ++ [X], []) f = first R T (l, []) (first R T ([X], []) f) := by
  refine Subtype.ext (funext fun x => ?_)
  change (Arch.mixed R (l ++ [X], []) (slice R T x.2 f)).val x.1 =
    (Arch.mixed R (l, []) (slice R T x.2 (first R T ([X], []) f))).val x.1
  rw [slice_first, mixed_append_left]
  rfl

theorem first_append_right (l r : List R.lieAlgebra) (X : R.lieAlgebra) (f : smooth R T) :
    first R T (l, r ++ [X]) f = first R T (l, r) (first R T ([], [X]) f) := by
  refine Subtype.ext (funext fun x => ?_)
  change (Arch.mixed R (l, r ++ [X]) (slice R T x.2 f)).val x.1 =
    (Arch.mixed R (l, r) (slice R T x.2 (first R T ([], [X]) f))).val x.1
  rw [slice_first, mixed_append_right]
  rfl

/-- The product rule for a left invariant derivative in the first variable. -/
theorem first_scale_left (X : R.lieAlgebra) (e : Arch.smooth R) (f : smooth R T) :
    first R T ([X], []) (scale R T e f) =
      scale R T (Arch.left R X e) f + scale R T e (first R T ([X], []) f) := by
  refine Subtype.ext (funext fun x => ?_)
  change (Arch.left R X (slice R T x.2 (scale R T e f))).val x.1 = _
  rw [slice_scale, Arch.left_pointwise]
  rfl

/-- The product rule for a right invariant derivative in the first variable. -/
theorem first_scale_right (X : R.lieAlgebra) (e : Arch.smooth R) (f : smooth R T) :
    first R T ([], [X]) (scale R T e f) =
      scale R T (Arch.right R X e) f + scale R T e (first R T ([], [X]) f) := by
  refine Subtype.ext (funext fun x => ?_)
  change (Arch.right R X (slice R T x.2 (scale R T e f))).val x.1 = _
  rw [slice_scale, Arch.right_pointwise]
  rfl

/-- The derivatives in the second variable, written on the original order of factors. -/
def inner (q : Arch.Words T) (f : smooth R T) : smooth R T :=
  swap T R (first T R q (swap R T f))

theorem mixed_eq (p : Arch.Words R) (q : Arch.Words T) (f : smooth R T) :
    mixed R T p q f = first R T p (inner R T q f) := rfl

/-- Derivatives in the second variable commute with multiplication by a function of the
first variable. -/
theorem inner_scale (q : Arch.Words T) (e : Arch.smooth R) (f : smooth R T) :
    inner R T q (scale R T e f) = scale R T e (inner R T q f) := by
  refine Subtype.ext (funext fun x => ?_)
  have hs : slice T R x.1 (swap R T (scale R T e f)) = e.val x.1 • slice T R x.1 (swap R T f) :=
    rfl
  change (Arch.mixed T q (slice T R x.1 (swap R T (scale R T e f)))).val x.2 =
    e.val x.1 * (Arch.mixed T q (slice T R x.1 (swap R T f))).val x.2
  rw [hs, map_smul]
  rfl

section Decay

open private Decays Decays.finite Decays.limit weight_shift from
  Langlands.Representation.RealReductive.SchwartzCompactApproximation

variable {B' : Type c} [Ring B'] [Algebra ℝ B'] [FiniteDimensional ℝ B']
  [TopologicalSpace B'] [IsModuleTopology ℝ B']
  {Q : Type b} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  (π : G →* Q) {S : RealReductiveGroup B' Q} (d : S.IwasawaCoordinates)
  {Ω : Type*} (Φ : smooth R T →+ (Ω → ℂ)) (κ : Ω → G) (V : Ω → ℝ≥0∞)

/-- The weighted supremum after an additive operation `Φ`, with the spherical weight of the
first factor read through `κ` and a further weight `V`. -/
def cutBound (r : ℝ) (f : smooth R T) : ℝ≥0∞ :=
  ⨆ o, ‖Φ f o‖ₑ * (weight (sphericalXi d ∘ π) (S.cartanLength ∘ π) r (κ o) * V o)

variable {R T π d Φ κ V}

private theorem cutBound_add (r : ℝ) (f g : smooth R T) :
    cutBound R T π d Φ κ V r (f + g) ≤ cutBound R T π d Φ κ V r f + cutBound R T π d Φ κ V r g := by
  unfold cutBound
  refine iSup_le fun o => ?_
  rw [Φ.map_add, Pi.add_apply]
  calc
    _ ≤ (‖Φ f o‖ₑ + ‖Φ g o‖ₑ) *
        (weight (sphericalXi d ∘ π) (S.cartanLength ∘ π) r (κ o) * V o) :=
      by gcongr; exact enorm_add_le _ _
    _ = _ := add_mul _ _ _
    _ ≤ _ := add_le_add
      (le_iSup (fun o => ‖Φ f o‖ₑ *
        (weight (sphericalXi d ∘ π) (S.cartanLength ∘ π) r (κ o) * V o)) o)
      (le_iSup (fun o => ‖Φ g o‖ₑ *
        (weight (sphericalXi d ∘ π) (S.cartanLength ∘ π) r (κ o) * V o)) o)

private theorem decay_add (r : ℝ) {f g : ℕ → smooth R T}
    (hf : Decays fun n => cutBound R T π d Φ κ V r (f n))
    (hg : Decays fun n => cutBound R T π d Φ κ V r (g n)) :
    Decays fun n => cutBound R T π d Φ κ V r (f n + g n) := by
  obtain ⟨C, hC, u⟩ := hf
  obtain ⟨D, hD, v⟩ := hg
  refine ⟨C + D, ENNReal.add_lt_top.mpr ⟨hC, hD⟩, fun n => ?_⟩
  rw [mul_add]
  exact (cutBound_add r (f n) (g n)).trans (add_le_add (u n) (v n))

variable {a : ℕ → ℝ} (hc : Continuous π)
  (ha : ∀ n : ℕ, ∀ g, S.cartanLength (π g) ≤ n → ‖Arch.Cutoff.scaled S (a n) (π g)‖ < 1)
  (hΦ : ∀ (e : Arch.smooth R) (f : smooth R T) o, Φ (scale R T e f) o = e.val (κ o) * Φ f o)

include ha hΦ in
private theorem decay_nil (r : ℝ≥0) {k : smooth R T}
    (hk : cutBound R T π d Φ κ V ((r : ℝ) + 1) k < ⊤)
    {e : ℕ → Arch.smooth R} (he : Arch.Cutoff.IsError R S π a e) :
    Decays fun n => cutBound R T π d Φ κ V r (scale R T (e n) k) := by
  obtain ⟨M, hM, hbound⟩ := he.bounded
  refine ⟨M * cutBound R T π d Φ κ V ((r : ℝ) + 1) k, ENNReal.mul_lt_top hM hk, fun n => ?_⟩
  refine iSup_le fun o => ?_
  rw [hΦ, enorm_mul]
  rcases le_or_gt (S.cartanLength (π (κ o))) (n : ℝ) with hg | hg
  · rw [he.zero n (κ o) (ha n (κ o) hg), enorm_zero, zero_mul, zero_mul]
    exact bot_le
  calc
    _ ≤ M * ‖Φ k o‖ₑ * ((ENNReal.ofReal ((1 + (n : ℝ))⁻¹) *
        weight (sphericalXi d ∘ π) (S.cartanLength ∘ π) ((r : ℝ) + 1) (κ o)) * V o) :=
      mul_le_mul' (mul_le_mul' (hbound n (κ o)) le_rfl)
        (mul_le_mul' (weight_shift _ _ (r : ℝ) (κ o) n hg) le_rfl)
    _ = ENNReal.ofReal ((1 + (n : ℝ))⁻¹) * (M * (‖Φ k o‖ₑ *
        (weight (sphericalXi d ∘ π) (S.cartanLength ∘ π) ((r : ℝ) + 1) (κ o) * V o))) := by
      ac_rfl
    _ ≤ _ := by
      gcongr
      exact le_iSup (fun o => ‖Φ k o‖ₑ * (weight (sphericalXi d ∘ π) (S.cartanLength ∘ π)
        ((r : ℝ) + 1) (κ o) * V o)) o

include ha hc hΦ in
private theorem decay_left (r : ℝ≥0) (l : List R.lieAlgebra) {k : smooth R T}
    (hk : ∀ L, cutBound R T π d Φ κ V ((r : ℝ) + 1) (first R T (L, []) k) < ⊤)
    {e : ℕ → Arch.smooth R} (he : Arch.Cutoff.IsError R S π a e) :
    Decays fun n => cutBound R T π d Φ κ V r (first R T (l, []) (scale R T (e n) k)) := by
  induction l using List.reverseRecOn generalizing k e with
  | nil =>
    simp only [first_nil] at hk ⊢
    exact decay_nil ha hΦ r (hk []) he
  | append_singleton l X ih =>
    have hk' (L : List R.lieAlgebra) :
        cutBound R T π d Φ κ V ((r : ℝ) + 1) (first R T (L, []) (first R T ([X], []) k)) < ⊤ := by
      simpa only [first_append_left] using hk (L ++ [X])
    have h := decay_add (r : ℝ) (ih hk (he.left hc X)) (ih hk' he)
    simpa only [first_append_left, first_scale_left, map_add] using h

include ha hc hΦ in
private theorem decay_mixed (r : ℝ≥0) (l m : List R.lieAlgebra) {k : smooth R T}
    (hk : ∀ L M, cutBound R T π d Φ κ V ((r : ℝ) + 1) (first R T (L, M) k) < ⊤)
    {e : ℕ → Arch.smooth R} (he : Arch.Cutoff.IsError R S π a e) :
    Decays fun n => cutBound R T π d Φ κ V r (first R T (l, m) (scale R T (e n) k)) := by
  induction m using List.reverseRecOn generalizing k e with
  | nil => exact decay_left hc ha hΦ r l (fun L => hk L []) he
  | append_singleton m X ih =>
    have hk' (L M : List R.lieAlgebra) :
        cutBound R T π d Φ κ V ((r : ℝ) + 1) (first R T (L, M) (first R T ([], [X]) k)) < ⊤ := by
      simpa only [first_append_right] using hk L (M ++ [X])
    have h := decay_add (r : ℝ) (ih hk (he.right hc X)) (ih hk' he)
    simpa only [first_append_right, first_scale_right, map_add] using h

include ha hc hΦ in
/-- Multiplying by the errors of a cutoff family drives every weighted supremum to zero,
assuming finiteness one power of the length higher. -/
theorem tendsto_cutBound (r : ℝ≥0) (p : Arch.Words R) {k : smooth R T}
    (hk : ∀ P, cutBound R T π d Φ κ V ((r : ℝ) + 1) (first R T P k) < ⊤)
    {e : ℕ → Arch.smooth R} (he : Arch.Cutoff.IsError R S π a e) :
    (∀ n, cutBound R T π d Φ κ V r (first R T p (scale R T (e n) k)) < ⊤) ∧
      Tendsto (fun n => (cutBound R T π d Φ κ V r (first R T p (scale R T (e n) k))).toReal)
        atTop (𝓝 0) := by
  obtain ⟨l, m⟩ := p
  have h := decay_mixed hc ha hΦ r l m (k := k) (fun L M => hk (L, M)) he
  exact ⟨Decays.finite h,
    (ENNReal.tendsto_toReal_zero_iff (fun n => (Decays.finite h n).ne)).mpr (Decays.limit h)⟩

end Decay

/-- Multiplication by a smooth function of the second variable. -/
def scaleSecond (e : Arch.smooth T) (f : smooth R T) : smooth R T :=
  swap T R (scale T R e (swap R T f))

@[simp] theorem scaleSecond_val (e : Arch.smooth T) (f : smooth R T) (x : G × H) :
    (scaleSecond R T e f).val x = e.val x.2 * f.val x := rfl

section Apply

variable {B' : Type c} [Ring B'] [Algebra ℝ B'] [FiniteDimensional ℝ B']
  [TopologicalSpace B'] [IsModuleTopology ℝ B']
  {Q : Type b} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {π : G →* Q} {S : RealReductiveGroup B' Q} (d : S.IwasawaCoordinates)
  {B'' : Type e} [Ring B''] [Algebra ℝ B''] [FiniteDimensional ℝ B'']
  [TopologicalSpace B''] [IsModuleTopology ℝ B'']
  {P : Type a} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {ρ : H →* P} {U : RealReductiveGroup B'' P} (k : U.IwasawaCoordinates)

/-- Cutoff errors in the first variable drive every product seminorm to zero. -/
theorem tendsto_bound_scale {a : ℕ → ℝ} (hc : Continuous π)
    (ha : ∀ n : ℕ, ∀ g, S.cartanLength (π g) ≤ n → ‖Arch.Cutoff.scaled S (a n) (π g)‖ < 1)
    {e : ℕ → Arch.smooth R} (he : Arch.Cutoff.IsError R S π a e) (Ψ τ : H → ℝ)
    {f : smooth R T}
    (hf : ∀ i, bound R T (sphericalXi d ∘ π) (S.cartanLength ∘ π) Ψ τ i f < ⊤)
    (i : Index R T) :
    (∀ n, bound R T (sphericalXi d ∘ π) (S.cartanLength ∘ π) Ψ τ i (scale R T (e n) f) < ⊤) ∧
      Tendsto (fun n =>
        (bound R T (sphericalXi d ∘ π) (S.cartanLength ∘ π) Ψ τ i (scale R T (e n) f)).toReal)
        atTop (𝓝 0) := by
  obtain ⟨⟨p, r⟩, ⟨q, s⟩⟩ := i
  let Φ : smooth R T →+ (G × H → ℂ) := (smooth R T).subtype.toAddMonoidHom
  let V : G × H → ℝ≥0∞ := fun x => weight Ψ τ s x.2
  have h := tendsto_cutBound hc ha (Φ := Φ) (κ := Prod.fst) (V := V) (fun _ _ _ => rfl) r p
    (k := inner R T q f) (fun P' => by
      have hb := hf ((P', r + 1), (q, s))
      change cutBound R T π d Φ Prod.fst V ((r + 1 : ℝ≥0) : ℝ)
        (first R T P' (inner R T q f)) < ⊤ at hb
      simpa only [NNReal.coe_add, NNReal.coe_one] using hb) he
  have hi (n : ℕ) : bound R T (sphericalXi d ∘ π) (S.cartanLength ∘ π) Ψ τ ((p, r), (q, s))
      (scale R T (e n) f) = cutBound R T π d Φ Prod.fst V r
        (first R T p (scale R T (e n) (inner R T q f))) := by
    rw [← inner_scale]
    rfl
  simp only [hi]
  exact h

/-- Cutoff errors in the second variable drive every product seminorm to zero. -/
theorem tendsto_bound_scaleSecond {a : ℕ → ℝ} (hc : Continuous ρ)
    (ha : ∀ n : ℕ, ∀ g, U.cartanLength (ρ g) ≤ n → ‖Arch.Cutoff.scaled U (a n) (ρ g)‖ < 1)
    {e : ℕ → Arch.smooth T} (he : Arch.Cutoff.IsError T U ρ a e) {f : smooth R T}
    (hf : ∀ i, bound R T (sphericalXi d ∘ π) (S.cartanLength ∘ π) (sphericalXi k ∘ ρ)
      (U.cartanLength ∘ ρ) i f < ⊤)
    (i : Index R T) :
    (∀ n, bound R T (sphericalXi d ∘ π) (S.cartanLength ∘ π) (sphericalXi k ∘ ρ)
      (U.cartanLength ∘ ρ) i (scaleSecond R T (e n) f) < ⊤) ∧
      Tendsto (fun n => (bound R T (sphericalXi d ∘ π) (S.cartanLength ∘ π) (sphericalXi k ∘ ρ)
        (U.cartanLength ∘ ρ) i (scaleSecond R T (e n) f)).toReal) atTop (𝓝 0) := by
  obtain ⟨⟨p, r⟩, ⟨q, s⟩⟩ := i
  let Φ : smooth T R →+ (G × H → ℂ) :=
    ((smooth R T).subtype.comp ((first R T p).comp (swap T R))).toAddMonoidHom
  let V : G × H → ℝ≥0∞ := fun x => weight (sphericalXi d ∘ π) (S.cartanLength ∘ π) r x.1
  have heq (s' : ℝ≥0) (q' : Arch.Words T) (g : smooth R T) :
      bound R T (sphericalXi d ∘ π) (S.cartanLength ∘ π) (sphericalXi k ∘ ρ)
        (U.cartanLength ∘ ρ) ((p, r), (q', s')) g =
        cutBound T R ρ k Φ Prod.snd V s' (first T R q' (swap R T g)) := by
    unfold bound cutBound
    refine iSup_congr fun x => ?_
    rw [mul_comm (weight (sphericalXi d ∘ π) _ _ _)]
    rfl
  have hΦ (e' : Arch.smooth T) (g : smooth T R) (x : G × H) :
      Φ (scale T R e' g) x = e'.val x.2 * Φ g x := by
    have hs : slice R T x.2 (swap T R (scale T R e' g)) =
        e'.val x.2 • slice R T x.2 (swap T R g) := rfl
    change (Arch.mixed R p (slice R T x.2 (swap T R (scale T R e' g)))).val x.1 =
      e'.val x.2 * (Arch.mixed R p (slice R T x.2 (swap T R g))).val x.1
    rw [hs, map_smul]
    rfl
  have h := tendsto_cutBound hc ha (Φ := Φ) (κ := Prod.snd) (V := V) hΦ s q
    (k := swap R T f) (fun Q' => by
      have hb := hf ((p, r), (Q', s + 1))
      rw [heq] at hb
      simpa only [NNReal.coe_add, NNReal.coe_one] using hb) he
  simp only [heq]
  exact h

end Apply

section Closure

variable {B' : Type c} [Ring B'] [Algebra ℝ B'] [FiniteDimensional ℝ B']
  [TopologicalSpace B'] [IsModuleTopology ℝ B']
  {Q : Type b} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {π : G →* Q} {S : RealReductiveGroup B' Q} (d : S.IwasawaCoordinates)
  {B'' : Type e} [Ring B''] [Algebra ℝ B''] [FiniteDimensional ℝ B'']
  [TopologicalSpace B''] [IsModuleTopology ℝ B'']
  {P : Type a} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {ρ : H →* P} {U : RealReductiveGroup B'' P} (k : U.IwasawaCoordinates)
  {Z : Subgroup G} {ζ : Z →* Circle} {Y : Subgroup H} {η : Y →* Circle}

local notation "M₁₂" => archSchwartzProduct R T Z ζ Y η π d ρ k

/-- Cutting a product Schwartz test off in the first variable by `1 - eₙ` converges to it. -/
theorem exists_tendsto_first {a : ℕ → ℝ} (hc : Continuous π)
    (ha : ∀ n : ℕ, ∀ g, S.cartanLength (π g) ≤ n → ‖Arch.Cutoff.scaled S (a n) (π g)‖ < 1)
    {e : ℕ → Arch.smooth R} (he : Arch.Cutoff.IsError R S π a e)
    (hinv : ∀ n, ∀ z ∈ Z, ∀ g, (e n).val (z * g) = (e n).val g) (F : (M₁₂).Tests) :
    ∃ u : ℕ → (M₁₂).Tests, (∀ n x, u n x = (1 - (e n).val x.1) * F x) ∧
      Tendsto u atTop (𝓝 F) := by
  let L : (M₁₂).Tests →ₗ[ℂ] smooth R T := asSmooth R T Z ζ Y η _ _ _ _
  have hb (i : Index R T) : bound R T (sphericalXi d ∘ π) (S.cartanLength ∘ π)
      (sphericalXi k ∘ ρ) (U.cartanLength ∘ ρ) i (L F) < ⊤ :=
    lt_top_iff_ne_top.mpr (bound_ne_top R T Z ζ Y η _ _ _ _ i F)
  have hmem (n : ℕ) : (scale R T (e n) (L F)).val ∈ (M₁₂).carrier := by
    refine ⟨fun z x => ?_, (scale R T (e n) (L F)).property,
      fun i => (tendsto_bound_scale R T d hc ha he _ _ hb i).1 n⟩
    have hz := (Subgroup.mem_prod.mp z.property).1
    change (e n).val (z.val.1 * x.1) * F (z.val * x) = _ * ((e n).val x.1 * F x)
    rw [hinv n _ hz, (TestModel.mem F).1 z x, mul_left_comm]
  let v (n : ℕ) : (M₁₂).Tests := TestModel.test _ _ (hmem n)
  refine ⟨fun n => F - v n, fun n x => ?_, ?_⟩
  · change F x - (e n).val x.1 * F x = _
    rw [sub_mul, one_mul]
  refine ((withSeminorms R T Z ζ Y η _ _ _ _).tendsto_nhds _ _).mpr ?_
  intro i ε hε
  filter_upwards [((tendsto_bound_scale R T d hc ha he _ _ hb i).2).eventually
    (gt_mem_nhds hε)] with n hn
  rw [sub_sub_cancel_left, map_neg_eq_map]
  exact hn

/-- Cutting a product Schwartz test off in the second variable by `1 - eₙ` converges to it. -/
theorem exists_tendsto_second {a : ℕ → ℝ} (hc : Continuous ρ)
    (ha : ∀ n : ℕ, ∀ g, U.cartanLength (ρ g) ≤ n → ‖Arch.Cutoff.scaled U (a n) (ρ g)‖ < 1)
    {e : ℕ → Arch.smooth T} (he : Arch.Cutoff.IsError T U ρ a e)
    (hinv : ∀ n, ∀ y ∈ Y, ∀ h, (e n).val (y * h) = (e n).val h) (F : (M₁₂).Tests) :
    ∃ u : ℕ → (M₁₂).Tests, (∀ n x, u n x = (1 - (e n).val x.2) * F x) ∧
      Tendsto u atTop (𝓝 F) := by
  let L : (M₁₂).Tests →ₗ[ℂ] smooth R T := asSmooth R T Z ζ Y η _ _ _ _
  have hb (i : Index R T) : bound R T (sphericalXi d ∘ π) (S.cartanLength ∘ π)
      (sphericalXi k ∘ ρ) (U.cartanLength ∘ ρ) i (L F) < ⊤ :=
    lt_top_iff_ne_top.mpr (bound_ne_top R T Z ζ Y η _ _ _ _ i F)
  have hmem (n : ℕ) : (scaleSecond R T (e n) (L F)).val ∈ (M₁₂).carrier := by
    refine ⟨fun z x => ?_, (scaleSecond R T (e n) (L F)).property,
      fun i => (tendsto_bound_scaleSecond R T d k hc ha he hb i).1 n⟩
    have hz := (Subgroup.mem_prod.mp z.property).2
    change (e n).val (z.val.2 * x.2) * F (z.val * x) = _ * ((e n).val x.2 * F x)
    rw [hinv n _ hz, (TestModel.mem F).1 z x, mul_left_comm]
  let v (n : ℕ) : (M₁₂).Tests := TestModel.test _ _ (hmem n)
  refine ⟨fun n => F - v n, fun n x => ?_, ?_⟩
  · change F x - (e n).val x.2 * F x = _
    rw [sub_mul, one_mul]
  refine ((withSeminorms R T Z ζ Y η _ _ _ _).tendsto_nhds _ _).mpr ?_
  intro i ε hε
  filter_upwards [((tendsto_bound_scaleSecond R T d k hc ha he hb i).2).eventually
    (gt_mem_nhds hε)] with n hn
  rw [sub_sub_cancel_left, map_neg_eq_map]
  exact hn

/-- Every product Schwartz test is a limit of tests with compact support modulo `Z × Y`. -/
theorem mem_closure_supported (hc : Continuous π) (ho : IsOpenMap π)
    (hs : Surjective π) (hk : π.ker = Z) (hc' : Continuous ρ) (ho' : IsOpenMap ρ)
    (hs' : Surjective ρ) (hk' : ρ.ker = Y) (F : (M₁₂).Tests) :
    F ∈ closure {f : (M₁₂).Tests | ∃ C : Supports Z Y, (f : G × H → ℂ) ∈ supported Z Y C} := by
  obtain ⟨a, e, he, ha, hcmp⟩ := Arch.Cutoff.exists_error R S hc ho hs hk
  obtain ⟨a', e', he', ha', hcmp'⟩ := Arch.Cutoff.exists_error T U hc' ho' hs' hk'
  have hi (n : ℕ) : ∀ z ∈ Z, ∀ g, (e n).val (z * g) = (e n).val g := fun z hz g =>
    he.invariant n z g (MonoidHom.mem_ker.mp (hk.symm ▸ hz))
  have hi' (n : ℕ) : ∀ y ∈ Y, ∀ h, (e' n).val (y * h) = (e' n).val h := fun y hy h =>
    he'.invariant n y h (MonoidHom.mem_ker.mp (hk'.symm ▸ hy))
  set A := {f : (M₁₂).Tests | ∃ C : Supports Z Y, (f : G × H → ℂ) ∈ supported Z Y C}
  have hfirst (f : (M₁₂).Tests) (C₁ : Set (G ⧸ Z)) (hC₁ : IsCompact C₁)
      (hf : ∀ x, f x ≠ 0 → (QuotientGroup.mk x.1 : G ⧸ Z) ∈ C₁) : f ∈ closure A := by
    obtain ⟨w, hw, hlim⟩ := exists_tendsto_second R T d k hc' ha' he' hi' f
    refine mem_closure_of_tendsto hlim (Eventually.of_forall fun m => ?_)
    obtain ⟨C₂, hC₂, h₂⟩ := hcmp' m
    refine ⟨⟨C₁ ×ˢ C₂, hC₁.prod hC₂⟩, fun x hx => ?_⟩
    by_contra hne
    rw [hw] at hne
    exact hx ⟨hf x (right_ne_zero_of_mul hne), h₂ x.2 (left_ne_zero_of_mul hne)⟩
  obtain ⟨u, hu, hlim⟩ := exists_tendsto_first R T d k hc ha he hi F
  rw [← closure_closure]
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  obtain ⟨C₁, hC₁, h₁⟩ := hcmp n
  exact hfirst (u n) C₁ hC₁ fun x hx => by
    rw [hu] at hx
    exact h₁ x.1 (left_ne_zero_of_mul hx)

end Closure

end ArchProduct

end Langlands.TraceFormula.Ordinary
