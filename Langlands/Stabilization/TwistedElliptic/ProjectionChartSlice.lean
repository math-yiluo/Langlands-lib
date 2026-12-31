import Langlands.Stabilization.TwistedElliptic.ProjectionBoxAssembly
import Langlands.Stabilization.TwistedElliptic.TraceDensityChartProduct

/-! # Projection slices from product coordinates on trace charts -/

noncomputable section

open Filter Topology Metric

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

variable {K : Type*} [NontriviallyNormedField K] {k d n m : ℕ}

/-- Separate the first `k` coordinates from the remaining `d`. -/
def splitParameters (K : Type*) [Field K] (k d : ℕ) :
    (Fin (k + d) → K) ≃ₗ[K] (Fin k → K) × (Fin d → K) where
  toFun v := (fun i => v (finSumFinEquiv (Sum.inl i)), fun j => v (finSumFinEquiv (Sum.inr j)))
  invFun p := fun i => Sum.elim p.1 p.2 (finSumFinEquiv.symm i)
  left_inv v := by
    funext i
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    cases i <;> simp
  right_inv p := by ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem splitParameters_ball {r : ℝ} (hr : 0 < r) (v : Fin (k + d) → K) :
    v ∈ ball 0 r ↔ (splitParameters K k d v).1 ∈ ball 0 r ∧
      (splitParameters K k d v).2 ∈ ball 0 r := by
  simp only [mem_ball_zero_iff, pi_norm_lt_iff hr]
  refine ⟨fun h => ⟨fun i => h (finSumFinEquiv (Sum.inl i)),
    fun j => h (finSumFinEquiv (Sum.inr j))⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ j
  obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin k ⊕ Fin d ≃ Fin (k + d)).surjective j
  cases i with
  | inl i => exact h₁ i
  | inr i => exact h₂ i

theorem splitParameters_inl (i : Fin k) :
    splitParameters K k d (Pi.single (finSumFinEquiv (Sum.inl i)) 1) = (Pi.single i 1, 0) := by
  ext j <;> simp [splitParameters, Pi.single_apply, Fin.ext_iff]
  omega

theorem splitParameters_inr (i : Fin d) :
    splitParameters K k d (Pi.single (finSumFinEquiv (Sum.inr i)) 1) = (0, Pi.single i 1) := by
  ext j <;> simp [splitParameters, Pi.single_apply, Fin.ext_iff]
  omega

section Tube

variable {B C : Type*} [Group B] [Group C] [TopologicalSpace B] [TopologicalSpace C]
  {S : Subgroup B} {T : Subgroup C}
  {M : B → Matrix (Fin n) (Fin n) K} {N : C → Matrix (Fin m) (Fin m) K}
  {X Y H E F : Type*} [Group X] [Group Y] [Group H]

omit [Group X] in
theorem Chart.preimage_tube_one (c : Chart S M d) (ev : B → E) (j : X → E)
    (hj : Function.Injective j) (g : (Fin d → K) → X)
    (hg : ∀ v, ev (c.param v).val = j (g v)) (r : ℝ) :
    j ⁻¹' (ev '' c.tube {1} r) = g '' ball 0 r := by
  ext x
  constructor
  · rintro ⟨_, ⟨v, hv, _, rfl : _ = (1 : B), rfl⟩, he⟩
    rw [mul_one, hg] at he
    exact ⟨v, hv, hj he⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, ⟨v, hv, 1, rfl, (mul_one _).symm⟩, hg v⟩

/-- Project the two tubes by evaluation. In either group an additional
injective map may identify the local model with a subgroup of the ambient group. -/
theorem hasSlice_tubes (c : Chart S M (k + d)) (a : Chart T N d)
    (ev : B → E) (ev' : C → F) (j : X → E) (j' : Y → F)
    (i : H →* X) (p : X →* Y) (u : (Fin k → K) → H) (f : (Fin d → K) → X)
    (hj : Function.Injective j) (hj' : Function.Injective j')
    (he : Function.Injective (fun x : T => ev' x.val))
    (hi : Function.Injective i) (hker : ∀ h, p (i h) = 1)
    (hc : ∀ v, ev (c.param v).val = j (i (u (splitParameters K k d v).1) *
      f (splitParameters K k d v).2))
    (ha : ∀ v, ev' (a.param v).val = j' (p (f v))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), HasSlice i p (j ⁻¹' (ev '' c.tube {1} r))
      (j' ⁻¹' (ev' '' a.tube {1} r)) (u '' ball 0 r) := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds a.positive).filter_mono nhdsWithin_le_nhds] with r hr hr'
  have hr₀ : 0 < r := hr
  rw [c.preimage_tube_one ev j hj _ hc, a.preimage_tube_one ev' j' hj' (p ∘ f) ha]
  have hEq : (fun v => i (u (splitParameters K k d v).1) * f (splitParameters K k d v).2) ''
      ball 0 r = {x | ∃ v ∈ ball 0 r, ∃ h ∈ u '' ball 0 r, x = i h * f v} := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨hb, ht⟩ := (splitParameters_ball hr₀ v).mp hv
      exact ⟨_, ht, _, ⟨_, hb, rfl⟩, rfl⟩
    · rintro ⟨v, hv, _, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨(splitParameters K k d).symm (w, v), ?_, ?_⟩
      · rw [splitParameters_ball hr₀, LinearEquiv.apply_symm_apply]
        exact ⟨hw, hv⟩
      · simp only [LinearEquiv.apply_symm_apply]
  rw [hEq]
  refine hasSlice_param i p _ _ f hi hker ?_
  intro v hv w hw h
  apply a.injOn_param (ball_subset_ball hr'.le hv) (ball_subset_ball hr'.le hw)
  apply he
  exact (ha v).trans ((congrArg j' h).trans (ha w).symm)

end Tube

/-- Small open parameter balls in the kernel give relatively compact
identity neighborhoods. -/
theorem kernel_ball_eventually [ProperSpace K] {H : Type*} [One H] [TopologicalSpace H]
    [T2Space H] {u : (Fin k → K) → H} {s : ℝ} (hs : 0 < s) (hu : u 0 = 1)
    (he : IsOpenEmbedding (fun x : ball (0 : Fin k → K) s => u x.val)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCompact (closure (u '' ball 0 r)) ∧ u '' ball 0 r ∈ 𝓝 1 := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds] with r hr hr'
  have hr₀ : 0 < r := hr
  have hc : ContinuousOn u (ball 0 s) := continuousOn_iff_continuous_domRestrict.mpr he.continuous
  have hcomp := (isCompact_closedBall (0 : Fin k → K) r).image_of_continuousOn
    (hc.mono (closedBall_subset_ball hr'))
  refine ⟨hcomp.of_isClosed_subset isClosed_closure
    (closure_minimal (Set.image_mono ball_subset_closedBall) hcomp.isClosed), ?_⟩
  have ho := he.isOpenMap (Subtype.val ⁻¹' ball 0 r) (isOpen_ball.preimage continuous_subtype_val)
  exact mem_of_superset (ho.mem_nhds ⟨⟨0, mem_ball_self hs⟩, mem_ball_self hr₀, hu⟩)
    (fun _ ⟨x, hx, h⟩ => ⟨x.val, hx, h⟩)

end Langlands.Stabilization.TwistedElliptic.TraceDensity
