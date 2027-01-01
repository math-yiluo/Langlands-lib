import Langlands.Stabilization.TwistedElliptic.SimplyConnectedTamagawaOne
import Langlands.Global.CompletionResidueAdic
import Langlands.Global.SimilitudeLocalCongruenceIndex

/-! # Additive balls and powers of the maximal ideal -/

noncomputable section

open Filter Topology Metric MeasureTheory IsLocalRing
open scoped ENNReal

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open Global

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

section Local

variable {A K : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [NontriviallyNormedField K] [Algebra A K] [IsFractionRing A K]

private theorem exists_power_radii
    (hm : ∀ x : A, x ∈ maximalIdeal A ↔ ‖algebraMap A K x‖ < 1) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) ∧ (∀ n, 0 < r n) ∧ (∀ n, r n ≤ 1) ∧
      ∀ (n : ℕ) (x : A), x ∈ maximalIdeal A ^ (n + 1) ↔ ‖algebraMap A K x‖ < r n := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible A
  have ht' := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht
  have hpos : 0 < ‖algebraMap A K t‖ := norm_pos_iff.mpr
    (mt (fun h => (IsFractionRing.injective A K) (h.trans (map_zero _).symm)) ht.ne_zero)
  have hlt : ‖algebraMap A K t‖ < 1 := (hm t).mp (ht' ▸ Ideal.mem_span_singleton_self _)
  refine ⟨fun n => ‖algebraMap A K t‖ ^ n,
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hpos.le hlt,
      Eventually.of_forall fun n => pow_pos hpos n⟩, pow_pos hpos,
    fun n => pow_le_one₀ hpos.le hlt.le, ?_⟩
  intro n
  induction n with
  | zero => simpa only [zero_add, pow_one, pow_zero] using hm
  | succ n ih =>
    intro x
    dsimp only
    rw [pow_succ' (maximalIdeal A), show maximalIdeal A * maximalIdeal A ^ (n + 1) =
      Ideal.span {t} * maximalIdeal A ^ (n + 1) from congrArg (· * maximalIdeal A ^ (n + 1)) ht',
      Ideal.mem_span_singleton_mul, pow_succ' ‖algebraMap A K t‖]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [map_mul, norm_mul]
      exact mul_lt_mul_of_pos_left ((ih z).mp hz) hpos
    · intro hx
      have hx' := (hm x).mpr (hx.trans_le ((mul_le_of_le_one_right hpos.le
        (pow_le_one₀ hpos.le hlt.le)).trans hlt.le))
      rw [ht', Ideal.mem_span_singleton] at hx'
      obtain ⟨z, rfl⟩ := hx'
      rw [map_mul, norm_mul] at hx
      exact ⟨z, (ih z).mpr (lt_of_mul_lt_mul_left hx hpos.le), rfl⟩

private theorem additive_ball_index [ProperSpace K] [Finite (ResidueField A)]
    (hu : ∀ y : K, y ∈ Set.range (algebraMap A K) ↔ ‖y‖ ≤ 1)
    (d n : ℕ) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1)
    (hm : ∀ x : A, x ∈ maximalIdeal A ^ (n + 1) ↔ ‖algebraMap A K x‖ < r) :
    ((Nat.card (ResidueField A) : ℝ) ^ d) ^ (n + 1) * additiveBall K d r =
      additiveUnitMass K d := by
  let I := maximalIdeal A ^ (n + 1)
  let f : (Fin d → A) →+ (Fin d → K) :=
    ⟨⟨fun x i => algebraMap A K (x i), by ext; simp⟩, by intros; ext; simp⟩
  let g : (Fin d → A) →+ (Fin d → (A ⧸ I)) :=
    ⟨⟨fun x i => Ideal.Quotient.mk I (x i), by ext; simp⟩, by intros; ext; simp⟩
  have hf : Function.Injective f := fun x y h =>
    funext fun i => (IsFractionRing.injective A K) (congrFun h i)
  have hg : Function.Surjective g := fun y => by
    choose x hx using fun i => Ideal.Quotient.mk_surjective (y i)
    exact ⟨x, funext hx⟩
  let U := (⊤ : AddSubgroup (Fin d → A)).map f
  let J := g.ker.map f
  have hU (y : Fin d → K) (hy : ∀ i, ‖y i‖ ≤ 1) : ∃ x, f x = y := by
    choose x hx using fun i => (hu (y i)).mpr (hy i)
    exact ⟨x, funext hx⟩
  have hclosed : (U : Set (Fin d → K)) = closedBall 0 1 := by
    ext y
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    constructor
    · rintro ⟨x, _, rfl⟩ i
      exact (hu _).mp ⟨x i, rfl⟩
    · intro h
      obtain ⟨x, rfl⟩ := hU y h
      exact ⟨x, by simp, rfl⟩
  have hopen : (J : Set (Fin d → K)) = ball 0 r := by
    ext y
    rw [mem_ball, dist_zero_right, pi_norm_lt_iff hr]
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      exact (hm _).mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (show g x = 0 from hx) i))
    · intro h
      obtain ⟨x, rfl⟩ := hU y (fun i => (h i).le.trans hr')
      exact ⟨x, show g x = 0 from funext fun i =>
        Ideal.Quotient.eq_zero_iff_mem.mpr ((hm (x i)).mpr (h i)), rfl⟩
  have hc : Nat.card (A ⧸ I) = Nat.card (ResidueField A) ^ (n + 1) := by
    exact cardQuot_pow_of_prime (i := n + 1) (IsDiscreteValuationRing.not_a_field A)
  have hi : J.relIndex U = (Nat.card (ResidueField A) ^ d) ^ (n + 1) := by
    unfold J U
    rw [AddSubgroup.relIndex_map_map_of_injective _ _ hf, AddSubgroup.relIndex_top_right,
      AddSubgroup.index_ker, g.range_eq_top_of_surjective hg, AddSubgroup.card_top,
      Nat.card_fun, Nat.card_fin, hc, ← pow_mul, ← pow_mul, Nat.mul_comm]
  let : J.IsFiniteRelIndex U := AddSubgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr
    (hi ▸ pow_ne_zero _ (pow_ne_zero _ Nat.card_pos.ne'))
  let := borel (Fin d → K)
  let : BorelSpace (Fin d → K) := ⟨rfl⟩
  have h := Shimura.AlgebraInvolution.addRelIndex_mul_measure_of_le J U
    (AddSubgroup.map_mono le_top) (by rw [hopen]; exact measurableSet_ball)
    (by rw [hclosed]; exact measurableSet_closedBall) Measure.addHaar
  rw [hi, hopen, hclosed] at h
  have hh := congrArg ENNReal.toReal h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, Nat.cast_pow] at hh
  exact hh

end Local

/-- The same radii detect congruence in one coordinate and give the correct
index factor for additive Haar measure in every fixed dimension. -/
theorem exists_gaugeRadii {F : Type u} [Field F] [NumberField F] (v : FinitePlace F) (d : ℕ) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) ∧ (∀ n, 0 < r n) ∧
      (∀ (n : ℕ) (x : v.adicCompletionIntegers F),
        x ∈ maximalIdeal (v.adicCompletionIntegers F) ^ (n + 1) ↔
          ‖algebraMap (v.adicCompletionIntegers F) (FiniteCompletion F v) x‖ < r n) ∧
      ∀ n, ((Nat.card (ResidueField (v.adicCompletionIntegers F)) : ℝ) ^ d) ^ (n + 1) *
        gaugeBall (.inr v) d (r n) = gaugeUnitMass d (.inr v) := by
  let : NontriviallyNormedField (FiniteCompletion F v) :=
    Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
  let : ProperSpace (FiniteCompletion F v) := (ChartField.finitePlace v).1
  obtain ⟨r, ht, hp, hl, hm⟩ := exists_power_radii (A := v.adicCompletionIntegers F)
    (K := FiniteCompletion F v) (fun x => by
      rw [Valued.toNormedField.norm_lt_one_iff]
      exact Valuation.mem_maximalIdeal_iff
        (v := (Valued.v : Valuation (FiniteCompletion F v) (WithZero (Multiplicative ℤ)))) (a := x))
  refine ⟨r, ht, hp, hm, fun n => additive_ball_index (A := v.adicCompletionIntegers F)
    (K := FiniteCompletion F v) ?_ d n (r n) (hp n) (hl n) (hm n)⟩
  intro y
  change y ∈ Set.range (Subtype.val : v.adicCompletionIntegers F → FiniteCompletion F v) ↔ _
  rw [Subtype.range_val, SetLike.mem_coe,
    IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
    Valued.toNormedField.norm_le_one_iff]

end Langlands.Stabilization.TwistedElliptic.TraceDensity
