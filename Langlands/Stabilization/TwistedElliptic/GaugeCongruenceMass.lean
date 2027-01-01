import Langlands.Stabilization.TwistedElliptic.GaugeAdditiveBalls
import Langlands.GroupScheme.Lie.DimensionInduction
import Langlands.GroupScheme.IntegralModel.LieLatticeReduction
import Langlands.Global.SimilitudeModelCongruenceRank

/-! # Gauge masses from indices of deep kernels -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology MeasureTheory Module
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme

universe u v

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {A K : Type u} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [HenselianLocalRing A] {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  {d : ℕ} (M : IntegralModel A K G)

local notation "k" => IsLocalRing.ResidueField A

private theorem lie_dim_basis {R L : Type u} [CommRing R] [Field L] [Algebra R L]
    {H : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom H.X.hom]
    (b : Basis (Fin d) L (GenericLie R H)) : Lie.dimension H = d :=
  (finrank_eq_card_basis (b.map (GenericLie.equiv R H))).trans (Fintype.card_fin _)

/-- The same Lie rank computes both the special dimension and congruence indices. -/
theorem gauge_lie_ranks (hM : M.IsSmooth) (hg : Lie.dimension G = d) :
    Nonempty (Basis (Fin d) A M.LieModule) ∧ Lie.dimension M.specialFibre = d := by
  let b := M.smoothLieBasis hM
  let bg := (Algebra.TensorProduct.basis K b).map
    ((IntegralModel.lieBaseChangeEquiv hM).trans (GenericLie.equiv A G))
  have he : finrank A M.LieModule = d := by
    rw [← hg, Lie.dimension, finrank_eq_card_basis bg, Fintype.card_fin]
  let b' := b.reindex (finCongr he)
  let bs := (Algebra.TensorProduct.basis k b').map (IntegralModel.specialFibreLieEquiv hM)
  exact ⟨⟨b'⟩, lie_dim_basis bs⟩

private theorem ratio_of_indices {q z unit full : ℝ} (hq : 0 < q)
    {j vol : ℕ → ℝ} (hl : Tendsto (fun n => j n / vol n) atTop (𝓝 1))
    (hi : ∀ᶠ n in atTop, q ^ n * z * j n = full)
    (ha : ∀ n, q ^ (n + 1) * vol n = unit) :
    full / unit = z / q := by
  have h := hl.mul_const (z / q)
  rw [one_mul] at h
  refine tendsto_nhds_unique tendsto_const_nhds (h.congr' ?_)
  filter_upwards [hi] with n hn
  rw [← hn, ← ha n, pow_succ, mul_assoc (q ^ n) z, mul_assoc (q ^ n) q,
    mul_div_mul_left _ _ (pow_ne_zero n hq.ne'), div_mul_div_comm, mul_comm (j n), mul_comm (vol n)]

/-- An asymptotic ratio of one on deep levels forces the exact normalized
point count on the integral subgroup. -/
theorem gauge_mass_of_indices [Finite k] (hM : M.IsSmooth)
    (hprincipal : (IsLocalRing.maximalIdeal A).IsPrincipal)
    (hne : IsLocalRing.maximalIdeal A ≠ ⊥) (b : Basis (Fin d) A M.LieModule)
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
    (f : rationalPoints G →* H) (hf : Function.Injective f)
    (mass : Measure H) [mass.IsMulLeftInvariant] (U : Set H) (hU : IsCompact U)
    (hu : U = (M.integralPoints.map f : Set H))
    (D : ℕ → Set H) (hD : ∀ᶠ n : ℕ in atTop, IsOpen (D n) ∧
      D n = ((M.congruenceSubgroupAt n.succPNat).map f : Set H))
    (vol : ℕ → ℝ) (unit : ℝ)
    (ha : ∀ n, ((Nat.card k : ℝ) ^ d) ^ (n + 1) * vol n = unit)
    (hl : Tendsto (fun n => (mass (D n)).toReal / vol n) atTop (𝓝 1)) :
    (mass U).toReal / unit = (Nat.card (rationalPoints M.specialFibre) : ℝ) /
      (Nat.card k : ℝ) ^ d := by
  refine ratio_of_indices (pow_pos (Nat.cast_pos.mpr Nat.card_pos) _) hl ?_ ha
  subst U
  filter_upwards [hD] with n hn
  rw [hn.2]
  rw [hn.2] at hn
  let J := (M.congruenceSubgroupAt n.succPNat).map f
  let W := M.integralPoints.map f
  have : J.IsFiniteRelIndex W := Shimura.AlgebraInvolution.isFiniteRelIndex_of_isOpen_isCompact
    J W hn.1 hU
  have hm := Shimura.AlgebraInvolution.relIndex_mul_measure_of_le J W
    (Subgroup.map_mono (M.congruenceSubgroupAt_le_integralPoints _)) hn.1.measurableSet
    hU.measurableSet mass
  have hi : J.relIndex W = (Nat.card k ^ d) ^ n * Nat.card (rationalPoints M.specialFibre) := by
    rw [show J.relIndex W = _ from Subgroup.relIndex_map_map_of_injective _ _ hf]
    exact M.relIndex_congruenceSubgroupAt_integralPoints hM hprincipal hne b n
  rw [hi] at hm
  have hr := congrArg ENNReal.toReal hm
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_pow] at hr
  exact hr

end Langlands.Stabilization.TwistedElliptic.TraceDensity
