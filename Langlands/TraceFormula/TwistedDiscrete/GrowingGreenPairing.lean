import Langlands.TraceFormula.TwistedDiscrete.GrowingRankOneCount

/-! # Weak frame symmetry and the rank-one boundary pairing -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre

open scoped ComplexConjugate
namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  (hG : IsConnectedReductive G)
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "L" => Fintype.linearCombination ℂ
variable {hG}

private theorem deriv_conj_neg {f : ℝ → ℂ} {a : ℂ} {u : ℝ}
    (h : HasDerivAt f a (-u)) : HasDerivAt (fun r => conj (f (-r))) (-conj a) u := by
  simpa [Function.comp_def, Complex.star_def] using
    (h.star.scomp u (hasDerivAt_id' u).neg)

/-- Two weakly represented frame Laplacians can be paired against each other. -/
theorem HasFrameSecondDerivative.symm_pairing {x z y w : E}
    (hx : HasFrameSecondDerivative hG hs X x z)
    (hy : HasFrameSecondDerivative hG hs X y w) : ⟪z, y⟫_ℂ = ⟪x, w⟫_ℂ := by
  choose c hc using fun j => exists_directionalFlow hs (X j)
  let f (a b : E) (s : ℝ) := ∑ j, ⟪a, π₀ (ofInfinite F G (c j s)) b⟫_ℂ
  have rev : f x y = fun s => conj (f y x (-s)) := by
    funext s
    unfold f
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_conj_symm, ← inner_canonicalL2RightAction hG (ofInfinite F G (c j s))
      (π₀ _ x) y, ← Module.End.mul_apply, ← map_mul, ← map_mul, ← (hc j).2.2.1,
      add_neg_cancel, (hc j).2.1, map_one, map_one, Module.End.one_apply]
  obtain ⟨g, hg, hg'⟩ := hx c hc y
  obtain ⟨k, hk, hk'⟩ := hy c hc x
  change ∀ s, HasDerivAt (f x y) (g s) s at hg
  change ∀ s, HasDerivAt (f y x) (k s) s at hk
  rw [rev] at hg
  have eg : g = fun s => -conj (k (-s)) := funext fun s =>
    (hg s).unique (deriv_conj_neg (hk (-s)))
  rw [eg] at hg'
  have hf := hg'.unique (deriv_conj_neg (u := 0) (f := k)
    (a := ⟪y, x⟫_ℂ - ⟪w, x⟫_ℂ) (by rw [neg_zero]; exact hk')).neg
  rw [neg_neg, map_sub, inner_conj_symm, inner_conj_symm] at hf
  exact sub_right_inj.mp hf

/-- The skew part of the exterior pairing of a family and its Laplacians.
The boundary vectors are normalized at the truncation height. -/
def HasRadialTailPairing {H I B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] (S : Submodule ℂ H) [CompleteSpace S]
    (e z : I → H) (b : I → B) (t : I → ℂ) : Prop :=
  ∀ i j, ⟪z i - S.starProjection (z i), e j - S.starProjection (e j)⟫_ℂ -
    ⟪e i - S.starProjection (e i), z j - S.starProjection (z j)⟫_ℂ =
      (conj (t i) - t j) * ⟪b i, b j⟫_ℂ

private theorem inner_tails {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Submodule ℂ H) [CompleteSpace S] (a b : H) :
    ⟪a - S.starProjection a, b - S.starProjection b⟫_ℂ =
      ⟪a, b⟫_ℂ - ⟪S.orthogonalProjectionOnto a, S.orthogonalProjectionOnto b⟫_ℂ := by
  rw [inner_sub_right, Submodule.starProjection_inner_eq_zero _ _ (S.starProjection_apply_mem b),
    sub_zero, inner_sub_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rfl

variable {S : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))} [CompleteSpace S]
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
  {I B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  {v : I → S} {b : I → B} {t : I → ℂ} {q : ℝ}
  {e z : I → Lp ℂ 2 (canonicalMeasure F G)}

/-- Combining weak symmetry with the exterior pairing recovers the Green
identity with no division by the difference of the rates. -/
theorem HasRadialTailPairing.green (h : HasRadialTailPairing S e z b t)
    (hd : ∀ i, HasFrameSecondDerivative hG hs X (e i) (z i))
    (he : ∀ i, S.orthogonalProjectionOnto (e i) = v i)
    (hz : ∀ i, S.orthogonalProjectionOnto (z i) = ((q : ℂ) - t i ^ 2) • v i) :
    HasRankOneGreenIdentity v b t := by
  intro i j
  rw [← h i j, inner_tails, inner_tails, (hd i).symm_pairing (hd j), he, he, hz, hz,
    inner_smul_left, inner_smul_right, map_sub, map_pow, Complex.conj_ofReal]
  ring

variable [Fintype I]

/-- Construct a growing truncation from the exterior pairing. -/
theorem HasRadialTailPairing.growingTruncation (h : HasRadialTailPairing S e z b t)
    (hd : ∀ i, HasFrameSecondDerivative hG hs X (e i) (z i))
    (he : ∀ i, S.orthogonalProjectionOnto (e i) = v i)
    (hz : ∀ i, S.orthogonalProjectionOnto (z i) = ((q : ℂ) - t i ^ 2) • v i)
    (hk : ∀ i, ∀ k ∈ U, π₀ (ofFinite F G k) (v i : E) = v i)
    (hb : ∀ x : I → ℂ, L b x = 0 → ∀ j (c : ℝ → M), DirectionalFlow hs (X j) c →
      HasNegligibleBoundary S (fun r y => π₀ (ofInfinite F G (c r)) y)
        (L e x - S.starProjection (L e x))) :
    HasGrowingTruncation hG hs X U S v b t q :=
  ⟨h.green hd he hz, hk, e, z, hd, he, hz, hb⟩

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
