import Langlands.TraceFormula.TwistedDiscrete.MaximalFaceCount

/-! # Normalized boundary expansions at a maximal parabolic -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Pointwise InnerProductSpace NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
local notation "A" => AdelicGroupPoints F G

variable (S : ↥(maximalCutoffFaces ν hG hi))
open scoped Classical
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "J" => maximalFaceIndex hG hi S
local notation "hBot" => isIwasawaCompact_familyBot hG hi hν hK
set_option quotPrecheck false in
local notation "ct" => (𝓕).constantTerm J
local notation "z" => maximalBoundaryPoint hG hi hν S (K := K)
set_option quotPrecheck false in
local notation "dY" => (𝓕).leviCompactMeasure J hBot
local notation "C" => ContinuousRationalFunctions F G
local notation "ev" => evaluate F G
local notation "δ" => maximalFaceDensity hG hi hν S
local notation "B" => Lp ℂ 2 dY

/-- A finite expansion of a single normalized boundary, indexed by spectral
threshold. The rate outside the support is an arbitrary positive number. -/
def HasMaximalBoundaryModes (b w : ℝ) (f : C) (s : ℝ) (p : Finset ℝ)
    (r : ℝ → ℝ) (u : ℝ → B) : Prop :=
  (∀ q, 0 < r q) ∧ (∀ q, q ∉ p → u q = 0) ∧
  (∀ q, u q ≠ 0 → s + r q ^ 2 = q) ∧
  ∀ t : ℝ, 0 < t → ∀ᵐ y ∂dY,
    let x := b + w * t
    Real.sqrt (δ x) • ct (ev f) (z x y) = (∑ q ∈ p, Real.exp (-r q * t) • u q : B) y

variable {hG hi hν hK S} {b w : ℝ}

/-- Enlarge the threshold set without modifying the boundary vector at any time. -/
theorem HasMaximalBoundaryModes.extend {f : C} {s : ℝ} {p p' : Finset ℝ}
    {r : ℝ → ℝ} {u : ℝ → B} (h : HasMaximalBoundaryModes hG hi hν hK S b w f s p r u)
    (hp : p ⊆ p') (t : ℝ) (ht : 0 < t) : ∀ᵐ y ∂dY,
    let x := b + w * t
    Real.sqrt (δ x) • ct (ev f) (z x y) = (∑ q : p', Real.exp (-r q * t) • u q : B) y := by
  let g (q : ℝ) := Real.exp (-r q * t) • u q
  have he : (∑ q ∈ p, g q) = ∑ q : p', g q := by
    rw [Finset.sum_coe_sort]
    exact Finset.sum_subset hp fun q _ hq => by simp [g, h.2.1 q hq]
  filter_upwards [h.2.2.2 t ht] with y hy
  exact hy.trans (congrArg (fun x : B => x y) he)

/-- A common polynomial span bound on the normalized boundary coefficients
suffices for the face estimate. The thresholds may depend on the row. -/
theorem HasPolynomialFaceModes.of_boundary {I : Type} {f : I → C} {s : I → ℝ}
    (hw : 0 < w) {p : I → Finset ℝ} {r : I → ℝ → ℝ} {u : I → ℝ → B}
    (hm : ∀ i, HasMaximalBoundaryModes hG hi hν hK S b w (f i) (s i) (p i) (r i) (u i))
    (ho : ∀ i l q q', q ≠ q' → ⟪u i q, u l q'⟫_ℂ = 0)
    {K₀ : ℝ} {k : ℕ} (hK₀ : 0 ≤ K₀)
    (hspan : ∀ R : ℝ, 1 ≤ R → ∃ W : Submodule ℂ B, FiniteDimensional ℂ W ∧
      (Module.finrank ℂ W : ℝ) ≤ K₀ * R ^ k ∧ ∀ i, ‖(s i : ℂ)‖ ≤ R → ∀ q, u i q ∈ W) :
    HasPolynomialFaceModes hG hi hν hK S b f s := by
  refine ⟨w, K₀, k, hw, hK₀, ?_⟩
  intro R hR N _ a ha c hc
  obtain ⟨W, hfd, hW, hmem⟩ := hspan R hR
  let P := Finset.univ.biUnion fun i => p (a i)
  have hp (i : N) : p (a i) ⊆ P := fun _ h => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩
  refine HasBoundaryModePairing.of_expansion (fun (q : P) i => u (a i) q) (fun q => q.val)
    (fun q i => r (a i) q) hc.le (fun q i => (hm _).1 q) (fun q i => (hm _).2.2.1 q)
    (fun q q' hn i l => ho _ _ q q' (fun he => hn (Subtype.ext he))) ?_ W hW
    (fun q i => hmem _ (ha i) q)
  intro t ht i l
  exact maximalFacePairing_eq_inner hG hi hν hK S ((hm (a i)).extend (hp i) t ht)
    ((hm (a l)).extend (hp l) t ht)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
