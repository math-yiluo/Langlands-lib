import Langlands.TraceFormula.TwistedDiscrete.InducingTraceProof
import Langlands.TraceFormula.TwistedDiscrete.LowEigenblocks
import Langlands.TraceFormula.TwistedDiscrete.LowRankProperLevi

/-! # Counting full block multiplicities at parameter zero -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre hiding rationalSubgroup

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {Idx E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Multiplicity including every copy of the block in the ambient Hilbert space. -/
def blockMultiplicity (B : Idx → Submodule ℂ E) (j : Idx) : ℝ := Module.finrank ℂ (B j)

/-- Orthogonal blocks in a common finite-dimensional subspace use at most its
whole dimension, including when several blocks have the same spectral weight. -/
theorem sum_blockMultiplicity_le {B : Idx → Submodule ℂ E} (ho : Pairwise fun i j => B i ⟂ B j)
    (s : Finset Idx) {V : Submodule ℂ E} [FiniteDimensional ℂ V] (h : ∀ i ∈ s, B i ≤ V) :
    ∑ i ∈ s, blockMultiplicity B i ≤ (Module.finrank ℂ V : ℝ) := by
  classical
  let W (i : s) := B i.val
  have hf (i : s) : FiniteDimensional ℂ (W i) := Submodule.finiteDimensional_of_le (h _ i.property)
  let v (i : s) := stdOrthonormalBasis ℂ (W i)
  let I := Σ i : s, Fin (Module.finrank ℂ (W i))
  have hw : Pairwise fun i j : s => W i ⟂ W j := fun _ _ hij => ho (Subtype.val_injective.ne hij)
  let e (j : I) : V := ⟨v j.1 j.2, h _ j.1.property (v j.1 j.2).property⟩
  have he : Orthonormal ℂ e := (orthogonalFamily_iff_pairwise.mpr hw).orthonormal_sigma_orthonormal
    (fun i => (v i).orthonormal)
  have hcard : (Fintype.card I : ℝ) ≤ Module.finrank ℂ V :=
    Nat.cast_le.mpr he.linearIndependent.fintype_card_le_finrank
  rw [← Finset.sum_attach]
  simpa only [I, W, blockMultiplicity, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum,
    Finset.univ_eq_attach] using hcard

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)} {C a : ℝ} {b m : ℕ} {D : Idx → ℝ}

include hρ in
/-- A whole block can be contained in a sum of low eigenblocks. The weight
comparison is allowed a polynomial loss and need not separate the blocks. -/
theorem EigenrowBound.blockCounting (h : EigenrowBound hs X ρ U C b)
    {B : Idx → Submodule ℂ E} (ho : Pairwise fun i j => B i ⟂ B j)
    (hD : ∀ j, 1 ≤ D j) (ha : 1 ≤ a)
    (hle : ∀ j, B j ≤ lowEigenblocks hs X ρ U (a * D j ^ m)) :
    (∀ j, FiniteDimensional ℂ (B j)) ∧ SpectralCounting D (blockMultiplicity B) (C * a ^ b) (m * b) := by
  have ha' : 0 ≤ a := zero_le_one.trans ha
  have hC := (h.counting hρ).constant_nonneg
  have hR' {R : ℝ} (hR : 1 ≤ R) : 1 ≤ a * R ^ m := one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hR)
  refine ⟨fun j => ?_, hD, fun _ => Nat.cast_nonneg _, by positivity, ?_⟩
  · have := (h.low hρ (hR' (hD j))).1
    exact Submodule.finiteDimensional_of_le (hle j)
  intro R hR s hs'
  obtain ⟨hf, hb⟩ := h.low hρ (hR' hR)
  have hm (j) (hj : j ∈ s) : B j ≤ lowEigenblocks hs X ρ U (a * R ^ m) := by
    refine (hle j).trans (iSup_le fun z => ?_)
    have hz : ‖z.val‖ ≤ a * R ^ m := z.property.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (hD j)) (hs' j hj) _) ha')
    exact le_iSup (fun w : {w : ℂ // ‖w‖ ≤ a * R ^ m} => discreteEigenblock hs X ρ U w.val)
      ⟨z.val, hz⟩
  refine (sum_blockMultiplicity_le ho s hm).trans ?_
  rwa [mul_pow, ← pow_mul, ← mul_assoc] at hb

section Induced
open ProperLevi
variable {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] {𝓓 : InductionData F G}
  {P : InducingParabolic 𝓓 M} {σ : Representation ℂ (AdelicGroupPoints F G) P.Space}
  {Y : Fin n → smoothModel F 𝓓.d} {B : Idx → Submodule ℂ P.Space}
local notation "Z" => normOneTangent 𝓓.hsmooth 𝓓.hG ∘ Y
local notation "Hf" => FiniteAdelicGroupPoints F G

/-- Multiplicity bound on the full completed inducing space at zero. Any chosen
spanning frame is allowed. Discreteness of the blocks follows from smoothing. -/
theorem inducedBlockCounting (hσ : P.IsRightAction σ)
    (ht : CanonicalDiscreteTraceClass P.r.isCompatible.levi.isConnectedReductive)
    (hU : IsCompact (U : Set Hf))
    (hY : let := fun p : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F p;
      Submodule.span ℝ (Set.range Y) = ⊤)
    (ho : Pairwise fun i j => B i ⟂ B j) (hD : ∀ j, 1 ≤ D j) (ha : 1 ≤ a)
    (hfix : ∀ j, ∀ y ∈ B j, ∀ u ∈ U, σ (ofFinite F G u) y = y)
    (hrow : ∀ j, ∀ y ∈ B j, ∃ s : ℂ, ‖s‖ ≤ a * D j ^ m ∧ SmoothEigenrow 𝓓.hsmooth Z σ y s) :
    (∀ j, FiniteDimensional ℂ (B j)) ∧ ∃ (C : ℝ) (b : ℕ), SpectralCounting D (blockMultiplicity B) C b := by
  have h := P.hasHilbertSchmidtTests hσ ht
  have hd := h.discretePart_eq_top hσ.norm hσ.continuous 𝓓.hsmooth
  obtain ⟨C, k, _, hc⟩ := h.eigenrowBound 𝓓.hG hσ.norm hσ.continuous
    (Langlands.Stabilization.Spectral.inducedCentre P hσ) hU 𝓓.hsmooth hY
  have hle (j) : B j ≤ lowEigenblocks 𝓓.hsmooth Z σ U (a * D j ^ m) := by
    intro y hy
    obtain ⟨s, hs, he⟩ := hrow j y hy
    refine (le_iSup (fun z : {z : ℂ // ‖z‖ ≤ a * D j ^ m} =>
      discreteEigenblock 𝓓.hsmooth Z σ U z.val) ⟨s, hs⟩) (show y ∈ discreteEigenblock _ Z σ U s from ?_)
    refine ⟨⟨by rw [hd]; exact Submodule.mem_top, ?_⟩, he⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hfix j y hy u hu
  obtain ⟨hf, hb⟩ := hc.blockCounting hσ.norm ho hD ha hle
  exact ⟨hf, _, _, hb⟩

/-- In relative rank at most one, properness alone supplies the trace-class
input for this multiplicity bound. -/
theorem inducedBlockCounting_of_subsingleton (fam : StandardParabolicFamily F G)
    (hr : (simpleRelativeRoots fam.i fam.ν).Subsingleton)
    (hp : parabolicLeviRationalImage F P.p P.l ≠ rationalSubgroup F G)
    (hσ : P.IsRightAction σ) (hU : IsCompact (U : Set Hf))
    (hY : let := fun p : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F p;
      Submodule.span ℝ (Set.range Y) = ⊤)
    (ho : Pairwise fun i j => B i ⟂ B j) (hD : ∀ j, 1 ≤ D j) (ha : 1 ≤ a)
    (hfix : ∀ j, ∀ y ∈ B j, ∀ u ∈ U, σ (ofFinite F G u) y = y)
    (hrow : ∀ j, ∀ y ∈ B j, ∃ s : ℂ, ‖s‖ ≤ a * D j ^ m ∧ SmoothEigenrow 𝓓.hsmooth Z σ y s) :
    (∀ j, FiniteDimensional ℂ (B j)) ∧ ∃ (C : ℝ) (b : ℕ), SpectralCounting D (blockMultiplicity B) C b :=
  inducedBlockCounting hσ (canonicalTraceClass_of_properLevi fam hr P.r.isCompatible.parabolic
    P.r.isCompatible.levi hp) hU hY ho hD ha hfix hrow

end Induced
end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
