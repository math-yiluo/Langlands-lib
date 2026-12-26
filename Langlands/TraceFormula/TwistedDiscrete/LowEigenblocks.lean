import Langlands.TraceFormula.TwistedDiscrete.CompactAdelicTests
import Langlands.Analysis.InnerProductGraphExtension

/-! # The entire span below a spectral cutoff -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
local notation "A" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G

/-- The algebraic sum of all discrete eigenblocks of absolute eigenvalue at most `R`. -/
def lowEigenblocks (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
    (ρ : Representation ℂ A E) (U : OpenSubgroup Hf) (R : ℝ) : Submodule ℂ E :=
  ⨆ s : {s : ℂ // ‖s‖ ≤ R}, discreteEigenblock hs X ρ U s.val

include hρ in
/-- A count on finite orthonormal families bounds the dimension of the whole sum,
with the same constant, exponent and cutoff. -/
theorem EigenrowBound.low {C : ℝ} {k : ℕ} (h : EigenrowBound hs X ρ U C k)
    {R : ℝ} (hR : 1 ≤ R) : FiniteDimensional ℂ (lowEigenblocks hs X ρ U R) ∧
      (Module.finrank ℂ (lowEigenblocks hs X ρ U R) : ℝ) ≤ C * R ^ k := by
  classical
  let S := {s : ℂ // ‖s‖ ≤ R}
  let W (s : S) := discreteEigenblock hs X ρ U s.val
  have hfin (s : S) : FiniteDimensional ℂ (W s) := h.finite s.val
  let v (s : S) := stdOrthonormalBasis ℂ (W s)
  let I := Σ s : S, Fin (Module.finrank ℂ (W s))
  let e (i : I) : E := v i.1 i.2
  have ho : Pairwise fun s t : S => W s ⟂ W t := fun _ _ hne =>
    discreteEigenblock_orthogonal (hs := hs) (X := X) (U := U) hρ (Subtype.val_injective.ne hne)
  have he : Orthonormal ℂ e := (orthogonalFamily_iff_pairwise.mpr ho).orthonormal_sigma_orthonormal
    (fun s => (v s).orthonormal)
  have hb (J : Type) [Fintype J] (u : J ↪ I) : (Fintype.card J : ℝ) ≤ C * R ^ k :=
    h R hR J _ (he.comp u u.injective) fun j =>
      ⟨(u j).1.val, (u j).1.property, (v (u j).1 (u j).2).property⟩
  have : Finite I := by
    by_contra hf
    have : Infinite I := ⟨hf⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (C * R ^ k)
    have hm' := hb (Fin m) (Fin.valEmbedding.trans (Infinite.natEmbedding I))
    rw [Fintype.card_fin] at hm'
    exact hm.not_ge hm'
  let : Fintype I := Fintype.ofFinite I
  have heq : lowEigenblocks hs X ρ U R = Submodule.span ℂ (Set.range e) := by
    apply le_antisymm
    · refine iSup_le fun s => ?_
      intro x hx
      have hx' := congrArg (W s).subtype ((v s).sum_repr ⟨x, hx⟩)
      rw [map_sum] at hx'
      change ∑ i, _ = x at hx'
      rw [← hx']
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s, i⟩, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact (le_iSup W i.1) (v i.1 i.2).property
  rw [heq, finrank_span_eq_card he.linearIndependent]
  exact ⟨FiniteDimensional.span_of_finite _ (Set.finite_range e), hb I (Function.Embedding.refl I)⟩

variable [CompleteSpace E] (hG : IsConnectedReductive G) (hc : ∀ x, Continuous fun g => ρ g x)
  (hz : ∀ g ∈ canonicalSubgroup F G, ∀ x, ρ g x = x)

include hρ hc hz in
/-- A Gram realization in a representation with Hilbert–Schmidt tests supplies
orthogonality and a polynomial span bound, even when the given vectors are dependent. -/
theorem HasHilbertSchmidtTests.gramBound (h : HasHilbertSchmidtTests ρ)
    (hU : IsCompact (U : Set Hf)) (hs : SmoothOfRelativeDimension d G.X.hom)
    (hX : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v;
      Submodule.span ℝ (Set.range X) = ⊤)
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    {I : Type*} {b : I → B} {z : I → E} {q : I → ℂ}
    (he : ∀ i, SmoothEigenrow hs (normOneTangent hs hG ∘ X) ρ (z i) (q i))
    (hf : ∀ i, ∀ k ∈ U, ρ (ofFinite F G k) (z i) = z i)
    (hg : ∀ i j, ⟪b i, b j⟫_ℂ = ⟪z i, z j⟫_ℂ) :
    (∀ i j, q i ≠ q j → ⟪b i, b j⟫_ℂ = 0) ∧
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∃ W : Submodule ℂ B,
      FiniteDimensional ℂ W ∧ (Module.finrank ℂ W : ℝ) ≤ C * R ^ k ∧ ∀ i, ‖q i‖ ≤ R → b i ∈ W := by
  refine ⟨fun i j hij => (hg i j).trans ((he i).orthogonal hρ (he j) hij), ?_⟩
  let Y := normOneTangent hs hG ∘ X
  obtain ⟨C, k, hC, hb⟩ := h.eigenrowBound hG hρ hc hz hU hs hX
  have hd := h.discretePart_eq_top hρ hc hs
  let L := Set.range (fun i => (z i, b i))
  have hL : ∀ x ∈ L, ∀ y ∈ L, ⟪x.2, y.2⟫_ℂ = ⟪x.1, y.1⟫_ℂ := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hg i j
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_of_inner_eq L hL
  refine ⟨C, k, hC, fun R hR => ?_⟩
  let V := lowEigenblocks hs Y ρ U R
  obtain ⟨hfin, hdim⟩ := hb.low hρ hR
  refine ⟨V.map T.toLinearMap, inferInstance,
    (Nat.cast_le.mpr (Submodule.finrank_map_le T.toLinearMap V)).trans hdim, fun i hi => ?_⟩
  refine ⟨z i, ?_, hT (z i, b i) ⟨i, rfl⟩⟩
  apply (le_iSup (fun s : {s : ℂ // ‖s‖ ≤ R} => discreteEigenblock hs Y ρ U s.val) ⟨q i, hi⟩)
  refine ⟨⟨hd.symm ▸ Submodule.mem_top, ?_⟩, he i⟩
  rintro g ⟨k, hk, rfl⟩
  exact hf i k hk

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
