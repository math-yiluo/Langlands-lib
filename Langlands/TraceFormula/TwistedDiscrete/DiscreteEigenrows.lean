import Langlands.TraceFormula.TwistedDiscrete.CountedDiscreteSpectrum
import Langlands.TraceFormula.TwistedDiscrete.SmoothEigenblock

/-! # Constructing level spectra from discrete eigenrows -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

universe v

/-- A bound on finite orthonormal systems implies finite dimension, without
assuming completeness of the subspace. -/
private theorem finite_of_orthonormal_bound {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] (A : ℝ)
    (h : ∀ m : ℕ, ∀ e : Fin m → Y, Orthonormal ℂ e → (m : ℝ) ≤ A) :
    FiniteDimensional ℂ Y := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt A
  apply Module.rank_lt_aleph0_iff.mp
  refine lt_of_le_of_lt (rank_le ?_) (Cardinal.natCast_lt_aleph0 (n := N))
  intro s hs
  let W := Submodule.span ℂ (Set.range (fun i : s => i.val))
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ
    (Set.finite_range (fun i : s => i.val))
  let e := stdOrthonormalBasis ℂ W
  have hdim : Module.finrank ℂ W = s.card := by
    simpa using finrank_span_eq_card hs
  have he := h _ (fun i => (e i : Y)) e.orthonormal
  rw [hdim] at he
  exact_mod_cast (he.trans hN.le)

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
local notation "H" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "H∞" => InfiniteAdelicGroupPoints F G

/-- The subspace at a given scalar in the discrete part at finite level. -/
def discreteEigenblock (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
    (ρ : Representation ℂ H E) (U : OpenSubgroup Hf) (s : ℂ) : Submodule ℂ E :=
  fixedIn ρ (discretePart ρ) (finiteLevel U : Set H) ⊓ smoothEigenblock hs X ρ s

include hρ in
theorem discreteEigenblock_orthogonal : Pairwise fun s t =>
    discreteEigenblock hs X ρ U s ⟂ discreteEigenblock hs X ρ U t := by
  intro s t hst
  exact (smoothEigenblock_orthogonal (hs := hs) (X := X) hρ hst).mono inf_le_right inf_le_right

/-- An upper bound on all finite orthonormal families of level-fixed discrete
smooth eigenrows up to a given absolute eigenvalue. -/
def EigenrowBound (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
    (ρ : Representation ℂ H E) (U : OpenSubgroup Hf) (C : ℝ) (b : ℕ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∀ (I : Type) [Fintype I] (e : I → E), Orthonormal ℂ e →
    (∀ i, ∃ s : ℂ, ‖s‖ ≤ R ∧ e i ∈ discreteEigenblock hs X ρ U s) →
    (Fintype.card I : ℝ) ≤ C * R ^ b

variable {C : ℝ} {b : ℕ}

omit [LocallyOfFiniteType G.X.hom] in
theorem EigenrowBound.finite (h : EigenrowBound hs X ρ U C b) (s : ℂ) :
    FiniteDimensional ℂ (discreteEigenblock hs X ρ U s) := by
  apply finite_of_orthonormal_bound (C * (1 + ‖s‖) ^ b)
  intro m e he
  have hc := h (1 + ‖s‖) (le_add_of_nonneg_right (norm_nonneg _)) (Fin m)
    (fun i => (e i : E)) he (fun i => ⟨s, le_add_of_nonneg_left zero_le_one, (e i).property⟩)
  simpa only [Fintype.card_fin] using hc

include hρ in
/-- Finite sums of the full multiplicities satisfy the same polynomial bound. -/
theorem EigenrowBound.counting (h : EigenrowBound hs X ρ U C b) :
    SpectralCounting (fun s : ℂ => 1 + ‖s‖)
      (fun s => (Module.finrank ℂ (discreteEigenblock hs X ρ U s) : ℝ)) C b := by
  classical
  let W := discreteEigenblock hs X ρ U
  have hfin (s : ℂ) : FiniteDimensional ℂ (W s) := h.finite s
  refine ⟨fun _ => le_add_of_nonneg_right (norm_nonneg _), fun _ => Nat.cast_nonneg _, ?_, ?_⟩
  · have he : Orthonormal ℂ (fun _ : Fin 0 => (0 : E)) :=
      ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
    simpa using h 1 le_rfl (Fin 0) _ he (fun i => Fin.elim0 i)
  intro R hR t ht
  let e := fun s : t => stdOrthonormalBasis ℂ (W s.val)
  let I := Σ s : t, Fin (Module.finrank ℂ (W s.val))
  have ho : Pairwise fun s t' : t => W s.val ⟂ W t'.val := fun _ _ hne =>
    discreteEigenblock_orthogonal (hs := hs) (X := X) (U := U) hρ (Subtype.val_injective.ne hne)
  have he : Orthonormal ℂ (fun i : I => (e i.1 i.2 : E)) :=
    (orthogonalFamily_iff_pairwise.mpr ho).orthonormal_sigma_orthonormal
      (fun s => (e s).orthonormal)
  have hc := h R hR I _ he (fun i => ⟨i.1.val, (le_add_of_nonneg_left zero_le_one).trans
    (ht _ i.1.property), (e i.1 i.2).property⟩)
  rw [← Finset.sum_attach]
  simpa only [I, W, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum, Finset.univ_eq_attach] using hc

variable [CompleteSpace E]

omit [LocallyOfFiniteType G.X.hom] in
include hρ in
/-- Density at every finite level follows from density on the entire discrete
part. Projection to the level commutes with every infinite group element. -/
theorem discreteEigenblock_dense
    (hd : discretePart ρ ≤ (⨆ s, smoothEigenblock hs X ρ s).topologicalClosure) :
    fixedIn ρ (discretePart ρ) (finiteLevel U : Set H) ≤
      (⨆ s, discreteEigenblock hs X ρ U s).topologicalClosure := by
  let W := fixedIn ρ (discretePart ρ) (finiteLevel U : Set H)
  have hc : IsClosed (W : Set E) := isClosed_fixedIn ρ (inner_map_map_of_norm hρ)
    (Submodule.isClosed_topologicalClosure _) _
  have : CompleteSpace W := hc.completeSpace_coe
  have hi (a : H∞) (x : E) (hx : x ∈ W) : ρ (ofInfinite F G a) x ∈ W := by
    refine ⟨discretePart_invariant ρ hρ _ _ hx.1, ?_⟩
    rintro k hk
    have he : ofInfinite F G a * k = k * ofInfinite F G a := by
      obtain ⟨b, _, rfl⟩ := hk
      exact (factors_commute F G a b).eq
    rw [← Module.End.mul_apply, ← map_mul, ← he, map_mul, Module.End.mul_apply, hx.2 k hk]
  have hcomm (a : H∞) (v : E) : W.starProjection (ρ (ofInfinite F G a) v) =
      ρ (ofInfinite F G a) (W.starProjection v) :=
    starProjection_map_of_invariant_of_inv_invariant ρ (inner_map_map_of_norm hρ) W _
      (hi a) (by rw [← map_inv]; exact hi a⁻¹) v
  have hproj (s : ℂ) (x : E) (hx : SmoothEigenrow hs X ρ x s) :
      W.starProjection x ∈ discreteEigenblock hs X ρ U s := by
    have he (v : E) : twistedOrbit ρ 1 (W.starProjection x) v =
        twistedOrbit ρ 1 x (W.starProjection v) := by
      funext a
      rw [twistedOrbit, twistedOrbit, W.inner_starProjection_left_eq_right, hcomm]
    refine ⟨W.starProjection_apply_mem x, ?_⟩
    change SmoothEigenrow hs X ρ (W.starProjection x) s
    constructor
    · intro _ _ v
      rw [he]
      exact hx.1 _
    · intro v
      rw [he, W.inner_starProjection_left_eq_right]
      exact hx.2 _
  have hmap : (⨆ s, smoothEigenblock hs X ρ s).map W.starProjection.toLinearMap ≤
      ⨆ s, discreteEigenblock hs X ρ U s := by
    rw [Submodule.map_iSup]
    refine iSup_le fun s => le_iSup_of_le s ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hproj s x hx
  intro x hx
  exact Submodule.topologicalClosure_mono hmap (Submodule.topologicalClosure_map W.starProjection _
    ⟨x, hd hx.1, Submodule.starProjection_eq_self_iff.mpr (show x ∈ W from hx)⟩)

/-- Build all the level resolutions from a single density assertion and counts
of finite orthonormal families at each compact open level. -/
def CountedDiscreteSpectrum.of_dense (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
    (hX : ∀ i, NormOneDirection hs (X i))
    (hd : discretePart ρ ≤ (⨆ s, smoothEigenblock hs X ρ s).topologicalClosure)
    (C : OpenSubgroup Hf → ℝ) (b : OpenSubgroup Hf → ℕ)
    (hc : ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) → EigenrowBound hs X ρ U (C U) (b U)) :
    CountedDiscreteSpectrum hs ρ where
  n := n
  X := X
  level U hU := {
    directions := hX
    block := discreteEigenblock hs X ρ U
    mem := fun _ _ => Iff.rfl
    orthogonal := discreteEigenblock_orthogonal hρ
    complete := discreteEigenblock_dense hρ hd
    finite := (hc U hU).finite
    C := C U
    b := b U
    counting := (hc U hU).counting hρ }

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
