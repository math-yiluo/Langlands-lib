import Langlands.Analysis.HilbertSumTraceProof
import Langlands.Analysis.OperatorTraceProof
import Langlands.Automorphic.GroupSchemeFullAEL2CuspidalDecompositionProof
import Langlands.Automorphic.GroupSchemeFullAEL2CuspidalCompactnessProof
import Langlands.Automorphic.GroupSchemeRestrictionCanonicalCuspidalL2
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.Representation.Unitary.DiscretePart
import Langlands.TraceFormula.DivisionAlgebraSimpleTraceComparisonStatement

/-!
# Trace expansion over the irreducible cuspidal summands of the canonical `L²([G])`

Let `G` be a connected reductive group over a number field `F` and `L²([G])` the canonical
space of square-integrable functions on `[G] = A_G G(F) \ G(𝔸_F)`. The theorem
`canonicalCuspidalSummandExpansion` gives a family `P j` of pairwise orthogonal irreducible
closed invariant subspaces of the cuspidal subspace of `L²([G])` such that, for every integrable
`f` whose operator `R(f)` is trace class with range in the cuspidal subspace, the compressions of
`R(f)` to the `P j` are trace class and their traces sum to `tr R(f)`. See
`CanonicalCuspidalSummandExpansion.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.PositiveRealTorus Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula

/-- Conjugation by a linear isometric equivalence carries trace class operators to trace class
operators with the same trace. -/
theorem isTraceClass_and_operatorTrace_eq_of_intertwines {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : E ≃ₗᵢ[ℂ] H) (A : E →L[ℂ] E) (B : H →L[ℂ] H)
    (hU : ∀ v, U (A v) = B (U v)) (hA : IsTraceClass A) :
    IsTraceClass B ∧ operatorTrace A = operatorTrace B := by
  let C := U.toLinearIsometry.toContinuousLinearMap
  let D := U.symm.toLinearIsometry.toContinuousLinearMap
  have hB : (C.comp A).comp D = B := by
    apply ContinuousLinearMap.ext
    intro w
    change U (A (U.symm w)) = B w
    rw [hU, U.apply_symm_apply]
  have hDC : A.comp (D.comp C) = A := by
    apply ContinuousLinearMap.ext
    intro v
    change A (U.symm (U v)) = A v
    rw [U.symm_apply_apply]
  obtain ⟨h₁, _, h₂⟩ := operatorTraceCyclicity E H A C D hA
  rw [hB] at h₁ h₂
  rw [hDC] at h₂
  exact ⟨h₁, h₂.symm⟩

/-- The orthogonal projection onto the image `W.map L` of a closed subspace under a linear
isometry `L` maps `L y` to `L` of the projection of `y` onto `W`. -/
theorem linearIsometry_compression_intertwines {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : E →ₗᵢ[ℂ] H) (W : Submodule ℂ E) [CompleteSpace W]
    [CompleteSpace (W.map L.toLinearMap)] (A : E →L[ℂ] E) (B : H →L[ℂ] H)
    (hAB : ∀ v, L (A v) = B (L v)) (x : W) :
    ((Submodule.equivMapOfInjective L.toLinearMap L.injective W
        ((W.orthogonalProjectionOnto ∘L A ∘L W.subtypeL) x) : W.map L.toLinearMap) : H) =
      (((W.map L.toLinearMap).orthogonalProjectionOnto ∘L B ∘L
        (W.map L.toLinearMap).subtypeL)
        (Submodule.equivMapOfInjective L.toLinearMap L.injective W x) : H) := by
  change L (W.starProjection (A x)) = (W.map L.toLinearMap).starProjection (B (L x))
  rw [← hAB]
  exact L.map_starProjection W (A x)

/-- The linear isometric equivalence of a subspace with its image under a linear isometry. -/
def linearIsometryEquivMap {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L : E →ₗᵢ[ℂ] H) (W : Submodule ℂ E) : W ≃ₗᵢ[ℂ] W.map L.toLinearMap where
  toLinearEquiv := Submodule.equivMapOfInjective L.toLinearMap L.injective W
  norm_map' x := by
    change ‖L (x : E)‖ = ‖x‖
    rw [L.norm_map]
    rfl

/-- An irreducible closed invariant subspace is carried by an intertwining linear isometry from a
Hilbert space to an irreducible closed invariant subspace. -/
theorem isIrreducibleSubrepresentation_map_of_intertwines {Γ E H : Type*} [Monoid Γ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L : E →ₗᵢ[ℂ] H) (ρ : Γ → E →L[ℂ] E) (π : Representation ℂ Γ H)
    (hL : ∀ a x, L (ρ a x) = π a (L x)) (W : Submodule ℂ E)
    (hW : W ≠ ⊥ ∧ IsClosed (W : Set E) ∧ (∀ a, ∀ x ∈ W, ρ a x ∈ W) ∧
      ∀ Q : Submodule ℂ E, Q ≤ W → IsClosed (Q : Set E) → (∀ a, ∀ x ∈ Q, ρ a x ∈ Q) →
        Q = ⊥ ∨ Q = W) :
    Langlands.Analysis.IsIrreducibleSubrepresentation π (W.map L.toLinearMap) := by
  obtain ⟨hW0, hWc, hWinv, hWmin⟩ := hW
  have hclosed := L.isometry.isClosedEmbedding
  refine ⟨hclosed.isClosedMap _ hWc, ?_, ?_, ?_⟩
  · intro h
    apply hW0
    apply Submodule.map_injective_of_injective L.injective
    rw [Submodule.map_bot]
    exact h
  · rintro a _ ⟨y, hy, rfl⟩
    exact ⟨ρ a y, hWinv a y hy, hL a y⟩
  · intro Q hQ hQc hQinv
    let Q' := Q.comap L.toLinearMap
    have hQ'W : Q' ≤ W := by
      intro x hx
      obtain ⟨y, hy, hyx⟩ := hQ hx
      rwa [← L.injective hyx]
    have hQ'c : IsClosed (Q' : Set E) := hQc.preimage L.continuous
    have hQ'inv (a : Γ) (x : E) (hx : x ∈ Q') : ρ a x ∈ Q' := by
      change L (ρ a x) ∈ Q
      rw [hL]
      exact hQinv a _ hx
    have hQmap : Q'.map L.toLinearMap = Q := by
      apply Submodule.map_comap_eq_self
      intro x hx
      obtain ⟨y, -, hyx⟩ := hQ hx
      exact ⟨y, hyx⟩
    rcases hWmin Q' hQ'W hQ'c hQ'inv with h | h
    · left
      rw [← hQmap, h, Submodule.map_bot]
    · right
      rw [← hQmap, h]

/-- **Trace expansion through an isometry.** Let `U : E ≃ H` be a linear isometric equivalence
of Hilbert spaces intertwining `B` on `E` with `A` on `H`, let `B` take values in a closed
subspace `C` of `E`, and let `C` be the Hilbert sum of closed subspaces `W k`. If `A` is trace
class, then its compressions to the images `P k` of the `W k` in `H` are trace class and their
traces sum to `tr A`. -/
theorem hasSum_compression_trace_of_isometry {E H : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (C : Submodule ℂ E) [CompleteSpace C] (U : E ≃ₗᵢ[ℂ] H)
    {κ : Type} (W : κ → Submodule ℂ C) [∀ k, CompleteSpace (W k)]
    (hsum : IsHilbertSum ℂ (fun k => W k) (fun k => (W k).subtypeₗᵢ))
    [∀ k, CompleteSpace ((W k).map (U.toLinearIsometry.comp C.subtypeₗᵢ).toLinearMap)]
    (B : E →L[ℂ] E) (A : H →L[ℂ] H) (hU : ∀ v, U (B v) = A (U v))
    (hS : ∀ v, B v ∈ C) (htc : IsTraceClass A) :
    let P := fun k => (W k).map (U.toLinearIsometry.comp C.subtypeₗᵢ).toLinearMap
    (∀ k, IsTraceClass ((P k).orthogonalProjectionOnto ∘L A ∘L (P k).subtypeL)) ∧
      HasSum (fun k => operatorTrace ((P k).orthogonalProjectionOnto ∘L A ∘L (P k).subtypeL))
        (operatorTrace A) := by
  intro P
  let L : C →ₗᵢ[ℂ] H := U.toLinearIsometry.comp C.subtypeₗᵢ
  have htcB : IsTraceClass B := by
    refine (isTraceClass_and_operatorTrace_eq_of_intertwines U.symm A B (fun w => ?_) htc).1
    apply U.injective
    rw [hU, U.apply_symm_apply, U.apply_symm_apply]
  have htrB : operatorTrace B = operatorTrace A :=
    (isTraceClass_and_operatorTrace_eq_of_intertwines U B A hU htcB).2
  obtain ⟨h₁, h₂⟩ := hilbertSumTrace.{0, 0}
  obtain ⟨hBCtc, hBCtr⟩ := h₁ _ C B htcB hS
  let BC := C.orthogonalProjectionOnto ∘L B ∘L C.subtypeL
  have hBC (x : C) : L (BC x) = A (L x) := by
    have h : BC x = ⟨B x, hS x⟩ := C.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hS x⟩
    calc L (BC x) = L ⟨B x, hS x⟩ := congrArg L h
      _ = A (L x) := hU x.val
  obtain ⟨htcW, -, hhas, -⟩ := h₂ C κ W hsum BC hBCtc
  have hcomp (k : κ) :
      IsTraceClass ((P k).orthogonalProjectionOnto ∘L A ∘L (P k).subtypeL) ∧
        operatorTrace (E := W k) ((W k).orthogonalProjectionOnto ∘L BC ∘L (W k).subtypeL :
          W k →L[ℂ] W k) =
          operatorTrace ((P k).orthogonalProjectionOnto ∘L A ∘L (P k).subtypeL) := by
    exact isTraceClass_and_operatorTrace_eq_of_intertwines (linearIsometryEquivMap L (W k)) _ _
      (fun x => Subtype.ext (linearIsometry_compression_intertwines L (W k) BC A hBC x))
      (htcW k)
  refine ⟨fun k => (hcomp k).1, ?_⟩
  have h := hhas
  simp only [fun k => (hcomp k).2] at h
  rwa [hBCtr, htrB] at h

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)

set_option maxHeartbeats 1600000 in
/-- **Trace expansion over irreducible cuspidal summands.** The cuspidal subspace of the
canonical `L²([G])` contains a family `P j` of pairwise orthogonal irreducible closed invariant
subspaces such that, for every integrable `f` on `G(𝔸_F)` whose operator `R(f)` is trace class
and maps `L²([G])` into the cuspidal subspace, every compression of `R(f)` to a `P j` is trace
class and the traces of the compressions sum to `tr R(f)`. -/
theorem canonicalCuspidalSummandExpansion :
    let π := canonicalL2RightAction F G centralSplitTorusCharacter hG
    let Cusp := canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
      parabolicDynamic hG
    ∃ (J : Type) (P : J → Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G)))
      (_ : ∀ j, CompleteSpace (P j)),
      (∀ j, Langlands.Analysis.IsIrreducibleSubrepresentation π (P j)) ∧
      (∀ j, P j ≤ Cusp) ∧
      (∀ j k, j ≠ k → ∀ x ∈ P j, ∀ y ∈ P k, inner ℂ x y = 0) ∧
      ∀ (f : AdelicGroupPoints F G → ℂ)
        (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G))),
        IsTraceClass (canonicalIntegratedAction F G hG f hf) →
        (∀ φ, canonicalIntegratedAction F G hG f hf φ ∈ Cusp) →
        let RPf : ∀ j, P j →L[ℂ] P j := fun j =>
          (P j).orthogonalProjectionOnto ∘L
            canonicalIntegratedAction F G hG f hf ∘L (P j).subtypeL
        (∀ j, IsTraceClass (E := (P j : Submodule ℂ _)) (RPf j)) ∧
        HasSum (fun j => operatorTrace (E := (P j : Submodule ℂ _)) (RPf j))
          (operatorTrace (canonicalIntegratedAction F G hG f hf)) := by
  intro π Cusp
  let hs := isSplitComponent_canonicalComponent F G
  let hj := isSplitComponent_canonicalRestrictionComponent F G
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let := canonical_finiteIndex F G hG
  let := normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.isCentralSplitTorus.isSplitSubtorus.1
  let := Fintype.ofFinite I
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  let H := Lp ℂ 2 (canonicalMeasure F G)
  let C := fullAEL2CuspidalSubmodule F G parabolicDynamic hG T i hi I e hs.1.2
  let ρ := fullAEL2CuspidalBoundedRightAction F G parabolicDynamic hG T i hi I e hs.1.2
  let U := canonicalL2Equiv F G
  let L : C →ₗᵢ[ℂ] H := U.toLinearIsometry.comp C.subtypeₗᵢ
  have hLj (a : AdelicGroupPoints F G) (x : C) : L (ρ a x) = π a (L x) :=
    canonicalL2Equiv_rightAction F G centralSplitTorusCharacter hG
      (haarQuotientMeasureRightInvariant F G T i hi I e hs.1.2) a x.val
  have hcpt := groupSchemeFullAEL2CuspidalCompactness.{0} F G parabolicDynamic hG T i hi I e
    hs.1.2
  obtain ⟨A, hA, hsum, -⟩ := groupSchemeFullAEL2CuspidalDecomposition.{0} F G parabolicDynamic
    hG T i hi I e hs.1.2 hcpt
  let : ∀ W : A, CompleteSpace W.val := fun W => (hA W.val W.2).2.1.completeSpace_coe
  have hclosed := L.isometry.isClosedEmbedding
  let P : A → Submodule ℂ H := fun W => W.val.map L.toLinearMap
  have hPclosed (W : A) : IsClosed (P W : Set H) :=
    hclosed.isClosedMap _ (hA W.val W.2).2.1
  let hPc : ∀ W, CompleteSpace (P W) := fun W => (hPclosed W).completeSpace_coe
  refine ⟨A, P, hPc, fun W => isIrreducibleSubrepresentation_map_of_intertwines L
    (fun a => ρ a) π hLj W.val (hA W.val W.2), ?_, ?_, ?_⟩
  · -- cuspidality
    rintro W _ ⟨y, -, rfl⟩
    apply (mem_canonicalFullAEL2CuspidalSubmodule_iff F G centralSplitTorusCharacter
      parabolicDynamic hG _).mpr
    change U.symm (U y.val) ∈ _
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact y.2
  · -- orthogonality
    rintro W W' hWW' _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change inner ℂ (L x) (L y) = 0
    rw [L.inner_map_map]
    exact hsum.OrthogonalFamily hWW' ⟨x, hx⟩ ⟨y, hy⟩
  · -- trace expansion
    intro f hf htc hcusp
    let Af := canonicalIntegratedAction F G hG f hf
    let B := haarQuotientL2IntegratedAction F G T i hi I e hs.1.2 Measure.haar f hf
    have hU (v) : U (B v) = Af (U v) :=
      splitComponentL2Equiv_integratedAction F G hi hj hs Measure.haar f hf I e v
    have hS (φ) : B φ ∈ C := by
      have h := (mem_canonicalFullAEL2CuspidalSubmodule_iff F G centralSplitTorusCharacter
        parabolicDynamic hG (U (B φ))).mp (by rw [hU]; exact hcusp _)
      rwa [LinearIsometryEquiv.symm_apply_apply] at h
    exact hasSum_compression_trace_of_isometry C U (fun W : A => W.val) hsum B Af hU hS htc

end Langlands.TraceFormula
