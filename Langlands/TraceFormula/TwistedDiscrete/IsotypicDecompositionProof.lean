import Langlands.TraceFormula.TwistedDiscrete.TransportStatement
import Langlands.TraceFormula.L2Factorization.IrreducibleTransfer

/-! # Isotypic decomposition of the discrete part: proof

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
printed pp. 1203–1206, decompose the discrete spectrum into isotypic components. This module
proves `IsotypicDecompositionStatement` for a norm-preserving representation `ρ` of a group on
a complex Hilbert space `H`:

* `mem_equivalentIrreducibles_of_not_isOrtho`: two irreducible subrepresentations that are not
  orthogonal are unitarily equivalent (Schur's lemma applied to the orthogonal projection of one
  onto the other);
* `isOrtho_isotypicPart`: the isotypic parts of inequivalent irreducibles are orthogonal;
* `isotypicPart_eq_iff`: two irreducibles have the same isotypic part exactly when they are
  unitarily equivalent;
* `topologicalClosure_sSup_isotypicParts`: the isotypic parts span a dense subspace of the
  discrete part;
* `IsInBicommutant.mapsTo`: an operator of the bicommutant preserves every closed invariant
  subspace;
* `topologicalClosure_span_values_eq_isotypicPart`: the closed span of the values of all bounded
  intertwiners out of an irreducible `P` is the isotypic part of `P`, and
  `multiplicity_le_isotypicPart`: the multiplicity space of `P` lies in it.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete

open Langlands.Analysis Langlands.TraceFormula.L2Factorization
  Langlands.TraceFormula.IsotypicTrace

universe uG uH

section Isotypic

variable {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Representation ℂ G H} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)

/-- The irreducible subrepresentations of `ρ` are the irreducible invariant subspaces of its
bounded action. -/
theorem isIrreducibleInvariantSubspace_boundedAction_iff {V : Submodule ℂ H} :
    IsIrreducibleInvariantSubspace (boundedAction ρ hρ) V ↔
      IsIrreducibleSubrepresentation ρ V := by
  constructor
  · rintro ⟨h0, hc, hi, hm⟩
    exact ⟨hc, h0, fun g x hx => by simpa using hi g x hx,
      fun Q hQ hQc hQi => hm Q hQ hQc fun g x hx => by simpa using hQi g x hx⟩
  · rintro ⟨hc, h0, hi, hm⟩
    exact ⟨h0, hc, fun g x hx => by simpa using hi g x hx,
      fun Q hQ hQc hQi => hm Q hQ hQc fun g x hx => by simpa using hQi g x hx⟩

/-- An irreducible subrepresentation is unitarily equivalent to itself. -/
theorem mem_equivalentIrreducibles_self {V : Submodule ℂ H}
    (hV : IsIrreducibleSubrepresentation ρ V) :
    V ∈ equivalentIrreducibles (boundedAction ρ hρ) V :=
  ⟨(isIrreducibleInvariantSubspace_boundedAction_iff hρ).2 hV,
    LinearIsometryEquiv.refl ℂ V, fun _ _ => rfl⟩

/-- An irreducible subrepresentation lies in its isotypic part. -/
theorem le_isotypicPart {V : Submodule ℂ H} (hV : IsIrreducibleSubrepresentation ρ V) :
    V ≤ isotypicPart ρ hρ V :=
  (le_sSup (mem_equivalentIrreducibles_self hρ hV)).trans (Submodule.le_topologicalClosure _)

/-- An isotypic part lies in the discrete part. -/
theorem isotypicPart_le_discretePart (V : Submodule ℂ H) :
    isotypicPart ρ hρ V ≤ discretePart ρ :=
  Submodule.topologicalClosure_mono (sSup_le_sSup fun _ hQ =>
    (isIrreducibleInvariantSubspace_boundedAction_iff hρ).1 hQ.1)

/-- An isotypic part is invariant. -/
theorem isotypicPart_invariant (V : Submodule ℂ H) :
    ∀ g, ∀ x ∈ isotypicPart ρ hρ V, ρ g x ∈ isotypicPart ρ hρ V :=
  topologicalClosure_sSup_invariant ρ hρ _ fun _ hQ g x hx => by
    simpa using hQ.1.2.2.1 g x hx

/-- Orthogonality passes to the closures. -/
theorem isOrtho_topologicalClosure {A B : Submodule ℂ H} (h : A ⟂ B) :
    A.topologicalClosure ⟂ B.topologicalClosure := by
  have hA : A.topologicalClosure ⟂ B :=
    Submodule.topologicalClosure_minimal A h (Submodule.isClosed_orthogonal B)
  have hB : B.topologicalClosure ⟂ A.topologicalClosure :=
    Submodule.topologicalClosure_minimal B hA.symm
      (Submodule.isClosed_orthogonal A.topologicalClosure)
  exact hB.symm

/-- Unitarily equivalent irreducibles have the same equivalent irreducibles. -/
theorem equivalentIrreducibles_eq_of_mem {V W : Submodule ℂ H}
    (hV : IsIrreducibleSubrepresentation ρ V)
    (hWV : W ∈ equivalentIrreducibles (boundedAction ρ hρ) V) :
    equivalentIrreducibles (boundedAction ρ hρ) V =
      equivalentIrreducibles (boundedAction ρ hρ) W := by
  have hVi := (isIrreducibleInvariantSubspace_boundedAction_iff hρ).2 hV
  ext Q
  constructor
  · rintro ⟨hQ, hQV⟩
    exact ⟨hQ, hQV.trans (hWV.2.symm (hQ := hVi.2.2.1))⟩
  · rintro ⟨hQ, hQW⟩
    exact ⟨hQ, hQW.trans hWV.2⟩

variable [CompleteSpace H]

/-- **Schur orthogonality.** Two irreducible subrepresentations `V` and `W` that are not
orthogonal are unitarily equivalent: the orthogonal projection onto `W` does not vanish on `V`,
so by Schur's lemma a positive multiple of its restriction to `V` is an isometric intertwiner
`V → W`, whose range is a nonzero closed invariant subspace of the irreducible `W`. -/
theorem mem_equivalentIrreducibles_of_not_isOrtho {V W : Submodule ℂ H}
    (hV : IsIrreducibleSubrepresentation ρ V) (hW : IsIrreducibleSubrepresentation ρ W)
    (h : ¬ V ⟂ W) : V ∈ equivalentIrreducibles (boundedAction ρ hρ) W := by
  have : CompleteSpace V := hV.1.completeSpace_coe
  have : CompleteSpace W := hW.1.completeSpace_coe
  have hVi := (isIrreducibleInvariantSubspace_boundedAction_iff hρ).2 hV
  have hWi := (isIrreducibleInvariantSubspace_boundedAction_iff hρ).2 hW
  have hπ : ∀ g x y, inner ℂ (boundedAction ρ hρ g x) (boundedAction ρ hρ g y) = inner ℂ x y :=
    boundedAction_inner hρ
  have hβ := restrictAction_inner (boundedAction ρ hρ) W hWi.2.2.1 hπ
  -- The projection onto `W` does not vanish on `V`.
  obtain ⟨v, hv⟩ : ∃ v : V, W.orthogonalProjectionOnto (v : H) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply h
    refine (Submodule.orthogonalProjectionOnto_comp_subtypeL_eq_zero_iff.1
      (ContinuousLinearMap.ext fun v => ?_)).symm
    simpa using hcon v
  -- The projection onto `W` intertwines the actions.
  have hA : ∀ g x, W.orthogonalProjectionOnto (boundedAction ρ hρ g x) =
      restrictAction (boundedAction ρ hρ) W hWi.2.2.1 g (W.orthogonalProjectionOnto x) := by
    intro g x
    apply Subtype.ext
    simp only [restrictAction_apply, Submodule.coe_orthogonalProjectionOnto_apply,
      boundedAction_apply]
    exact starProjection_map_comm ρ hρ hW.2.2.1 g x
  obtain ⟨U, hU⟩ := exists_linearIsometry_intertwining (boundedAction ρ hρ)
    (restrictAction (boundedAction ρ hρ) W hWi.2.2.1) hπ hβ V hVi.2.2.1 hVi.2.2.2
    W.orthogonalProjectionOnto hA v.2 hv
  -- The range of `U` is all of `W`.
  have hrange : LinearMap.range U.toLinearMap = ⊤ := by
    rcases restrictAction_irreducible (boundedAction ρ hρ) W hWi.2.2.1 hWi.2.2.2
      (LinearMap.range U.toLinearMap) (isClosed_range_linearIsometry U)
      (range_linearIsometry_invariant U hU) with h' | h'
    · exact absurd h' (range_linearIsometry_ne_bot U hVi.1)
    · exact h'
  refine ⟨hVi, LinearIsometryEquiv.ofSurjective U (LinearMap.range_eq_top.1 hrange),
    fun g x => ?_⟩
  exact congrArg Subtype.val (hU g x)

/-- **Orthogonality of isotypic parts.** If `W` is not unitarily equivalent to `V`, the
isotypic parts of `V` and `W` are orthogonal. -/
theorem isOrtho_isotypicPart {V W : Submodule ℂ H} (hW : IsIrreducibleSubrepresentation ρ W)
    (h : W ∉ equivalentIrreducibles (boundedAction ρ hρ) V) :
    isotypicPart ρ hρ V ⟂ isotypicPart ρ hρ W := by
  have hWi := (isIrreducibleInvariantSubspace_boundedAction_iff hρ).2 hW
  apply isOrtho_topologicalClosure
  rw [Submodule.isOrtho_sSup_left]
  intro Q hQ
  rw [Submodule.isOrtho_sSup_right]
  intro Q' hQ'
  by_contra hQQ'
  have hQQ := mem_equivalentIrreducibles_of_not_isOrtho hρ
    ((isIrreducibleInvariantSubspace_boundedAction_iff hρ).1 hQ.1)
    ((isIrreducibleInvariantSubspace_boundedAction_iff hρ).1 hQ'.1) hQQ'
  -- `W ≅ Q' ≅ Q ≅ V`.
  have h1 : UnitarilyEquivalentSubspaces (boundedAction ρ hρ) W Q' hWi.2.2.1 := hQ'.2.symm
  have h2 : UnitarilyEquivalentSubspaces (boundedAction ρ hρ) Q' Q hQ'.1.2.2.1 := hQQ.2.symm
  exact h ⟨hWi, h1.trans (h2.trans hQ.2)⟩

/-- Two irreducibles have the same isotypic part exactly when they are unitarily
equivalent. -/
theorem isotypicPart_eq_iff {V W : Submodule ℂ H} (hV : IsIrreducibleSubrepresentation ρ V)
    (hW : IsIrreducibleSubrepresentation ρ W) :
    isotypicPart ρ hρ V = isotypicPart ρ hρ W ↔
      W ∈ equivalentIrreducibles (boundedAction ρ hρ) V := by
  constructor
  · intro hEq
    by_contra hWV
    have h := isOrtho_isotypicPart hρ hW hWV
    rw [← hEq, Submodule.isOrtho_self] at h
    exact hV.2.1 (eq_bot_iff.2 ((le_isotypicPart hρ hV).trans h.le))
  · intro hWV
    unfold isotypicPart
    rw [equivalentIrreducibles_eq_of_mem hρ hV hWV]

omit [CompleteSpace H] in
/-- The isotypic parts span a dense subspace of the discrete part. -/
theorem topologicalClosure_sSup_isotypicParts :
    (sSup (isotypicParts ρ hρ)).topologicalClosure = discretePart ρ := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (sSup_le ?_)
      (Submodule.isClosed_topologicalClosure _)
    rintro E ⟨V, -, rfl⟩
    exact isotypicPart_le_discretePart hρ V
  · refine discretePart_le_of_forall_le ρ (Submodule.isClosed_topologicalClosure _) ?_
    intro V hV
    exact (le_isotypicPart hρ hV).trans
      ((le_sSup (s := isotypicParts ρ hρ) ⟨V, hV, rfl⟩).trans
        (Submodule.le_topologicalClosure _))

include hρ in
/-- An operator in the bicommutant of `ρ` maps every closed invariant subspace into itself:
it commutes with the orthogonal projection onto the subspace. -/
theorem IsInBicommutant.mapsTo {X : H →L[ℂ] H} (hX : IsInBicommutant ρ X)
    {Q : Submodule ℂ H} (hQc : IsClosed (Q : Set H)) (hQi : ∀ g, ∀ x ∈ Q, ρ g x ∈ Q) :
    ∀ x ∈ Q, X x ∈ Q := by
  have : CompleteSpace Q := hQc.completeSpace_coe
  intro x hx
  have hcomm := hX Q.starProjection fun g y => starProjection_map_comm ρ hρ hQi g y
  have h2 : X (Q.starProjection x) = Q.starProjection (X x) := DFunLike.congr_fun hcomm.eq x
  rw [Submodule.starProjection_eq_self_iff.2 hx] at h2
  exact Submodule.starProjection_eq_self_iff.1 h2.symm

/-- The values of a bounded intertwiner out of an irreducible `P` lie in the isotypic part of
`P`: by Schur's lemma (`inner_intertwiners`) the intertwiner is a multiple of an isometric
intertwiner, whose range is an irreducible subrepresentation equivalent to `P`. -/
theorem apply_mem_isotypicPart (P : PointedIrreducible ρ) {T : P.space →L[ℂ] H}
    (hT : T ∈ intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)) (x : P.space) :
    T x ∈ isotypicPart ρ hρ P.space := by
  set r : ℝ := ‖T P.point‖ with hr
  have hnorm : ∀ y : P.space, ‖T y‖ = r * ‖y‖ := by
    intro y
    have h := inner_intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)
      (boundedAction_inner hρ) (P.minimal hρ) P.point P.norm_point hT hT y y
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K] at h
    have h' : ‖T y‖ ^ 2 = (r * ‖y‖) ^ 2 := by
      rw [mul_pow]
      exact_mod_cast h
    exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      two_ne_zero).1 h'
  by_cases hr0 : r = 0
  · have hTx : T x = 0 := by rw [← norm_eq_zero, hnorm, hr0, zero_mul]
    rw [hTx]
    exact Submodule.zero_mem _
  have hrpos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
  let U : P.space →ₗᵢ[ℂ] H :=
    { toLinearMap := (((r⁻¹ : ℝ) : ℂ) • T).toLinearMap
      norm_map' := fun y => by
        change ‖((r⁻¹ : ℝ) : ℂ) • T y‖ = ‖y‖
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrpos),
          hnorm, ← mul_assoc, inv_mul_cancel₀ hr0, one_mul] }
  have hU : ∀ g (y : P.space),
      U (restrictAction (boundedAction ρ hρ) P.space (P.invariant hρ) g y) =
        boundedAction ρ hρ g (U y) := by
    intro g y
    change ((r⁻¹ : ℝ) : ℂ) •
        T (restrictAction (boundedAction ρ hρ) P.space (P.invariant hρ) g y) =
      boundedAction ρ hρ g (((r⁻¹ : ℝ) : ℂ) • T y)
    rw [(mem_intertwiners.1 hT).2 g y, map_smul]
  -- The range of `U` is an irreducible subrepresentation equivalent to `P`.
  have hRi : IsIrreducibleInvariantSubspace (boundedAction ρ hρ)
      (LinearMap.range U.toLinearMap) :=
    ⟨range_linearIsometry_ne_bot U P.irreducible.2.1, isClosed_range_linearIsometry U,
      range_linearIsometry_invariant U hU, range_linearIsometry_irreducible (P.minimal hρ) U hU⟩
  have hPR : UnitarilyEquivalentSubspaces (boundedAction ρ hρ) P.space
      (LinearMap.range U.toLinearMap) (P.invariant hρ) :=
    ⟨linearIsometryRangeEquiv U, fun g y => hU g y⟩
  have hRmem : LinearMap.range U.toLinearMap ∈
      equivalentIrreducibles (boundedAction ρ hρ) P.space :=
    ⟨hRi, hPR.symm⟩
  have hTx : T x = ((r : ℝ) : ℂ) • U x := by
    change T x = ((r : ℝ) : ℂ) • (((r⁻¹ : ℝ) : ℂ) • T x)
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr0, Complex.ofReal_one, one_smul]
  rw [hTx]
  exact Submodule.le_topologicalClosure _
    (le_sSup hRmem (Submodule.smul_mem _ _ (LinearMap.mem_range_self U.toLinearMap x)))

/-- **The isotypic part as the closed span of the values of intertwiners.** For an irreducible
`P` (a `PointedIrreducible ρ`), the closed span of the values `T x`, over all bounded
intertwiners `T : P.space →L[ℂ] H` and all `x ∈ P.space`, is the isotypic part of `P.space`.
The intertwiners are the operators `T_m` (`L2Factorization.lift`) indexed by the multiplicity
space `M = multiplicity hρ P`, so the isotypic part is the closed span of the vectors `T_m x`,
which correspond to the tensors `x ⊗ m` when the isotypic part is written as `P.space ⊗ M`. -/
theorem topologicalClosure_span_values_eq_isotypicPart (P : PointedIrreducible ρ) :
    (Submodule.span ℂ
        (values (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ))).topologicalClosure =
      isotypicPart ρ hρ P.space := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rw [Submodule.span_le]
    rintro _ ⟨T, hT, x, rfl⟩
    exact apply_mem_isotypicPart hρ P hT x
  · unfold isotypicPart
    apply Submodule.topologicalClosure_mono
    refine sSup_le fun Q hQ => ?_
    obtain ⟨e, he⟩ := hQ.2.symm (hQ := P.invariant hρ)
    intro q hq
    apply Submodule.subset_span
    refine ⟨Q.subtypeL ∘L e.toContinuousLinearEquiv.toContinuousLinearMap,
      mem_intertwiners.2 ⟨fun _ => Submodule.mem_top, fun g y => he g y⟩, e.symm ⟨q, hq⟩, ?_⟩
    change ((e (e.symm ⟨q, hq⟩) : Q) : H) = q
    rw [LinearIsometryEquiv.apply_symm_apply]

/-- The multiplicity space of an irreducible `P` lies in the isotypic part of `P`. -/
theorem multiplicity_le_isotypicPart (P : PointedIrreducible ρ) :
    multiplicity hρ P ≤ isotypicPart ρ hρ P.space := by
  intro m hm
  obtain ⟨T, hT, rfl⟩ := (mem_multiplicitySpace (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)
    (boundedAction_inner hρ) (P.minimal hρ) P.point P.norm_point).1 hm
  exact apply_mem_isotypicPart hρ P hT P.point

end Isotypic

/-- **Isotypic decomposition of the discrete part** (Mœglin–Waldspurger X.5.1). -/
theorem isotypicDecomposition : IsotypicDecompositionStatement.{uG, uH} := by
  intro G _ H _ _ _ ρ hρ
  refine ⟨fun V hV => ⟨le_isotypicPart hρ hV, isotypicPart_le_discretePart hρ V,
      isotypicPart_invariant hρ V⟩,
    fun V W hV hW => ⟨isotypicPart_eq_iff hρ hV hW, fun hne => isOrtho_isotypicPart hρ hW
      fun hWV => hne ((isotypicPart_eq_iff hρ hV hW).2 hWV)⟩,
    topologicalClosure_sSup_isotypicParts hρ,
    fun X hX Q hQc hQi => hX.mapsTo hρ hQc hQi⟩

end Langlands.TraceFormula.TwistedDiscrete
