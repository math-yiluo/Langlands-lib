import Langlands.TraceFormula.TwistedDiscrete.TransportStatement
import Langlands.TraceFormula.L2Factorization.IrreducibleTransfer
import Langlands.TraceFormula.TwistedDiscrete.IntertwinerNorm

/-! # The twist on the multiplicity space: proof

`multiplicityTwist` proves `MultiplicityTwistStatement`. For an irreducible subrepresentation
`P` with unit vector `w₀`:

* By `norm_intertwiner_apply` from `IntertwinerNorm`, a bounded intertwiner
  `T : P.space → H` satisfies `‖T v‖ = ‖T w₀‖ ‖v‖` by Schur orthogonality
  (`L2Factorization.inner_intertwiners`).
* `mem_isotypicPart_of_mem_multiplicity`: `T / ‖T w₀‖` is an isometric intertwiner, whose range
  is an irreducible subrepresentation equivalent to `P` containing `T w₀`;
* `lift_apply_point`: the intertwiner `T_m` takes the value `m` at `w₀`;
* `norm_twistedMultiplicityOperator`, `surjective_twistedMultiplicityOperator`: `B_A` is a
  surjective isometry, with inverse induced by `T ↦ U⁻¹ ∘ T ∘ A`;
* `exists_circle_twistedMultiplicityOperator`: `A⁻¹ A'` commutes with the action on `P`, so it is
  a scalar `c` of absolute value one (Schur's lemma), and `B_{A'} = c⁻¹ B_A`.

The twisted operator is that of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.5.1, printed p. 1204; these facts on the multiplicity space are standard
facts on unitary representations, used there without being stated.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.L2Factorization
  Langlands.TraceFormula.IsotypicTrace

universe uG uH

section

variable {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {ρ : Representation ℂ G H} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)

/-- **The multiplicity space lies in the isotypic part.** A nonzero value `T w₀` of a bounded
intertwiner `T : P.space → H` lies in the range of the isometric intertwiner `T / ‖T w₀‖`,
an irreducible subrepresentation unitarily equivalent to `P.space`. -/
theorem mem_isotypicPart_of_mem_multiplicity (P : PointedIrreducible ρ) {x : H}
    (hx : x ∈ multiplicity hρ P) : x ∈ isotypicPart ρ hρ P.space := by
  obtain ⟨T, hT, rfl⟩ := (mem_multiplicitySpace (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)
    (boundedAction_inner hρ) (P.minimal hρ) P.point P.norm_point).mp hx
  by_cases h0 : T P.point = 0
  · rw [h0]
    exact Submodule.zero_mem _
  set r : ℝ := ‖T P.point‖ with hr
  have hr0 : r ≠ 0 := norm_ne_zero_iff.mpr h0
  have hrpos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
  let V : P.space →ₗᵢ[ℂ] H :=
    { toLinearMap := (((r⁻¹ : ℝ) : ℂ) • T).toLinearMap
      norm_map' := fun v => by
        change ‖((r⁻¹ : ℝ) : ℂ) • T v‖ = ‖v‖
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrpos),
          norm_intertwiner_apply hρ P hT, ← hr, ← mul_assoc, inv_mul_cancel₀ hr0, one_mul] }
  have hV : ∀ g (v : P.space),
      V (restrictAction (boundedAction ρ hρ) P.space (P.invariant hρ) g v) =
        boundedAction ρ hρ g (V v) := by
    intro g v
    change ((r⁻¹ : ℝ) : ℂ) •
        T (restrictAction (boundedAction ρ hρ) P.space (P.invariant hρ) g v) =
      boundedAction ρ hρ g (((r⁻¹ : ℝ) : ℂ) • T v)
    rw [hT.2 g v, map_smul]
  have hQinv := range_linearIsometry_invariant V hV
  have hQ : IsIrreducibleInvariantSubspace (boundedAction ρ hρ) (LinearMap.range V.toLinearMap) :=
    ⟨range_linearIsometry_ne_bot V P.irreducible.2.1, isClosed_range_linearIsometry V, hQinv,
      range_linearIsometry_irreducible (P.minimal hρ) V hV⟩
  have hQeq : LinearMap.range V.toLinearMap ∈
      equivalentIrreducibles (boundedAction ρ hρ) P.space := by
    refine ⟨hQ, (linearIsometryRangeEquiv V).symm, fun g y => ?_⟩
    obtain ⟨v, rfl⟩ := (linearIsometryRangeEquiv V).surjective y
    have h1 : (⟨boundedAction ρ hρ g (linearIsometryRangeEquiv V v),
        hQ.2.2.1 g _ (linearIsometryRangeEquiv V v).2⟩ : LinearMap.range V.toLinearMap) =
        linearIsometryRangeEquiv V
          (restrictAction (boundedAction ρ hρ) P.space (P.invariant hρ) g v) := by
      apply Subtype.ext
      change boundedAction ρ hρ g (V v) =
        V (restrictAction (boundedAction ρ hρ) P.space (P.invariant hρ) g v)
      rw [hV]
    rw [h1, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply,
      restrictAction_apply]
  have hxQ : T P.point ∈ LinearMap.range V.toLinearMap := by
    refine ⟨((r : ℝ) : ℂ) • P.point, ?_⟩
    change ((r⁻¹ : ℝ) : ℂ) • T (((r : ℝ) : ℂ) • P.point) = T P.point
    rw [map_smul, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr0, Complex.ofReal_one,
      one_smul]
  exact Submodule.le_topologicalClosure _ (le_sSup hQeq hxQ)

/-- The intertwiner `T_m` attached to a point `m` of the multiplicity space takes the value `m`
at the chosen unit vector (`L2Factorization.lift_apply_w₀` for `multiplicity hρ P`). -/
theorem lift_apply_point (P : PointedIrreducible ρ) (m : multiplicity hρ P) :
    ((lift (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
      (P.minimal hρ) P.point P.norm_point m :
        intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)) : P.space →L[ℂ] H)
      P.point = m :=
  lift_apply_w₀ (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
    (P.minimal hρ) P.point P.norm_point m

variable {θ : G ≃* G} {ω : G →* Circle} {U : H ≃ₗᵢ[ℂ] H}

/-- **`B_A` is norm-preserving**: `‖U (T_m (A⁻¹ w₀))‖ = ‖T_m w₀‖ ‖A⁻¹ w₀‖ = ‖m‖`. -/
theorem norm_twistedMultiplicityOperator (hU : TwistCovariant ρ θ ω U) (P : PointedIrreducible ρ)
    (A : P.space ≃ₗᵢ[ℂ] P.space) (hA : IsTwistedSelfIntertwiner ρ θ ω P.space A)
    (m : multiplicity hρ P) : ‖twistedMultiplicityOperator hρ hU P A hA m‖ = ‖m‖ := by
  change ‖(twistedMultiplicityOperator hρ hU P A hA m : H)‖ = ‖(m : H)‖
  rw [twistedMultiplicityOperator_apply, LinearIsometryEquiv.norm_map,
    norm_intertwiner_apply hρ P (lift_mem (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)
      (boundedAction_inner hρ) (P.minimal hρ) P.point P.norm_point m),
    lift_apply_point, LinearIsometryEquiv.norm_map, P.norm_point, mul_one]

/-- **`B_A` is surjective**: `m'` is the image of the value at `w₀` of the intertwiner
`U⁻¹ ∘ T_{m'} ∘ A`. -/
theorem surjective_twistedMultiplicityOperator (hU : TwistCovariant ρ θ ω U)
    (P : PointedIrreducible ρ) (A : P.space ≃ₗᵢ[ℂ] P.space)
    (hA : IsTwistedSelfIntertwiner ρ θ ω P.space A) :
    Function.Surjective (twistedMultiplicityOperator hρ hU P A hA) := by
  intro m'
  set S : P.space →L[ℂ] H := ((lift (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)
    (boundedAction_inner hρ) (P.minimal hρ) P.point P.norm_point m' :
      intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)) : P.space →L[ℂ] H) with hS
  have hSmem : S ∈ intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) :=
    lift_mem (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
      (P.minimal hρ) P.point P.norm_point m'
  let T : P.space →L[ℂ] H := U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L S ∘L
    A.toContinuousLinearEquiv.toContinuousLinearMap
  have hT : T ∈ intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) := by
    refine ⟨fun _ => Submodule.mem_top, fun g w => ?_⟩
    set r := restrictAction (boundedAction ρ hρ) P.space (P.invariant hρ) g w with hr
    have hAr : ρ (θ g) (A w : H) = (ω g : ℂ) • (A r : H) :=
      hA g w r (by rw [hr, restrictAction_apply, boundedAction_apply])
    have h2 : restrictAction (boundedAction ρ hρ) P.space (P.invariant hρ) (θ g) (A w) =
        (ω g : ℂ) • A r := by
      apply Subtype.ext
      rw [restrictAction_apply, boundedAction_apply, hAr]
      rfl
    have h3 : S (restrictAction (boundedAction ρ hρ) P.space (P.invariant hρ) (θ g) (A w)) =
        boundedAction ρ hρ (θ g) (S (A w)) := hSmem.2 (θ g) (A w)
    have h4 := hU g (U.symm (S (A w)))
    rw [LinearIsometryEquiv.apply_symm_apply] at h4
    rw [h2, map_smul, boundedAction_apply, h4] at h3
    have h5 : S (A r) = U (ρ g (U.symm (S (A w)))) :=
      smul_right_injective H (Circle.coe_ne_zero (ω g)) h3
    change U.symm (S (A r)) = boundedAction ρ hρ g (U.symm (S (A w)))
    rw [h5, LinearIsometryEquiv.symm_apply_apply, boundedAction_apply]
  refine ⟨evalPoint (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
    (P.minimal hρ) P.point P.norm_point ⟨T, hT⟩, ?_⟩
  apply Subtype.ext
  change U (((lift (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
    (P.minimal hρ) P.point P.norm_point (evalPoint (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)
      (boundedAction_inner hρ) (P.minimal hρ) P.point P.norm_point ⟨T, hT⟩) :
        intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)) : P.space →L[ℂ] H)
      (A.symm P.point)) =
    (m' : H)
  rw [lift_eval]
  change U (U.symm (S (A (A.symm P.point)))) = (m' : H)
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply, hS,
    lift_apply_point]

/-- **Uniqueness of the twisted self-intertwiner up to a scalar.** `A⁻¹ A'` commutes with the
action on `P.space`, hence is a scalar `c` (Schur's lemma) of absolute value one, and then
`B_{A'} = c⁻¹ B_A`. -/
theorem exists_circle_twistedMultiplicityOperator (hU : TwistCovariant ρ θ ω U)
    (P : PointedIrreducible ρ) (A : P.space ≃ₗᵢ[ℂ] P.space)
    (hA : IsTwistedSelfIntertwiner ρ θ ω P.space A) (A' : P.space ≃ₗᵢ[ℂ] P.space)
    (hA' : IsTwistedSelfIntertwiner ρ θ ω P.space A') :
    ∃ c : Circle, (∀ x, A' x = (c : ℂ) • A x) ∧
      ∀ m, twistedMultiplicityOperator hρ hU P A' hA' m =
        (c : ℂ)⁻¹ • twistedMultiplicityOperator hρ hU P A hA m := by
  let Z : Archimedean.boundedIntertwiners
      (restrictAction (boundedAction ρ hρ) P.space (P.invariant hρ))
      (restrictAction (boundedAction ρ hρ) P.space (P.invariant hρ)) :=
    ⟨A.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      A'.toContinuousLinearEquiv.toContinuousLinearMap, fun g x => by
      change A.symm (A' (restrictAction (boundedAction ρ hρ) P.space (P.invariant hρ) g x)) =
        restrictAction (boundedAction ρ hρ) P.space (P.invariant hρ) g (A.symm (A' x))
      set r := restrictAction (boundedAction ρ hρ) P.space (P.invariant hρ) g x with hr
      set s := restrictAction (boundedAction ρ hρ) P.space (P.invariant hρ) g (A.symm (A' x))
        with hs
      have h1 : ρ (θ g) (A' x : H) = (ω g : ℂ) • (A' r : H) :=
        hA' g x r (by rw [hr, restrictAction_apply, boundedAction_apply])
      have h2 : ρ (θ g) (A (A.symm (A' x)) : H) = (ω g : ℂ) • (A s : H) :=
        hA g (A.symm (A' x)) s (by rw [hs, restrictAction_apply, boundedAction_apply])
      rw [LinearIsometryEquiv.apply_symm_apply, h1] at h2
      have h3 : A' r = A s :=
        Subtype.ext (smul_right_injective H (Circle.coe_ne_zero (ω g)) h2)
      rw [h3, LinearIsometryEquiv.symm_apply_apply]⟩
  obtain ⟨c, hc⟩ := boundedIntertwiners_self_eq_smul (boundedAction ρ hρ) P.space
    (P.invariant hρ) (boundedAction_inner hρ) (P.minimal hρ) P.point P.norm_point Z
  have hZ : ∀ x, A.symm (A' x) = c • x := fun x => by
    have h := congrArg (fun L : P.space →L[ℂ] P.space => L x) hc
    simp only [smul_apply, ContinuousLinearMap.id_apply] at h
    exact h
  have hA'A : ∀ x, A' x = c • A x := fun x => by
    rw [← map_smul, ← hZ x, LinearIsometryEquiv.apply_symm_apply]
  have hc1 : ‖c‖ = 1 := by
    have h := congrArg norm (hA'A P.point)
    rw [LinearIsometryEquiv.norm_map, norm_smul, LinearIsometryEquiv.norm_map, P.norm_point,
      mul_one] at h
    exact h.symm
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc1
  refine ⟨⟨c, mem_sphere_zero_iff_norm.2 hc1⟩, hA'A, fun m => ?_⟩
  have hsymm : A'.symm P.point = c⁻¹ • A.symm P.point := by
    rw [LinearIsometryEquiv.symm_apply_eq, map_smul, hA'A, LinearIsometryEquiv.apply_symm_apply,
      smul_smul, inv_mul_cancel₀ hc0, one_smul]
  apply Subtype.ext
  change (twistedMultiplicityOperator hρ hU P A' hA' m : H) =
    c⁻¹ • (twistedMultiplicityOperator hρ hU P A hA m : H)
  rw [twistedMultiplicityOperator_apply, twistedMultiplicityOperator_apply, hsymm, map_smul,
    map_smul]

end

/-- **The twist on the multiplicity space** (`MultiplicityTwistStatement`). -/
theorem multiplicityTwist : MultiplicityTwistStatement.{uG, uH} := by
  intro G _ H _ _ _ ρ hρ θ ω U hU P
  exact ⟨fun _ hx => mem_isotypicPart_of_mem_multiplicity hρ P hx, fun A hA =>
    ⟨norm_twistedMultiplicityOperator hρ hU P A hA,
      surjective_twistedMultiplicityOperator hρ hU P A hA,
      fun A' hA' => exists_circle_twistedMultiplicityOperator hρ hU P A hA A' hA'⟩⟩

end Langlands.TraceFormula.TwistedDiscrete
