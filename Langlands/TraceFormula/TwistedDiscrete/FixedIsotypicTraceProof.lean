import Langlands.TraceFormula.TwistedDiscrete.TraceStatement
import Langlands.TraceFormula.TwistedDiscrete.IntertwinerNorm

/-! # The twisted trace on a fixed isotypic part

`fixedIsotypicTrace` proves `FixedIsotypicTraceStatement`. Notation: `W` is the irreducible
subrepresentation `P.space` with unit vector `w₀ = P.point`, `E` its isotypic part, the
intertwiners are the bounded intertwiners from `W` to `H` (`L2Factorization.intertwiners` with
target `⊤`), `T_m` is the intertwiner with value `m` at `w₀` for `m` in the multiplicity space
`M`, `X_W` is the compression of `X` to `W` and `B_A` is `twistedMultiplicityOperator`.

* `intertwiner_apply_mem_isotypicPart`: the values of every intertwiner lie in `E` (a nonzero
  intertwiner is a multiple of an isometry, whose image is an irreducible subspace unitarily
  equivalent to `W`); `closure_span_values_eq_isotypicPart`: they span a dense subspace of `E`
  (every irreducible subspace unitarily equivalent to `W` is the image of an intertwiner).
* `bicommutant_apply_intertwiner`: `X (T w) = T (X_W w)`, since `T ∘ P_W` commutes with `ρ`.
* `inner_intertwiner_bicommutant_twist`:
  `⟪S w', X U T w⟫ = ⟪S w₀, U T A⁻¹ w₀⟫ ⟪w', X_W A w⟫`.
* `isTraceClass_compression_comp_selfIntertwiner`, `isTraceClass_twistedMultiplicityOperator`:
  the two factors are extracted from `(X U)_E` by evaluation maps and their adjoints.
* `operatorTrace_isotypicPart_eq_mul`: the trace computed in the product Hilbert basis
  `T_{e_k} h_i` of `E`.

The computation is the one behind the spectral side of the twisted trace formula in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.L2Factorization
  Langlands.TraceFormula.IsotypicTrace

universe uG uH

section FixedIsotypic

variable {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {ρ : Representation ℂ G H} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
  (P : PointedIrreducible ρ)

/-- **The values of an intertwiner lie in the isotypic part.** A nonzero intertwiner `T` from
`P.space` to `H` is `‖T w₀‖` times an isometric intertwiner, whose image is an irreducible
subspace unitarily equivalent to `P.space`. -/
theorem intertwiner_apply_mem_isotypicPart {T : P.space →L[ℂ] H}
    (hT : T ∈ intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)) (w : P.space) :
    T w ∈ isotypicPart ρ hρ P.space := by
  have hnorm := norm_intertwiner_apply hρ P hT
  by_cases h0 : T P.point = 0
  · have : T w = 0 := by
      rw [← norm_eq_zero, hnorm, h0, norm_zero, zero_mul]
    rw [this]
    exact Submodule.zero_mem _
  set r : ℝ := ‖T P.point‖ with hr
  have hrpos : 0 < r := norm_pos_iff.2 h0
  let α := boundedAction ρ hρ
  let W := P.space
  have hW : ∀ g, ∀ x ∈ W, α g x ∈ W := P.invariant hρ
  -- the isometric intertwiner `r⁻¹ T`
  let V : W →ₗᵢ[ℂ] H :=
    { toLinearMap := ((r⁻¹ : ℝ) : ℂ) • (T : W →ₗ[ℂ] H)
      norm_map' := fun v => by
        change ‖((r⁻¹ : ℝ) : ℂ) • T v‖ = ‖v‖
        rw [norm_smul, hnorm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hrpos), ← mul_assoc, inv_mul_cancel₀ hrpos.ne', one_mul] }
  have hVapply : ∀ v, V v = ((r⁻¹ : ℝ) : ℂ) • T v := fun v => rfl
  have hVint : ∀ g (v : W), V (restrictAction α W hW g v) = α g (V v) := by
    intro g v
    rw [hVapply, hVapply, hT.2 g v, map_smul]
  let Q : Submodule ℂ H := LinearMap.range V.toLinearMap
  have hQset : (Q : Set H) = Set.range V := LinearMap.coe_range _
  have hQinv : ∀ g, ∀ x ∈ Q, α g x ∈ Q := by
    rintro g _ ⟨v, rfl⟩
    exact ⟨restrictAction α W hW g v, hVint g v⟩
  have hQclosed : IsClosed (Q : Set H) := by
    rw [hQset]
    exact V.isometry.antilipschitzWith.isClosed_range V.isometry.uniformContinuous
  have hQirr : IsIrreducibleInvariantSubspace α Q := by
    refine ⟨?_, hQclosed, hQinv, ?_⟩
    · intro hQ
      have hmem : V P.point ∈ Q := ⟨P.point, rfl⟩
      rw [hQ, Submodule.mem_bot] at hmem
      have h1 : ‖V P.point‖ = 1 := by rw [V.norm_map, P.norm_point]
      rw [hmem, norm_zero] at h1
      exact zero_ne_one h1
    · intro Q' hQ'Q hQ'c hQ'i
      let W' : Submodule ℂ H := (Q'.comap V.toLinearMap).map W.subtype
      have hW'W : W' ≤ W := Submodule.map_subtype_le _ _
      have hW'c : IsClosed (W' : Set H) := by
        have h1 : IsClosed ((V : W → H) ⁻¹' (Q' : Set H)) := hQ'c.preimage V.continuous
        have h2 := P.irreducible.1.isClosedEmbedding_subtypeVal.isClosedMap _ h1
        have h3 : (W' : Set H) = Subtype.val '' ((V : W → H) ⁻¹' (Q' : Set H)) := by
          ext y
          simp [W']
        rw [h3]
        exact h2
      have hW'i : ∀ g, ∀ y ∈ W', ρ g y ∈ W' := by
        rintro g _ ⟨v, hv, rfl⟩
        refine ⟨restrictAction α W hW g v, ?_, ?_⟩
        · change V (restrictAction α W hW g v) ∈ Q'
          rw [hVint]
          exact hQ'i g _ hv
        · simp [α]
      rcases P.irreducible.2.2.2 W' hW'W hW'c hW'i with h | h
      · left
        rw [eq_bot_iff]
        intro y hy
        obtain ⟨v, rfl⟩ := hQ'Q hy
        have hv : (v : H) ∈ W' := ⟨v, hy, rfl⟩
        rw [h] at hv
        have : v = 0 := Subtype.ext ((Submodule.mem_bot ℂ).1 hv)
        simp [this]
      · right
        refine le_antisymm hQ'Q ?_
        rintro _ ⟨v, rfl⟩
        have hv : (v : H) ∈ W' := by rw [h]; exact v.2
        obtain ⟨v', hv', hvv'⟩ := hv
        have : v' = v := Subtype.ext hvv'
        rw [← this]
        exact hv'
  -- the unitary equivalence of `Q` with `W`
  let f : W →ₗᵢ[ℂ] Q :=
    { toLinearMap := V.toLinearMap.rangeRestrict
      norm_map' := fun v => V.norm_map v }
  have hf : Function.Surjective f := LinearMap.surjective_rangeRestrict _
  let e₀ : W ≃ₗᵢ[ℂ] Q := LinearIsometryEquiv.ofSurjective f hf
  have he₀ : ∀ v, (e₀ v : H) = V v := fun v => rfl
  have hQW : UnitarilyEquivalentSubspaces α Q W hQinv := by
    refine ⟨e₀.symm, fun g x => ?_⟩
    set y := e₀.symm x with hy
    have hx : x = e₀ y := by rw [hy, LinearIsometryEquiv.apply_symm_apply]
    have hgx : (⟨α g x, hQinv g x x.2⟩ : Q) = e₀ (restrictAction α W hW g y) := by
      apply Subtype.ext
      rw [he₀, hVint, ← he₀, ← hx]
    rw [hgx, LinearIsometryEquiv.symm_apply_apply, restrictAction_apply]
  have hmem : Q ∈ equivalentIrreducibles α W := ⟨hQirr, hQW⟩
  have hTw : T w ∈ Q := ⟨((r : ℝ) : ℂ) • w, by
    change ((r⁻¹ : ℝ) : ℂ) • T (((r : ℝ) : ℂ) • w) = T w
    rw [map_smul, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hrpos.ne', Complex.ofReal_one,
      one_smul]⟩
  exact Submodule.le_topologicalClosure _ (le_sSup hmem hTw)

omit [CompleteSpace H] in
/-- **Density of the span of the values of the intertwiners.** Every irreducible subspace
unitarily equivalent to `P.space` is the image of an intertwiner from `P.space`, so the isotypic
part of `P.space` lies in the closed span of the values of the intertwiners. -/
theorem isotypicPart_le_closure_span_values :
    isotypicPart ρ hρ P.space ≤ (Submodule.span ℂ
      (values (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ))).topologicalClosure := by
  apply Submodule.topologicalClosure_mono
  apply sSup_le
  rintro Q ⟨hQ, hQW⟩ q hq
  obtain ⟨e, he⟩ := hQW.symm (hQ := P.invariant hρ)
  let T : P.space →L[ℂ] H := Q.subtypeL ∘L e.toContinuousLinearEquiv.toContinuousLinearMap
  have hT : T ∈ intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) := by
    refine ⟨fun _ => Submodule.mem_top, fun g w => ?_⟩
    exact he g w
  refine Submodule.subset_span ⟨T, hT, e.symm ⟨q, hq⟩, ?_⟩
  change ((e (e.symm ⟨q, hq⟩) : Q) : H) = q
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- **The isotypic part is the closed span of the values of the intertwiners** from
`P.space` to `H`. -/
theorem closure_span_values_eq_isotypicPart :
    (Submodule.span ℂ (values (boundedAction ρ hρ) ⊤ P.space
      (P.invariant hρ))).topologicalClosure = isotypicPart ρ hρ P.space := by
  refine le_antisymm ?_ (isotypicPart_le_closure_span_values hρ P)
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
  rw [Submodule.span_le]
  rintro _ ⟨T, hT, w, rfl⟩
  exact intertwiner_apply_mem_isotypicPart hρ P hT w

/-- **An operator in the bicommutant passes through intertwiners**: `X (T w) = T (X_W w)`,
because `T ∘ P_W` commutes with every `ρ g`. -/
theorem bicommutant_apply_intertwiner {X : H →L[ℂ] H} (hX : IsInBicommutant ρ X)
    {T : P.space →L[ℂ] H}
    (hT : T ∈ intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)) (w : P.space) :
    X (T w) = T (summandCompression P.space X w) := by
  let Y : H →L[ℂ] H := T ∘L P.space.orthogonalProjectionOnto
  have hY : ∀ g x, Y (ρ g x) = ρ g (Y x) := by
    intro g x
    have hproj : P.space.orthogonalProjectionOnto (ρ g x) =
        restrictAction (boundedAction ρ hρ) P.space (P.invariant hρ) g
          (P.space.orthogonalProjectionOnto x) := by
      apply Subtype.ext
      rw [restrictAction_apply, boundedAction_apply]
      exact starProjection_map_comm ρ hρ P.irreducible.2.2.1 g x
    change T (P.space.orthogonalProjectionOnto (ρ g x)) =
      ρ g (T (P.space.orthogonalProjectionOnto x))
    rw [hproj, hT.2 g, boundedAction_apply]
  have hc : X (Y w) = Y (X w) := congrArg (fun Z : H →L[ℂ] H => Z (w : H)) (hX Y hY).eq
  simp only [Y, ContinuousLinearMap.comp_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at hc
  rw [hc]
  rfl

variable {θ : G ≃* G} {ω : G →* Circle} {U : H ≃ₗᵢ[ℂ] H}

/-- `X U (T w) = (U ∘ T ∘ A⁻¹) (X_W (A w))`. -/
theorem bicommutant_twist_apply_intertwiner (hU : TwistCovariant ρ θ ω U)
    {X : H →L[ℂ] H} (hX : IsInBicommutant ρ X) {A : P.space ≃ₗᵢ[ℂ] P.space}
    (hA : IsTwistedSelfIntertwiner ρ θ ω P.space A) {T : P.space →L[ℂ] H}
    (hT : T ∈ intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)) (w : P.space) :
    X (U (T w)) = twistComposition U A T
      ((summandCompression P.space X ∘L A.toContinuousLinearEquiv.toContinuousLinearMap) w) := by
  have h1 : U (T w) = twistComposition U A T (A w) := by
    rw [twistComposition_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [h1, bicommutant_apply_intertwiner hρ P hX (twistComposition_mem hρ hU P hA hT)]
  rfl

/-- **Matrix coefficients of `X U` between values of intertwiners**:
`⟪S w', X U T w⟫ = ⟪S w₀, U T A⁻¹ w₀⟫ ⟪w', X_W A w⟫`. -/
theorem inner_intertwiner_bicommutant_twist (hU : TwistCovariant ρ θ ω U)
    {X : H →L[ℂ] H} (hX : IsInBicommutant ρ X) {A : P.space ≃ₗᵢ[ℂ] P.space}
    (hA : IsTwistedSelfIntertwiner ρ θ ω P.space A) {S T : P.space →L[ℂ] H}
    (hS : S ∈ intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ))
    (hT : T ∈ intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)) (w' w : P.space) :
    inner ℂ (S w') (X (U (T w))) =
      inner ℂ (S P.point) (U (T (A.symm P.point))) *
        inner ℂ w' ((summandCompression P.space X ∘L
          A.toContinuousLinearEquiv.toContinuousLinearMap) w) := by
  rw [bicommutant_twist_apply_intertwiner hρ P hU hX hA hT w,
    inner_intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
      (P.minimal hρ) P.point P.norm_point hS (twistComposition_mem hρ hU P hA hT)]
  rfl

/-- An intertwiner from `P.space`, as an operator into the isotypic part. -/
def intertwinerToIsotypic {T : P.space →L[ℂ] H}
    (hT : T ∈ intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)) :
    P.space →L[ℂ] isotypicPart ρ hρ P.space :=
  T.codRestrict _ (intertwiner_apply_mem_isotypicPart hρ P hT)

/-- Evaluation at `c`, `m ↦ T_m c`, from the multiplicity space to the isotypic part. -/
def multiplicityEval (c : P.space) : multiplicity hρ P →L[ℂ] isotypicPart ρ hρ P.space :=
  ((ContinuousLinearMap.apply ℂ H c).comp
    ((intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)).subtypeL.comp
      (lift (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
        (P.minimal hρ) P.point P.norm_point).toContinuousLinearEquiv.toContinuousLinearMap)).codRestrict
    _ fun m => intertwiner_apply_mem_isotypicPart hρ P (lift_mem (boundedAction ρ hρ) ⊤ P.space
      (P.invariant hρ) (boundedAction_inner hρ) (P.minimal hρ) P.point P.norm_point m) c

theorem multiplicityEval_apply (c : P.space) (m : multiplicity hρ P) :
    (multiplicityEval hρ P c m : H) =
      ((lift (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
        (P.minimal hρ) P.point P.norm_point m :
          intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)) : P.space →L[ℂ] H) c :=
  rfl

/-- **The first factor is trace class.** With `S = U ∘ ι_W ∘ A⁻¹`, the operator
`S† (X U)_E ι_W` is `X_W A`, since `⟪S w₀, U A⁻¹ w₀⟫ = 1`. -/
theorem isTraceClass_compression_comp_selfIntertwiner (hU : TwistCovariant ρ θ ω U)
    {X : H →L[ℂ] H} (hX : IsInBicommutant ρ X) {A : P.space ≃ₗᵢ[ℂ] P.space}
    (hA : IsTwistedSelfIntertwiner ρ θ ω P.space A)
    (hC : IsTraceClass (summandCompression (isotypicPart ρ hρ P.space)
      (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap))) :
    IsTraceClass (summandCompression P.space X ∘L
      A.toContinuousLinearEquiv.toContinuousLinearMap) := by
  have hT₁ : P.space.subtypeL ∈ intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) :=
    subtype_mem_intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) le_top
  have hS₁ := twistComposition_mem hρ hU P hA hT₁
  let L₁ := intertwinerToIsotypic hρ P hT₁
  let K₁ := intertwinerToIsotypic hρ P hS₁
  have hcoef : inner ℂ (twistComposition U A P.space.subtypeL P.point)
      (U (P.space.subtypeL (A.symm P.point))) = (1 : ℂ) := by
    rw [twistComposition_apply, inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map,
      Submodule.subtypeL_apply, Submodule.norm_coe, LinearIsometryEquiv.norm_map, P.norm_point]
    simp
  have key : (K₁.adjoint.comp (summandCompression (isotypicPart ρ hρ P.space)
      (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap))).comp L₁ =
      summandCompression P.space X ∘L A.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro w
    apply ext_inner_left ℂ
    intro w'
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, summandCompression, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    change inner ℂ (twistComposition U A P.space.subtypeL w')
      (X (U (P.space.subtypeL w))) = _
    rw [inner_intertwiner_bicommutant_twist hρ P hU hX hA hS₁ hT₁, hcoef, one_mul]
  have htc := (traceClassIdeal.{uH, uH} (isotypicPart ρ hρ P.space) P.space).2.2.2.2 _
    K₁.adjoint L₁ hC
  rwa [key] at htc

/-- **The multiplicity factor is trace class when `X_W A ≠ 0`.** For `a` with `b = X_W A a ≠ 0`,
the operator `V_b† (X U)_E V_a` is `⟪b, b⟫ B_A`, where `V_c m = T_m c`. -/
theorem isTraceClass_twistedMultiplicityOperator (hU : TwistCovariant ρ θ ω U)
    {X : H →L[ℂ] H} (hX : IsInBicommutant ρ X) {A : P.space ≃ₗᵢ[ℂ] P.space}
    (hA : IsTwistedSelfIntertwiner ρ θ ω P.space A)
    (hC : IsTraceClass (summandCompression (isotypicPart ρ hρ P.space)
      (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)))
    (h0 : summandCompression P.space X ∘L A.toContinuousLinearEquiv.toContinuousLinearMap ≠ 0) :
    IsTraceClass (twistedMultiplicityOperator hρ hU P A hA) := by
  obtain ⟨a, ha⟩ : ∃ a, (summandCompression P.space X ∘L
      A.toContinuousLinearEquiv.toContinuousLinearMap) a ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact h0 (ContinuousLinearMap.ext h)
  set b := (summandCompression P.space X ∘L A.toContinuousLinearEquiv.toContinuousLinearMap) a
    with hb
  set c : ℂ := inner ℂ b b with hc
  have hc0 : c ≠ 0 := inner_self_ne_zero.mpr ha
  let Va := multiplicityEval hρ P a
  let Vb := multiplicityEval hρ P b
  have key : (Vb.adjoint.comp (summandCompression (isotypicPart ρ hρ P.space)
      (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap))).comp Va =
      c • twistedMultiplicityOperator hρ hU P A hA := by
    apply ContinuousLinearMap.ext
    intro m
    apply ext_inner_left ℂ
    intro m'
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, summandCompression, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      smul_apply, inner_smul_right]
    change inner ℂ (((lift (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
        (P.minimal hρ) P.point P.norm_point m' :
          intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)) : P.space →L[ℂ] H) b)
      (X (U (((lift (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
        (P.minimal hρ) P.point P.norm_point m :
          intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)) : P.space →L[ℂ] H) a))) =
      c * inner ℂ (m' : H) (twistedMultiplicityOperator hρ hU P A hA m : H)
    rw [inner_intertwiner_bicommutant_twist hρ P hU hX hA
      (lift_mem (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
        (P.minimal hρ) P.point P.norm_point m')
      (lift_mem (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
        (P.minimal hρ) P.point P.norm_point m),
      lift_apply_w₀ (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
        (P.minimal hρ) P.point P.norm_point m', twistedMultiplicityOperator_apply, mul_comm]
  have htc := (traceClassIdeal.{uH, uH} (isotypicPart ρ hρ P.space) (multiplicity hρ P)).2.2.2.2 _
    Vb.adjoint Va hC
  rw [key] at htc
  have h2 := (traceClassIdeal.{uH, uH} (multiplicity hρ P) (multiplicity hρ P)).2.2.1 c⁻¹ _ htc
  rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h2

/-- The vectors `T_{e_k} h_i` of the isotypic part, for Hilbert bases `h` of `P.space` and `e`
of the multiplicity space. -/
def isotypicProdVec {ι κ : Type*} (hb : HilbertBasis ι ℂ P.space)
    (eb : HilbertBasis κ ℂ (multiplicity hρ P)) (p : ι × κ) : isotypicPart ρ hρ P.space :=
  multiplicityEval hρ P (hb p.1) (eb p.2)

theorem orthonormal_isotypicProdVec {ι κ : Type*} (hb : HilbertBasis ι ℂ P.space)
    (eb : HilbertBasis κ ℂ (multiplicity hρ P)) :
    Orthonormal ℂ (isotypicProdVec hρ P hb eb) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i, k⟩ ⟨i', k'⟩
  rw [Submodule.coe_inner]
  change inner ℂ (((lift (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
      (P.minimal hρ) P.point P.norm_point (eb k) :
        intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)) : P.space →L[ℂ] H) (hb i))
    (((lift (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
      (P.minimal hρ) P.point P.norm_point (eb k') :
        intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)) : P.space →L[ℂ] H)
          (hb i')) = _
  rw [inner_intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
      (P.minimal hρ) P.point P.norm_point
      (lift_mem (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
        (P.minimal hρ) P.point P.norm_point (eb k))
      (lift_mem (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
        (P.minimal hρ) P.point P.norm_point (eb k')),
    lift_apply_w₀ (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
      (P.minimal hρ) P.point P.norm_point (eb k),
    lift_apply_w₀ (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
      (P.minimal hρ) P.point P.norm_point (eb k'), ← Submodule.coe_inner,
    orthonormal_iff_ite.mp eb.orthonormal, orthonormal_iff_ite.mp hb.orthonormal]
  by_cases hi : i = i' <;> by_cases hk : k = k' <;> simp [hi, hk]

theorem orthogonal_span_isotypicProdVec {ι κ : Type*} (hb : HilbertBasis ι ℂ P.space)
    (eb : HilbertBasis κ ℂ (multiplicity hρ P)) :
    (Submodule.span ℂ (Set.range (isotypicProdVec hρ P hb eb)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx' : ∀ p, inner ℂ (isotypicProdVec hρ P hb eb p) x = 0 := fun p =>
    (Submodule.mem_orthogonal _ x).mp hx _ (Submodule.subset_span ⟨p, rfl⟩)
  have hv : ∀ T ∈ intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ), ∀ w,
      inner ℂ (x : H) (T w) = 0 := by
    intro T hT w
    refine inner_eq_zero_of_basis (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)
      (boundedAction_inner hρ) (P.minimal hρ) P.point P.norm_point hb eb x (fun i k => ?_) hT w
    have h := hx' (i, k)
    rw [Submodule.coe_inner] at h
    rw [inner_eq_zero_symm]
    exact h
  have hxE := isotypicPart_le_closure_span_values hρ P x.2
  exact Subtype.ext (eq_zero_of_mem_closure_span hxE (by
    rintro _ ⟨T, hT, w, rfl⟩
    exact hv T hT w))

/-- **The trace on the fixed isotypic part factors**:
`tr((X U)_E) = tr(X_W A) · tr(B_A)`, computed in the product basis `T_{e_k} h_i`. -/
theorem operatorTrace_isotypicPart_eq_mul (hU : TwistCovariant ρ θ ω U)
    {X : H →L[ℂ] H} (hX : IsInBicommutant ρ X) {A : P.space ≃ₗᵢ[ℂ] P.space}
    (hA : IsTwistedSelfIntertwiner ρ θ ω P.space A)
    (hC : IsTraceClass (summandCompression (isotypicPart ρ hρ P.space)
      (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap))) :
    operatorTrace (summandCompression (isotypicPart ρ hρ P.space)
        (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)) =
      operatorTrace (summandCompression P.space X ∘L
          A.toContinuousLinearEquiv.toContinuousLinearMap) *
        operatorTrace (twistedMultiplicityOperator hρ hU P A hA) := by
  obtain ⟨sW, hb, -⟩ := exists_hilbertBasis ℂ P.space
  obtain ⟨sM, eb, -⟩ := exists_hilbertBasis ℂ (multiplicity hρ P)
  let B := HilbertBasis.mkOfOrthogonalEqBot (orthonormal_isotypicProdVec hρ P hb eb)
    (orthogonal_span_isotypicProdVec hρ P hb eb)
  have hB : ∀ p, B p = isotypicProdVec hρ P hb eb p := fun p => by
    simp [B, HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hdiag : ∀ p : sW × sM,
      inner ℂ (B p) ((summandCompression (isotypicPart ρ hρ P.space)
        (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)) (B p)) =
        inner ℂ (hb p.1) ((summandCompression P.space X ∘L
          A.toContinuousLinearEquiv.toContinuousLinearMap) (hb p.1)) *
          inner ℂ (eb p.2) (twistedMultiplicityOperator hρ hU P A hA (eb p.2)) := by
    intro p
    rw [hB, summandCompression, inner_compression_apply]
    change inner ℂ (((lift (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)
        (boundedAction_inner hρ) (P.minimal hρ) P.point P.norm_point (eb p.2) :
          intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)) : P.space →L[ℂ] H)
            (hb p.1))
      (X (U (((lift (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)
        (boundedAction_inner hρ) (P.minimal hρ) P.point P.norm_point (eb p.2) :
          intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)) : P.space →L[ℂ] H)
            (hb p.1)))) = _
    rw [inner_intertwiner_bicommutant_twist hρ P hU hX hA
      (lift_mem (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
        (P.minimal hρ) P.point P.norm_point (eb p.2))
      (lift_mem (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
        (P.minimal hρ) P.point P.norm_point (eb p.2)),
      lift_apply_w₀ (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
        (P.minimal hρ) P.point P.norm_point (eb p.2), mul_comm]
    rfl
  obtain ⟨-, htr⟩ := operatorTraceBasis _ _ _ B hC
  rw [htr, traceIn]
  simp_rw [hdiag]
  by_cases h0 : summandCompression P.space X ∘L A.toContinuousLinearEquiv.toContinuousLinearMap = 0
  · rw [h0]
    simp only [zero_apply, inner_zero_right, zero_mul, tsum_zero]
    rw [operatorTrace_zero, zero_mul]
  · have hXA := isTraceClass_compression_comp_selfIntertwiner hρ P hU hX hA hC
    have hBA := isTraceClass_twistedMultiplicityOperator hρ P hU hX hA hC h0
    obtain ⟨hs1, h1⟩ := operatorTraceBasis _ _ _ hb hXA
    obtain ⟨hs2, h2⟩ := operatorTraceBasis _ _ _ eb hBA
    rw [h1, h2, traceIn, traceIn, tsum_mul_tsum_of_summable_norm hs1 hs2]

end FixedIsotypic

/-- **The trace on a fixed isotypic part** (`FixedIsotypicTraceStatement`). -/
theorem fixedIsotypicTrace : FixedIsotypicTraceStatement.{uG, uH} := by
  intro G _ H _ _ _ ρ hρ θ ω U hU X hX P A hA hC
  exact ⟨isTraceClass_compression_comp_selfIntertwiner hρ P hU hX hA hC,
    isTraceClass_twistedMultiplicityOperator hρ P hU hX hA hC,
    operatorTrace_isotypicPart_eq_mul hρ P hU hX hA hC⟩

end Langlands.TraceFormula.TwistedDiscrete
