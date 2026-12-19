import Langlands.TraceFormula.TwistedDiscrete.Basic
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Pointwise
import Langlands.TraceFormula.L2Factorization.TraceInduction
import Langlands.Representation.Unitary.IntegratedOperator

/-! # The operator `M_{P|u.P}(0) ∘ γ_ω` on the Hilbert space of a proper Levi term

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
pp. 1204–1205. For a proper Levi subgroup `M`, a parabolic subgroup `P ∈ 𝒫(M)` and a regular
rational twisted normalizer `u`, the operator of the `(M, u)` term is
`M_{P|u.P}(0) ∘ γ_ω`, where `γ_ω` is the pointwise operator `ProperLevi.transfer` from the
discrete automorphic forms on `M(F)U_P(𝔸)\G(𝔸)` to those on `M(F)U_{u.P}(𝔸)\G(𝔸)`, and
`M_{P|u.P}(0)` is the standard intertwining operator at `λ = 0`.

The completed spaces of discrete automorphic forms `H_P`, `H_{u.P}` and the intertwining
operator are data here, with explicit properties:

* `Realization`: the automorphic forms are a dense invariant subspace, evaluated injectively
  and equivariantly as left `Γ`-invariant functions;
* `RealizesTransfer`: a unitary `T : H_P ≃ H_{u.P}` agrees on forms with the pointwise
  operator `γ_ω`;
* `IsIntertwiner`: `M_{P|u.P}(0)` is a unitary intertwiner `H_{u.P} ≃ H_P`.

From these the module derives the twisted covariance of `γ_ω` and of
`M_{P|u.P}(0) ∘ γ_ω`, the independence of the representative of `u` modulo `M(F)`, and
the independence of the weighted trace of its compression under unitary intertwiners, which
gives the independence of the parabolic subgroup `P ∈ 𝒫(M)` and of the representative `M` of
its class.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.Endoscopy.RationalPullback Langlands.Analysis Langlands.Analysis.OperatorIdeals
  Langlands.TraceFormula.L2Factorization MeasureTheory

universe uG uH

section Covariance

variable {G : Type uG} [Group G]
  {HP : Type uH} [NormedAddCommGroup HP] [InnerProductSpace ℂ HP]
  {HQ : Type uH} [NormedAddCommGroup HQ] [InnerProductSpace ℂ HQ]

/-- `T` transfers `ρP` to `ρQ` twisted by `τ` and `ω`: `ρQ(τ g) T = ω(g) T ρP(g)`. -/
def IsTwistedTransfer (ρP : Representation ℂ G HP) (ρQ : Representation ℂ G HQ) (τ : G ≃* G)
    (ω : G →* Circle) (T : HP ≃ₗᵢ[ℂ] HQ) : Prop :=
  ∀ g x, ρQ (τ g) (T x) = (ω g : ℂ) • T (ρP g x)

/-- `A` intertwines `ρQ` with `ρP`. -/
def IsIntertwiner (ρQ : Representation ℂ G HQ) (ρP : Representation ℂ G HP)
    (A : HQ ≃ₗᵢ[ℂ] HP) : Prop :=
  ∀ g y, A (ρQ g y) = ρP g (A y)

/-- **Twisted covariance of `M_{P|u.P}(0) ∘ γ_ω`**: a twisted transfer followed by an
intertwiner back is twisted covariant in the sense of `TwistCovariant`. -/
theorem twistCovariant_trans {ρP : Representation ℂ G HP} {ρQ : Representation ℂ G HQ}
    {τ : G ≃* G} {ω : G →* Circle} {T : HP ≃ₗᵢ[ℂ] HQ} {A : HQ ≃ₗᵢ[ℂ] HP}
    (hT : IsTwistedTransfer ρP ρQ τ ω T) (hA : IsIntertwiner ρQ ρP A) :
    TwistCovariant ρP τ ω (T.trans A) := by
  intro g x
  change ρP (τ g) (A (T x)) = (ω g : ℂ) • A (T (ρP g x))
  rw [← hA, hT, map_smul]

end Covariance

section Realization

variable {G : Type uG} [Group G]
  {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **A realization on automorphic forms**: a dense `ρ`-invariant subspace `forms` and an
injective linear evaluation of its elements as left `Γ`-invariant functions on `G`, carrying
`ρ` to right translation. -/
structure Realization (ρ : Representation ℂ G H) (Γ : Subgroup G) where
  /-- The automorphic forms. -/
  forms : Submodule ℂ H
  dense : Dense (forms : Set H)
  invariant : ∀ g x, x ∈ forms → ρ g x ∈ forms
  /-- The function on `Γ\G` of a form. -/
  eval : forms →ₗ[ℂ] Functions Γ
  injective : Function.Injective eval
  equivariant : ∀ g (x : forms), eval ⟨ρ g x, invariant g x x.2⟩ = rightAction Γ g (eval x)

end Realization

section Transfer

variable {G : Type uG} [Group G]
  {HP : Type uH} [NormedAddCommGroup HP] [InnerProductSpace ℂ HP]
  {HQ : Type uH} [NormedAddCommGroup HQ] [InnerProductSpace ℂ HQ]
  {ρP : Representation ℂ G HP} {ρQ : Representation ℂ G HQ}
  (θ : G ≃* G) (ω : G →* Circle) (Γ : Subgroup G) (hω : ∀ x ∈ Γ, ω x = 1) (d a : G)

/-- **`T` realizes `γ_ω`**: `T` maps forms to forms, and on forms it is the pointwise operator
`(γ_ω φ)(g) = ω(u⁻¹gγ) φ(u⁻¹gγ)` with `u = dθ`, `γ = aθ`. -/
def RealizesTransfer (RP : Realization ρP Γ) (RQ : Realization ρQ (Γ.map (adjoint θ d).toMonoidHom))
    (T : HP ≃ₗᵢ[ℂ] HQ) : Prop :=
  ∃ hT : ∀ x ∈ RP.forms, T x ∈ RQ.forms,
    ∀ x : RP.forms, RQ.eval ⟨T x, hT x x.2⟩ = transfer θ ω Γ hω d a (RP.eval x)

theorem continuous_of_norm_eq {E : Type uH} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : Representation ℂ G E) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (g : G) : Continuous (ρ g) :=
  have h : ⇑(ρ g) = ⇑(boundedAction ρ hρ g) := funext fun x => (boundedAction_apply ρ hρ g x).symm
  h ▸ (boundedAction ρ hρ g).continuous

/-- **The realized transfer is a twisted transfer** for `Ad(γ) : y ↦ a θ(y) a⁻¹`: the
covariance `ρQ(Ad(γ) y) T = ω(y) T ρP(y)` holds on forms by the pointwise covariance, and
extends by density and continuity. -/
theorem isTwistedTransfer_of_realizes (hρP : ∀ g x, ‖ρP g x‖ = ‖x‖)
    (hρQ : ∀ g x, ‖ρQ g x‖ = ‖x‖) (RP : Realization ρP Γ)
    (RQ : Realization ρQ (Γ.map (adjoint θ d).toMonoidHom)) (T : HP ≃ₗᵢ[ℂ] HQ)
    (h : RealizesTransfer θ ω Γ hω d a RP RQ T) :
    IsTwistedTransfer ρP ρQ (adjoint θ a) ω T := by
  obtain ⟨hT, hev⟩ := h
  intro g
  have hc1 : Continuous fun x => ρQ (adjoint θ a g) (T x) :=
    (continuous_of_norm_eq ρQ hρQ _).comp T.continuous
  have hc2 : Continuous fun x => (ω g : ℂ) • T (ρP g x) :=
    (T.continuous.comp (continuous_of_norm_eq ρP hρP g)).const_smul _
  have heq : Set.EqOn (fun x => ρQ (adjoint θ a g) (T x)) (fun x => (ω g : ℂ) • T (ρP g x))
      RP.forms := by
    intro x hx
    have hgx : ρP g x ∈ RP.forms := RP.invariant g x hx
    have h1 : ρQ (adjoint θ a g) (T x) ∈ RQ.forms := RQ.invariant _ _ (hT x hx)
    have h2 : (ω g : ℂ) • T (ρP g x) ∈ RQ.forms := RQ.forms.smul_mem _ (hT _ hgx)
    have key : RQ.eval ⟨_, h1⟩ = RQ.eval ⟨_, h2⟩ := by
      calc RQ.eval ⟨_, h1⟩
          = rightAction _ (adjoint θ a g) (RQ.eval ⟨T x, hT x hx⟩) :=
            RQ.equivariant _ ⟨T x, hT x hx⟩
        _ = rightAction _ (adjoint θ a g) (transfer θ ω Γ hω d a (RP.eval ⟨x, hx⟩)) := by
            rw [hev ⟨x, hx⟩]
        _ = (ω g : ℂ) • transfer θ ω Γ hω d a (rightAction Γ g (RP.eval ⟨x, hx⟩)) :=
            rightAction_adjoint_transfer θ ω Γ hω d a g _
        _ = (ω g : ℂ) • transfer θ ω Γ hω d a (RP.eval ⟨ρP g x, hgx⟩) := by
            rw [RP.equivariant g ⟨x, hx⟩]
        _ = (ω g : ℂ) • RQ.eval ⟨T (ρP g x), hT _ hgx⟩ := by
            rw [hev ⟨ρP g x, hgx⟩]
        _ = RQ.eval ⟨_, h2⟩ := by
            rw [← map_smul]
            rfl
    exact congrArg Subtype.val (RQ.injective key)
  intro x
  exact congrFun (Continuous.ext_on RP.dense hc1 hc2 heq) x

/-- **Uniqueness**: a continuous operator out of `H_P` is determined by the values on forms
of the evaluation of its images. -/
theorem eq_of_eval_eq (RP : Realization ρP Γ) {Γ' : Subgroup G} (RQ : Realization ρQ Γ')
    (T₁ T₂ : HP ≃ₗᵢ[ℂ] HQ) (h₁ : ∀ x ∈ RP.forms, T₁ x ∈ RQ.forms)
    (h₂ : ∀ x ∈ RP.forms, T₂ x ∈ RQ.forms)
    (h : ∀ x : RP.forms, ∀ g, (RQ.eval ⟨T₁ x, h₁ x x.2⟩).val g =
      (RQ.eval ⟨T₂ x, h₂ x x.2⟩).val g) :
    T₁ = T₂ := by
  have heq : Set.EqOn (fun x => T₁ x) (fun x => T₂ x) RP.forms := by
    intro x hx
    have := RQ.injective (Subtype.ext (funext (h ⟨x, hx⟩)))
    exact congrArg Subtype.val this
  exact LinearIsometryEquiv.ext
    (congrFun (Continuous.ext_on RP.dense T₁.continuous T₂.continuous heq))

/-- **Independence of `u` modulo `M(F)` on the left**: if `T₁` realizes `γ_ω` for `u = dθ` and
`T₂` has on forms the values of `γ_ω` for `mu`, with `m` in `Ad(u)(Γ)`, then `T₁ = T₂`. -/
theorem realizes_eq_of_mul_left (m : G) (hm : m ∈ Γ.map (adjoint θ d).toMonoidHom)
    (RP : Realization ρP Γ) (RQ : Realization ρQ (Γ.map (adjoint θ d).toMonoidHom))
    (T₁ T₂ : HP ≃ₗᵢ[ℂ] HQ) (h₁ : RealizesTransfer θ ω Γ hω d a RP RQ T₁)
    (h₂ : ∃ hT : ∀ x ∈ RP.forms, T₂ x ∈ RQ.forms, ∀ (x : RP.forms) (g : G),
      (RQ.eval ⟨T₂ x, hT x x.2⟩).val g = (transfer θ ω Γ hω (m * d) a (RP.eval x)).val g) :
    T₁ = T₂ := by
  obtain ⟨hT₁, hev₁⟩ := h₁
  obtain ⟨hT₂, hev₂⟩ := h₂
  refine eq_of_eval_eq Γ RP RQ T₁ T₂ hT₁ hT₂ fun x g => ?_
  rw [hev₁ x, hev₂ x g, transfer_mul_left θ ω Γ hω d a m hm]

/-- **Independence of `u` modulo `M(F)` on the right**: the same for `um = (d θ(m))θ` with
`m ∈ Γ`. -/
theorem realizes_eq_of_mul_right (m : G) (hm : m ∈ Γ)
    (RP : Realization ρP Γ) (RQ : Realization ρQ (Γ.map (adjoint θ d).toMonoidHom))
    (T₁ T₂ : HP ≃ₗᵢ[ℂ] HQ) (h₁ : RealizesTransfer θ ω Γ hω d a RP RQ T₁)
    (h₂ : ∃ hT : ∀ x ∈ RP.forms, T₂ x ∈ RQ.forms, ∀ (x : RP.forms) (g : G),
      (RQ.eval ⟨T₂ x, hT x x.2⟩).val g = (transfer θ ω Γ hω (d * θ m) a (RP.eval x)).val g) :
    T₁ = T₂ := by
  obtain ⟨hT₁, hev₁⟩ := h₁
  obtain ⟨hT₂, hev₂⟩ := h₂
  refine eq_of_eval_eq Γ RP RQ T₁ T₂ hT₁ hT₂ fun x g => ?_
  rw [hev₁ x, hev₂ x g, transfer_mul_right θ ω Γ hω d a m hm]

end Transfer

section Compression

variable {H H' : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- The restriction of a linear isometric equivalence to a subspace and its image. -/
def restrictIsometry (A : H ≃ₗᵢ[ℂ] H') (S : Submodule ℂ H) :
    S ≃ₗᵢ[ℂ] S.map (A.toLinearEquiv : H →ₗ[ℂ] H') :=
  { A.toLinearEquiv.submoduleMap S with norm_map' := fun x => A.norm_map x }

omit [CompleteSpace H] [CompleteSpace H'] in
theorem restrictIsometry_apply (A : H ≃ₗᵢ[ℂ] H') (S : Submodule ℂ H) (x : S) :
    (restrictIsometry A S x : H') = A x :=
  rfl

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The compression of `A T A⁻¹` to `A(S)` is the conjugate of the compression of `T` to `S`. -/
theorem summandCompression_conj (A : H ≃ₗᵢ[ℂ] H') (S : Submodule ℂ H) [CompleteSpace S]
    [CompleteSpace (S.map (A.toLinearEquiv : H →ₗ[ℂ] H'))] (T : H →L[ℂ] H) (T' : H' →L[ℂ] H')
    (hT : ∀ x, T' (A x) = A (T x)) :
    summandCompression (S.map (A.toLinearEquiv : H →ₗ[ℂ] H')) T' =
      ((restrictIsometry A S).symm.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        summandCompression S T) ∘L
        (restrictIsometry A S).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro y
  apply Subtype.ext
  set x := (restrictIsometry A S).symm y with hx
  have hy : (y : H') = A x := by
    rw [← restrictIsometry_apply, hx, LinearIsometryEquiv.apply_symm_apply]
  change ((S.map (A.toLinearEquiv : H →ₗ[ℂ] H')).orthogonalProjectionOnto (T' y) : H') =
    A ((S.orthogonalProjectionOnto (T x) : S) : H)
  rw [← Submodule.starProjection_apply, ← Submodule.starProjection_apply, hy, hT,
    Submodule.starProjection_map_apply, LinearIsometryEquiv.symm_apply_apply]

omit [CompleteSpace H] [CompleteSpace H'] in
/-- **Invariance of the weighted trace under a unitary intertwiner**: if `T' A = A T`, the
compression of `T'` to `A(S)` is trace class exactly when the compression of `T` to `S` is,
with the same trace. -/
theorem trace_summandCompression_conj (A : H ≃ₗᵢ[ℂ] H') (S : Submodule ℂ H) [CompleteSpace S]
    [CompleteSpace (S.map (A.toLinearEquiv : H →ₗ[ℂ] H'))] (T : H →L[ℂ] H) (T' : H' →L[ℂ] H')
    (hT : ∀ x, T' (A x) = A (T x)) (htr : IsTraceClass (summandCompression S T)) :
    IsTraceClass (summandCompression (S.map (A.toLinearEquiv : H →ₗ[ℂ] H')) T') ∧
      operatorTrace (summandCompression (S.map (A.toLinearEquiv : H →ₗ[ℂ] H')) T') =
        operatorTrace (summandCompression S T) := by
  rw [summandCompression_conj A S T T' hT]
  exact operatorTrace_conj (restrictIsometry A S).symm (summandCompression S T) htr

omit [CompleteSpace H] [CompleteSpace H'] in
/-- **Transport and cocycle give conjugate operators**: for `U = M ∘ T` and `U' = M' ∘ T'`, the
transport `T' A = B T` of `γ_ω` along the intertwiners `A = M_{P'|P}(0)`, `B = M_{u.P'|u.P}(0)`
and the cocycle relation `M' B = A M` give `U' A = A U`. -/
theorem trans_conj {HQ HQ' : Type uH} [NormedAddCommGroup HQ] [InnerProductSpace ℂ HQ]
    [NormedAddCommGroup HQ'] [InnerProductSpace ℂ HQ']
    (T : H ≃ₗᵢ[ℂ] HQ) (M : HQ ≃ₗᵢ[ℂ] H) (T' : H' ≃ₗᵢ[ℂ] HQ') (M' : HQ' ≃ₗᵢ[ℂ] H')
    (A : H ≃ₗᵢ[ℂ] H') (B : HQ ≃ₗᵢ[ℂ] HQ') (htransport : ∀ x, T' (A x) = B (T x))
    (hcocycle : ∀ y, M' (B y) = A (M y)) (x : H) :
    (T'.trans M') (A x) = A ((T.trans M) x) := by
  change M' (T' (A x)) = A (M (T x))
  rw [htransport, hcocycle]

end Compression

section TestOperator

variable {G : Type uG} [Group G] [MeasurableSpace G]
  {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {H' : Type uH} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- **The test operator** `ρ(f) = ∫ f(g) ρ(g) dg` of an integrable test `f`. -/
def testOperator (μ : Measure G) (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hmeas : ∀ x : H, AEStronglyMeasurable (fun g => boundedAction ρ hρ g x) μ) (f : G → ℂ)
    (hf : Integrable f μ) : H →L[ℂ] H :=
  integratedIsometricAction μ (boundedAction ρ hρ)
    (fun g x => by rw [boundedAction_apply, hρ]) hmeas f hf

/-- An intertwiner of the representations intertwines their test operators. -/
theorem testOperator_intertwine (μ : Measure G) (ρ : Representation ℂ G H)
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hmeas : ∀ x : H, AEStronglyMeasurable (fun g => boundedAction ρ hρ g x) μ)
    (ρ' : Representation ℂ G H') (hρ' : ∀ g x, ‖ρ' g x‖ = ‖x‖)
    (hmeas' : ∀ x : H', AEStronglyMeasurable (fun g => boundedAction ρ' hρ' g x) μ)
    (A : H ≃ₗᵢ[ℂ] H') (hA : ∀ g x, A (ρ g x) = ρ' g (A x)) (f : G → ℂ) (hf : Integrable f μ)
    (x : H) :
    testOperator μ ρ' hρ' hmeas' f hf (A x) = A (testOperator μ ρ hρ hmeas f hf x) := by
  have h := A.toLinearIsometry.integral_comp_comm (μ := μ) (fun g => f g • ρ g x)
  simp only [testOperator, integratedIsometricAction_apply, boundedAction_apply]
  rw [show A (∫ g, f g • ρ g x ∂μ) = A.toLinearIsometry (∫ g, f g • ρ g x ∂μ) from rfl, ← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, map_smul, hA]

end TestOperator

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
