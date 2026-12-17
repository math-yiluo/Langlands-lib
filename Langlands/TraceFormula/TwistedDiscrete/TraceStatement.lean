import Langlands.TraceFormula.TwistedDiscrete.Basic

/-! # Twisted traces on the discrete part: statements

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
printed pp. 1203–1206. For a norm-preserving representation `ρ` of a group `G` on a complex
Hilbert space `H` and a unitary operator `U` with `ρ(θ g) U = ω(g) U ρ(g)`, these statements
describe the twisted trace of `X U` on the closed discrete part `discretePart ρ`, for an
operator `X` in the bicommutant of `ρ`: the twist permutes the isotypic parts, the
nonfixed ones contribute nothing, and a fixed isotypic part contributes the product of the
trace on one irreducible member, twisted by a self-intertwiner `A`, and the trace of the
induced operator on the multiplicity space.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete

open Langlands.Analysis Langlands.Analysis.OperatorIdeals

universe uG uH uI

/-- **The trace on a fixed isotypic part.** Let `X` lie in the bicommutant of `ρ`, let `P` be
an irreducible subrepresentation with a twisted self-intertwiner `A`, and let `E` be the
isotypic part of `P`. If the compression of `X U` to `E` is trace class, then the twisted
compression `X_P A` of `X` to `P` is trace class, the operator `B_A` on the multiplicity space
is trace class when `X_P A ≠ 0`, and the trace of `X U` on `E` is
`tr(X_P A) · tr(B_A)`. -/
def FixedIsotypicTraceStatement : Prop :=
  ∀ {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (θ : G ≃* G) (ω : G →* Circle) (U : H ≃ₗᵢ[ℂ] H) (hU : TwistCovariant ρ θ ω U)
    (X : H →L[ℂ] H), IsInBicommutant ρ X →
    ∀ (P : PointedIrreducible ρ) (A : P.space ≃ₗᵢ[ℂ] P.space)
      (hA : IsTwistedSelfIntertwiner ρ θ ω P.space A),
      IsTraceClass (summandCompression (isotypicPart ρ hρ P.space)
          (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)) →
        IsTraceClass (summandCompression P.space X ∘L
            A.toContinuousLinearEquiv.toContinuousLinearMap) ∧
        (summandCompression P.space X ∘L A.toContinuousLinearEquiv.toContinuousLinearMap ≠ 0 →
          IsTraceClass (twistedMultiplicityOperator hρ hU P A hA)) ∧
        operatorTrace (summandCompression (isotypicPart ρ hρ P.space)
            (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)) =
          operatorTrace (summandCompression P.space X ∘L
              A.toContinuousLinearEquiv.toContinuousLinearMap) *
            operatorTrace (twistedMultiplicityOperator hρ hU P A hA)

/-- **Vanishing on nonfixed isotypic parts.** If the twist moves the isotypic part `E` of an
irreducible `V`, then `U E` is orthogonal to `E` and the compression of `X U` to `E` is zero
for every `X` in the bicommutant. -/
def NonfixedVanishingStatement : Prop :=
  ∀ {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (θ : G ≃* G) (ω : G →* Circle) (U : H ≃ₗᵢ[ℂ] H), TwistCovariant ρ θ ω U →
    ∀ (X : H →L[ℂ] H), IsInBicommutant ρ X →
    ∀ V, IsIrreducibleSubrepresentation ρ V →
      twistImage U (isotypicPart ρ hρ V) ≠ isotypicPart ρ hρ V →
        (twistImage U (isotypicPart ρ hρ V)).IsOrtho (isotypicPart ρ hρ V) ∧
        summandCompression (isotypicPart ρ hρ V)
          (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap) = 0

/-- **The twisted trace on the discrete part as a sum over fixed classes.** For `X` in the
bicommutant, if the compression of `X U` to the discrete part is trace class, its trace is
the unconditional sum, over the isotypic parts fixed by the twist, of the traces of the
compressions of `X U` to them. The same holds for the closed span of any set `S` of
isotypic parts, summing over the members of `S` fixed by the twist. The trace-class
hypothesis is the condition for interchanging the trace with the sum over classes. -/
def DiscreteTwistedTraceStatement : Prop :=
  ∀ {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (θ : G ≃* G) (ω : G →* Circle) (U : H ≃ₗᵢ[ℂ] H), TwistCovariant ρ θ ω U →
    ∀ (X : H →L[ℂ] H), IsInBicommutant ρ X →
      (IsTraceClass (summandCompression (discretePart ρ)
          (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)) →
        HasSum (fun E : {E : isotypicParts ρ hρ // twistImage U E.1 = E.1} =>
            operatorTrace (summandCompression (E.1 : Submodule ℂ H)
              (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)))
          (operatorTrace (summandCompression (discretePart ρ)
            (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)))) ∧
      ∀ S : Set (isotypicParts ρ hρ),
        IsTraceClass (summandCompression (⨆ E : S, (E.1 : Submodule ℂ H)).topologicalClosure
            (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)) →
          HasSum (fun E : {E : S // twistImage U E.1.1 = E.1.1} =>
              operatorTrace (summandCompression (E.1.1 : Submodule ℂ H)
                (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)))
            (operatorTrace (summandCompression
              (⨆ E : S, (E.1 : Submodule ℂ H)).topologicalClosure
              (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)))

/-- **Finite-rank test images.** If `X` lies in the bicommutant and its restriction to the
discrete part has finite rank, then the compression of `X U` to the discrete part is trace
class, and `X` vanishes on all but finitely many isotypic parts, at most the rank many. -/
def FiniteRankStatement : Prop :=
  ∀ {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (θ : G ≃* G) (ω : G →* Circle) (U : H ≃ₗᵢ[ℂ] H), TwistCovariant ρ θ ω U →
    ∀ (X : H →L[ℂ] H), IsInBicommutant ρ X →
      FiniteDimensional ℂ (LinearMap.range (X ∘L (discretePart ρ).subtypeL).toLinearMap) →
        IsTraceClass (summandCompression (discretePart ρ)
            (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)) ∧
        {E : isotypicParts ρ hρ | ∃ x ∈ (E.1 : Submodule ℂ H), X x ≠ 0}.Finite ∧
        {E : isotypicParts ρ hρ | ∃ x ∈ (E.1 : Submodule ℂ H), X x ≠ 0}.ncard ≤
          Module.finrank ℂ (LinearMap.range (X ∘L (discretePart ρ).subtypeL).toLinearMap)

/-- **The identity twist.** For `θ = id`, `ω = 1` and `U = id`, the identity of an irreducible
`P` is a twisted self-intertwiner, the induced operator on the multiplicity space is the
identity, whose trace is the multiplicity when it is finite, and the trace of `X` on the
isotypic part of `P` is the trace of its compression to `P` times the multiplicity. -/
def IdentityTwistStatement : Prop :=
  ∀ {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖),
    TwistCovariant ρ (MulEquiv.refl G) 1 (LinearIsometryEquiv.refl ℂ H) ∧
    ∀ P : PointedIrreducible ρ,
      IsTwistedSelfIntertwiner ρ (MulEquiv.refl G) 1 P.space
          (LinearIsometryEquiv.refl ℂ P.space) ∧
      (∀ (hU : TwistCovariant ρ (MulEquiv.refl G) 1 (LinearIsometryEquiv.refl ℂ H))
        (hA : IsTwistedSelfIntertwiner ρ (MulEquiv.refl G) 1 P.space
          (LinearIsometryEquiv.refl ℂ P.space)),
        twistedMultiplicityOperator hρ hU P (LinearIsometryEquiv.refl ℂ P.space) hA =
            ContinuousLinearMap.id ℂ (multiplicity hρ P) ∧
          (FiniteDimensional ℂ (multiplicity hρ P) →
            operatorTrace (twistedMultiplicityOperator hρ hU P
              (LinearIsometryEquiv.refl ℂ P.space) hA) = Module.finrank ℂ (multiplicity hρ P))) ∧
      ∀ X : H →L[ℂ] H, IsInBicommutant ρ X →
        IsTraceClass (summandCompression (isotypicPart ρ hρ P.space) X) →
          operatorTrace (summandCompression (isotypicPart ρ hρ P.space) X) =
            operatorTrace (summandCompression P.space X) * Module.finrank ℂ (multiplicity hρ P)

/-- **The interface of a separated discrete term.** Under the separation of a discrete term
`I` along a set `S` of isotypic parts with remainder `R`, for operators `X f` in the
bicommutant, `I f - R f` is the unconditional sum, over the members of `S` fixed by the
twist, of the traces of `X f U` on them. -/
def SeparatedDiscreteTermStatement : Prop :=
  ∀ {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (θ : G ≃* G) (ω : G →* Circle) (U : H ≃ₗᵢ[ℂ] H), TwistCovariant ρ θ ω U →
    ∀ {ι : Type uI} (I R : ι → ℂ) (X : ι → H →L[ℂ] H), (∀ f, IsInBicommutant ρ (X f)) →
    ∀ S : Set (isotypicParts ρ hρ), DiscreteTermSeparation I R X U S →
      ∀ f, HasSum (fun E : {E : S // twistImage U E.1.1 = E.1.1} =>
          operatorTrace (summandCompression (E.1.1 : Submodule ℂ H)
            (X f ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)))
        (I f - R f)

end Langlands.TraceFormula.TwistedDiscrete
