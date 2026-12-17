import Langlands.Representation.Unitary.DiscretePartHilbertSum
import Langlands.Representation.Unitary.DiscretePartCriteria
import Langlands.TraceFormula.IsotypicTwistPermutation
import Langlands.TraceFormula.L2Factorization.MultiplicitySpace

/-! # Twisted unitary operators on the discrete part of a unitary representation

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
printed p. 1204: the operator `ρ_disc(γ, ω)` on the square-integrable automorphic forms
satisfies `ρ_disc(xγy, ω) = ω(y) ρ(x) ρ_disc(γ, ω) ρ(y)`. For a fixed `γ` with `θ = Ad γ`,
the operator `U = ρ_disc(γ, ω)` therefore satisfies `ρ(θ y) U = ω(y) U ρ(y)`. This module
defines this covariance for a unitary operator on a Hilbert space carrying a norm-preserving
representation, the isotypic parts of the discrete part, the twisted self-intertwiners of an
irreducible subrepresentation and the operator they induce on its multiplicity space.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.L2Factorization
  Langlands.TraceFormula.IsotypicTrace

universe uG uH uI

section Definitions

variable {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Twisted covariance** (Mœglin–Waldspurger X.5.1, p. 1204): `ρ(θ g) U = ω(g) U ρ(g)`. -/
def TwistCovariant (ρ : Representation ℂ G H) (θ : G ≃* G) (ω : G →* Circle)
    (U : H ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ g x, ρ (θ g) (U x) = (ω g : ℂ) • U (ρ g x)

/-- A linear isometric equivalence `A` of a subspace `W` with the same covariance as the twist:
`ρ(θ g) A = ω(g) A ρ(g)` on `W`, written without an invariance proof: whenever `y = ρ(g) x`
with `x, y ∈ W`, `ρ(θ g)(A x) = ω(g) A y`. -/
def IsTwistedSelfIntertwiner (ρ : Representation ℂ G H) (θ : G ≃* G) (ω : G →* Circle)
    (W : Submodule ℂ H) (A : W ≃ₗᵢ[ℂ] W) : Prop :=
  ∀ g (x y : W), (y : H) = ρ g x → ρ (θ g) (A x : H) = (ω g : ℂ) • (A y : H)

/-- `X` lies in the bicommutant of `ρ`: it commutes with every bounded operator commuting with
all `ρ g`. The integrated operators `∫ f(g) ρ(g) dg` have this property. -/
def IsInBicommutant (ρ : Representation ℂ G H) (X : H →L[ℂ] H) : Prop :=
  ∀ Y : H →L[ℂ] H, (∀ g x, Y (ρ g x) = ρ g (Y x)) → Commute X Y

/-- The isotypic part of `V`: the closure of the sum of all irreducible subrepresentations
unitarily equivalent to `V` (for the bounded action `boundedAction ρ hρ`). -/
def isotypicPart (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (V : Submodule ℂ H) : Submodule ℂ H :=
  (sSup (equivalentIrreducibles (boundedAction ρ hρ) V)).topologicalClosure

/-- The set of isotypic parts of irreducible subrepresentations. -/
def isotypicParts (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) :
    Set (Submodule ℂ H) :=
  {E | ∃ V, IsIrreducibleSubrepresentation ρ V ∧ isotypicPart ρ hρ V = E}

/-- An irreducible subrepresentation with a chosen unit vector. -/
structure PointedIrreducible (ρ : Representation ℂ G H) where
  /-- The irreducible subrepresentation. -/
  space : Submodule ℂ H
  irreducible : IsIrreducibleSubrepresentation ρ space
  /-- A unit vector of `space`. -/
  point : space
  norm_point : ‖point‖ = 1

variable [CompleteSpace H]

instance completeSpace_isotypicPart (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (V : Submodule ℂ H) : CompleteSpace (isotypicPart ρ hρ V) :=
  Submodule.topologicalClosure.completeSpace _

instance completeSpace_isotypicParts (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (E : isotypicParts ρ hρ) : CompleteSpace (E : Submodule ℂ H) := by
  obtain ⟨V, -, hE⟩ := E.2
  rw [← hE]
  infer_instance

instance completeSpace_discretePart (ρ : Representation ℂ G H) :
    CompleteSpace (discretePart ρ) :=
  Submodule.topologicalClosure.completeSpace _

instance completeSpace_pointedIrreducible {ρ : Representation ℂ G H}
    (P : PointedIrreducible ρ) : CompleteSpace P.space :=
  P.irreducible.1.completeSpace_coe

/-- The whole space as a complete submodule (used as the target of intertwiners). -/
instance completeSpace_top : CompleteSpace (⊤ : Submodule ℂ H) := by
  have h : IsClosed ((⊤ : Submodule ℂ H) : Set H) := by
    rw [Submodule.top_coe]
    exact isClosed_univ
  exact h.completeSpace_coe

variable {ρ : Representation ℂ G H} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)

omit [CompleteSpace H] in
theorem boundedAction_inner (g : G) (x y : H) :
    inner ℂ (boundedAction ρ hρ g x) (boundedAction ρ hρ g y) = inner ℂ x y := by
  rw [boundedAction_apply, boundedAction_apply]
  exact inner_map_map_of_norm hρ g x y

omit [CompleteSpace H] in
theorem PointedIrreducible.invariant (P : PointedIrreducible ρ) :
    ∀ g, ∀ x ∈ P.space, boundedAction ρ hρ g x ∈ P.space := by
  intro g x hx
  rw [boundedAction_apply]
  exact P.irreducible.2.2.1 g x hx

omit [CompleteSpace H] in
theorem PointedIrreducible.minimal (P : PointedIrreducible ρ) :
    ∀ Q : Submodule ℂ H, Q ≤ P.space → IsClosed (Q : Set H) →
      (∀ g, ∀ x ∈ Q, boundedAction ρ hρ g x ∈ Q) → Q = ⊥ ∨ Q = P.space := by
  intro Q hQ hc hi
  exact P.irreducible.2.2.2 Q hQ hc fun g x hx => by
    simpa only [boundedAction_apply] using hi g x hx

/-- The multiplicity space of `P.space` in `H`: the values at the chosen unit vector of the
bounded intertwiners from `P.space` to `H` (`L2Factorization.multiplicitySpace` with target
the whole space). -/
def multiplicity (P : PointedIrreducible ρ) : Submodule ℂ H :=
  multiplicitySpace (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
    (P.minimal hρ) P.point P.norm_point

instance completeSpace_multiplicity (P : PointedIrreducible ρ) :
    CompleteSpace (multiplicity hρ P) :=
  completeSpace_multiplicitySpace (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)
    (boundedAction_inner hρ) (P.minimal hρ) P.point P.norm_point

variable {θ : G ≃* G} {ω : G →* Circle} {U : H ≃ₗᵢ[ℂ] H}

/-- Composition `T ↦ U ∘ T ∘ A⁻¹` on operators out of a subspace. -/
def twistComposition (U : H ≃ₗᵢ[ℂ] H) {W : Submodule ℂ H} (A : W ≃ₗᵢ[ℂ] W) :
    (W →L[ℂ] H) →L[ℂ] (W →L[ℂ] H) :=
  (ContinuousLinearMap.compL ℂ W H H U.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℂ W W H).flip A.symm.toContinuousLinearEquiv.toContinuousLinearMap)

omit [CompleteSpace H] in
@[simp]
theorem twistComposition_apply {W : Submodule ℂ H} (A : W ≃ₗᵢ[ℂ] W) (T : W →L[ℂ] H) (w : W) :
    twistComposition U A T w = U (T (A.symm w)) :=
  rfl

omit [CompleteSpace H] in
/-- `T ↦ U ∘ T ∘ A⁻¹` preserves the bounded intertwiners out of `P.space`. -/
theorem twistComposition_mem (hU : TwistCovariant ρ θ ω U) (P : PointedIrreducible ρ)
    {A : P.space ≃ₗᵢ[ℂ] P.space} (hA : IsTwistedSelfIntertwiner ρ θ ω P.space A)
    {T : P.space →L[ℂ] H} (hT : T ∈ intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)) :
    twistComposition U A T ∈ intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) := by
  refine ⟨fun _ => Submodule.mem_top, fun g w => ?_⟩
  set h := θ.symm g with hh
  set v := A.symm w with hv
  let y : P.space := restrictAction (boundedAction ρ hρ) P.space (P.invariant hρ) h v
  have hy : (y : H) = ρ h v := by
    simp only [y, restrictAction_apply, boundedAction_apply]
  have hAv : ρ (θ h) (A v : H) = (ω h : ℂ) • (A y : H) := hA h v y hy
  have hθh : θ h = g := by rw [hh, MulEquiv.apply_symm_apply]
  have hAvw : A v = w := by rw [hv, LinearIsometryEquiv.apply_symm_apply]
  rw [hθh, hAvw] at hAv
  have hrw : restrictAction (boundedAction ρ hρ) P.space (P.invariant hρ) g w =
      (ω h : ℂ) • A y := by
    apply Subtype.ext
    rw [restrictAction_apply, boundedAction_apply, hAv]
    rfl
  rw [twistComposition_apply, twistComposition_apply, hrw, map_smul,
    LinearIsometryEquiv.symm_apply_apply, map_smul, map_smul]
  have hTy : T y = ρ h (T v) := by
    have := hT.2 h v
    rw [boundedAction_apply] at this
    exact this
  rw [hTy, boundedAction_apply, ← hθh, hU h (T v)]

/-- **The twisted operator on the multiplicity space**: `m ↦ U (T_m (A⁻¹ w₀))`, where `T_m`
is the intertwiner with value `m` at the chosen unit vector `w₀`. Under the identification of
the multiplicity space with the intertwiners, it is `T ↦ U ∘ T ∘ A⁻¹`. -/
def twistedMultiplicityOperator (hU : TwistCovariant ρ θ ω U) (P : PointedIrreducible ρ)
    (A : P.space ≃ₗᵢ[ℂ] P.space) (hA : IsTwistedSelfIntertwiner ρ θ ω P.space A) :
    multiplicity hρ P →L[ℂ] multiplicity hρ P :=
  ((ContinuousLinearMap.apply ℂ H P.point).comp ((twistComposition U A).comp
    ((intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)).subtypeL.comp
      (lift (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
        (P.minimal hρ) P.point P.norm_point).toContinuousLinearEquiv.toContinuousLinearMap))).codRestrict
    (multiplicity hρ P) fun m =>
      (mem_multiplicitySpace (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)
        (boundedAction_inner hρ) (P.minimal hρ) P.point P.norm_point).mpr
        ⟨_, twistComposition_mem hρ hU P hA (lift_mem (boundedAction ρ hρ) ⊤ P.space
          (P.invariant hρ) (boundedAction_inner hρ) (P.minimal hρ) P.point P.norm_point m), rfl⟩

theorem twistedMultiplicityOperator_apply (hU : TwistCovariant ρ θ ω U)
    (P : PointedIrreducible ρ) (A : P.space ≃ₗᵢ[ℂ] P.space)
    (hA : IsTwistedSelfIntertwiner ρ θ ω P.space A) (m : multiplicity hρ P) :
    (twistedMultiplicityOperator hρ hU P A hA m : H) =
      U (((lift (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
        (P.minimal hρ) P.point P.norm_point m : intertwiners (boundedAction ρ hρ) ⊤ P.space
          (P.invariant hρ)) : P.space →L[ℂ] H) (A.symm P.point)) :=
  rfl

end Definitions

section UnitaryFamily

variable {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The representation defined by a family of unitary operators `R x` satisfying the action
laws `R 1 = 1` and `R (x y) = R x R y`. -/
def representationOfUnitaryFamily (R : G → H ≃ₗᵢ[ℂ] H) (h1 : ∀ v, R 1 v = v)
    (hmul : ∀ x y v, R (x * y) v = R x (R y v)) : Representation ℂ G H where
  toFun x := (R x).toLinearEquiv.toLinearMap
  map_one' := LinearMap.ext h1
  map_mul' x y := LinearMap.ext (hmul x y)

@[simp]
theorem representationOfUnitaryFamily_apply (R : G → H ≃ₗᵢ[ℂ] H) (h1 : ∀ v, R 1 v = v)
    (hmul : ∀ x y v, R (x * y) v = R x (R y v)) (x : G) (v : H) :
    representationOfUnitaryFamily R h1 hmul x v = R x v :=
  rfl

theorem norm_representationOfUnitaryFamily (R : G → H ≃ₗᵢ[ℂ] H) (h1 : ∀ v, R 1 v = v)
    (hmul : ∀ x y v, R (x * y) v = R x (R y v)) (x : G) (v : H) :
    ‖representationOfUnitaryFamily R h1 hmul x v‖ = ‖v‖ :=
  (R x).norm_map v

end UnitaryFamily

section Separation

/-- **The separation still required of a discrete term.** A family `I` of values of a
discrete term of a twisted trace formula (for instance the `t`-discrete term of
Mœglin–Waldspurger X.5.1, indexed by test functions) is separated along the closed span of a
set `S` of isotypic parts, with remainder `R`, when for every index the compression of the
twisted operator `X f U` to that span is trace class and `I f` is its trace plus `R f`.
The remainder collects the contributions that are not traces on the span of `S`: the terms of
proper Levi subgroups (Mœglin–Waldspurger X.5.1, p. 1205) and the classes of the discrete
part outside `S`. This is a hypothesis to be established for a given discrete term; it does
not follow from an identity of stabilized distributions. -/
def DiscreteTermSeparation {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : Representation ℂ G H}
    {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖} {ι : Type uI} (I R : ι → ℂ) (X : ι → H →L[ℂ] H)
    (U : H ≃ₗᵢ[ℂ] H) (S : Set (isotypicParts ρ hρ)) : Prop :=
  ∀ f, IsTraceClass (summandCompression (⨆ E : S, (E.1 : Submodule ℂ H)).topologicalClosure
      (X f ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)) ∧
    I f = operatorTrace (summandCompression (⨆ E : S, (E.1 : Submodule ℂ H)).topologicalClosure
      (X f ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)) + R f

end Separation

end Langlands.TraceFormula.TwistedDiscrete
