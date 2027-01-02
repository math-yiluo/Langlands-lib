import Langlands.Stabilization.StandardModel.WhittakerEisenstein
import Langlands.Stabilization.StandardModel.WhittakerResidue
import Langlands.Representation.RestrictedTensor.Exactness

/-! # The automorphic twist on the quotient of an induced tensor product -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open NumberField Filter Langlands.Global Langlands.Global.RankinSelbergGlobal
  Langlands.Global.RankinSelbergGlobal.Unfolding

namespace Langlands.Stabilization.StandardModel
universe u t v w h
open WhittakerTwist WhittakerEisenstein WhittakerResidue
namespace WhittakerExtension

variable {J : Type t} {V : J → Type v} {W : J → Type w}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]

/-- The local standard modules and their Langlands quotients, with the local
normalized operators and their quotient descent. -/
structure Factors (V : J → Type v) (W : J → Type w)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] where
  S : Finset J
  e : ∀ i, V i
  q : ∀ i, V i →ₗ[ℂ] W i
  onto : ∀ i, Function.Surjective (q i)
  standard : ∀ i, V i ≃ₗ[ℂ] V i
  fixes : ∀ᶠ i in cofinite, standard i (e i) = e i
  extension : ∀ i, W i ≃ₗ[ℂ] W i
  descends : ∀ i x, extension i (q i x) = q i (standard i x)

namespace Factors
variable (D : Factors V W)

abbrev Sections := RestrictedTensor.Space ℂ V D.S D.e
abbrev Discrete := RestrictedTensor.Space ℂ W D.S (fun i => D.q i (D.e i))

def projection : D.Sections →ₗ[ℂ] D.Discrete :=
  RestrictedTensor.map D.S D.S D.e _ D.q (Eventually.of_forall fun _ => rfl)

def induced : D.Sections ≃ₗ[ℂ] D.Sections :=
  RestrictedTensor.congr D.S D.S D.e D.e D.standard D.fixes

def product : D.Discrete ≃ₗ[ℂ] D.Discrete :=
  RestrictedTensor.congr D.S D.S _ _ D.extension
    (D.fixes.mono fun i hi => (D.descends i (D.e i)).trans (congrArg (D.q i) hi))

end Factors

/-- The identity in the split case, or a field action preserving rational
invariance and the coefficient at the identity. -/
def Compatible {F : Type u} [Field F] [NumberField F] {r : ℕ}
    (ψ : AddChar (Adeles F) ℂ) (σ : Points F (r + 1) ≃* Points F (r + 1)) : Prop :=
  (∀ f, Rational F r f → Rational F r (f ∘ σ)) ∧ Preserves ψ σ

end WhittakerExtension
open WhittakerExtension

def WhittakerExtensionStatement : Prop :=
  WhittakerTwistStatement.{u} → WhittakerEisensteinStatement.{u,max t v,h} →
  WhittakerResidueStatement.{u,max t v} →
  ∀ {F : Type u} [Field F] [NumberField F] {r : ℕ} (ψ : AddChar (Adeles F) ℂ),
    (∀ x : F, ψ (algebraMap F (Adeles F) x) = 1) →
    ∀ (σ : Points F (r + 1) ≃* Points F (r + 1)), Compatible ψ σ →
    ∀ {J : Type t} {V : J → Type v} {W : J → Type w}
      [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] (D : Factors V W)
      {n k : ℕ} (A : WhittakerResidue.Scheme n k) (H : Type h)
      (E : Exponent n → D.Sections →ₗ[ℂ] (Points F (r + 1) → ℂ))
      (I : Exponent n → D.Sections ≃ₗ[ℂ] D.Sections)
      (B : D.Discrete →ₗ[ℂ] (Points F (r + 1) → ℂ)),
      Function.Injective B → Paired A E (B.comp D.projection) →
      FiniteVariation I → I (rho n) = D.induced →
      (∀ j, ∀ᶠ z in A.path j, Nonempty (Regular H ψ ((theta F r).trans σ)
        (E z) (E (dual z)) (I z))) →
      ∀ C : D.Discrete ≃ₗ[ℂ] D.Discrete,
        (∀ y, B (C y) = B y ∘ (theta F r).trans σ) ↔ C = D.product

end Langlands.Stabilization.StandardModel
