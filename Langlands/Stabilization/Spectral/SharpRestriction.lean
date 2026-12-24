import Langlands.Stabilization.Spectral.SharpTwisted
import Langlands.GroupScheme.AffineWeilRestrictionTopology
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.SimplyConnected.Basic

/-! # Restriction of scalars in the sharp unit calculation -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral

open GroupScheme Endoscopy.SimultaneousTransfer

universe u w

namespace Sharp

variable {F E : Type u} [Field F] [Field E]
  {G : GroupScheme (Spec (CommRingCat.of F))} {H : GroupScheme (Spec (CommRingCat.of E))}
  {θ : G ≅ G} {τ : H ≅ H} {D D' : Diagram.{u,u,w}}

/-- Identification on both point groups, respecting twisted conjugation.
Tests are transported before passing to invariant quotients. -/
structure Transport (A : LocalAction θ D) (B : LocalAction τ D') where
  points : rationalPoints G ≃* rationalPoints H
  sharp : Points θ ≃* Points τ
  rational_map : ∀ x, sharp (rational θ x) = rational τ (points x)
  conjugate : ∀ a p q, Conjugates θ a p q → Conjugates τ (sharp a) (points p) (points q)
  push : D.source.Test →ₗ[ℂ] D'.source.Test
  value : ∀ f p, B.value (push f) (points p) = A.value f p
  descend : D.source.Q →ₗ[ℂ] D'.source.Q
  classes : ∀ f, descend (D.source.classOf f) = D'.source.classOf (push f)

variable {A : LocalAction θ D} {B : LocalAction τ D'}

/-- The geometric inputs for the particular triples of MW III.6.2 needed
in X.6.2. The presentation includes the marked pinned automorphism on the
split group and the canonical Weil restriction formula on points. -/
structure Particular [Algebra F E] [FiniteDimensional F E]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    (T : Transport A B) where
  sc : IsSimplyConnected H
  pinning : SplitPinning H
  pinned : pinning.Iso pinning
  realizes : pinned.groupIso = τ
  roots : Nonempty pinning.rootIndex
  model : G ≅ AffineWeil.groupScheme F E H
  formula : ∀ x, T.points x = (GaloisPointComparison.rationalCoeffEquiv E H).symm
    (AffineWeil.basePointsEquiv F E H (GaloisPointComparison.rationalCoeffEquiv F
      (AffineWeil.groupScheme F E H) (rationalPoints.map model.hom x)))
  twisted : ∀ x, T.points (rationalPoints.map θ.hom x) = rationalPoints.map τ.hom (T.points x)

end Sharp

open Sharp

/-- Transport of the unit, the quotient and the trivial sharp projection,
and X.6.2(ii) on an exceptional presentation by restriction of scalars. -/
def SharpRestrictionStatement : Prop :=
  ∀ {F E : Type u} [Field F] [Field E] [CharZero F] [CharZero E]
    [Algebra F E] [FiniteDimensional F E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    {G : GroupScheme (Spec (CommRingCat.of F))} {H : GroupScheme (Spec (CommRingCat.of E))}
    [IsAffine G.X.left] [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    {θ : G ≅ G} {τ : H ≅ H} {D D' : Diagram.{u,u,w}}
    {A : LocalAction θ D} {B : LocalAction τ D'} (T : Transport A B)
    {K : Subgroup (rationalPoints G)} {K' : Subgroup (rationalPoints H)}
    (_ : ∀ x, x ∈ K ↔ T.points x ∈ K') {P : LocalTransfer B 1}
    (S : TwistedSpectrum P K') (s : A.Representatives) (f : D.source.Q),
    (∃ b : A.Q ≃ B.Q, ∀ a, b (A.quotientMap a) = B.quotientMap (T.sharp a)) ∧
    (∀ a, T.descend (A.act a f) = B.act (T.sharp a) (T.descend f)) ∧
    (A.IsUnit K f → B.IsUnit K' (T.descend f)) ∧
    (∀ t : B.Representatives, T.descend (A.project s (trivialExtension θ) f) =
      B.project t (trivialExtension τ) (T.descend f)) ∧
    ∀ _ : Particular T, ¬ IsTorus H ∧
      ∀ l : D.source.Q →ₗ[ℂ] ℂ, (∃ φ : (S.Triplet → ℂ) →ₗ[ℂ] ℂ,
        ∀ g, l g = φ (S.elliptic (T.descend g))) →
      A.IsUnit K f → l (A.project s (trivialExtension θ) f) = 0

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.SharpRestrictionStatement
