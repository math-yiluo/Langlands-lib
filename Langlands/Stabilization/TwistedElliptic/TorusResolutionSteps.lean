import Langlands.Stabilization.TwistedElliptic.TorusResolution
import Langlands.GroupScheme.FixedRepresentabilityStatement

/-! # The inputs of the torus resolution of the stable centralizer

Labesse, *Stable twisted trace formula*, IV.1, pp. 509–510, builds the square
`Ssc → Tsc`, `S → T` from a maximal torus `Ssc` of the simply connected cover of
the derived group of the stable centralizer `I`, the centralizer `S` of its image
in `I` and the centralizer `T` of `S` in `G`, and uses the torus `V = T/S`. This
module states the five inputs of that construction and the implication that
assembles them, together with geometric exactness, into
`TorusResolutionStatement`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer Centralizer

universe u

/-- The identity component of the stable centralizer of a rational
quasi-semisimple point `p θ` is connected reductive, in characteristic zero. -/
def StableIdentityReductiveStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p → IsConnectedReductive (identityComponent (stable hG θ p))

/-- Labesse IV.1, p. 509: let `Ssc` be a maximal torus of the simply connected
cover of the derived group of the identity component of the stable centralizer
`I` of a rational quasi-semisimple point `p θ`, and let `S` be the centralizer in
`I` of the image of `Ssc`. Then `S` is a closed subgroup of `G`, and its
centralizer in `G` is a maximal torus `T` that contains `S` and is stable under
`Ad(p) ∘ θ`. -/
def StableToralCentralizerStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p →
    ∀ (DI CI : GroupScheme (Spec (CommRingCat.of F)))
      (dI : DI ⟶ identityComponent (stable hG θ p)) (πI : CI ⟶ DI),
      IsSimplyConnectedDerivedCover dI πI →
    ∀ (Ssc : CommGroupScheme (Spec (CommRingCat.of F))) (s : Ssc.toGrp ⟶ CI),
      IsMaximalTorus s →
      (toralCentralizer (stableι hG θ p)
          (s ≫ πI ≫ dI ≫ identityComponentι (stable hG θ p))).IsClosedRepresentable ∧
      ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ G),
        IsMaximalTorus t ∧
        toralCentralizer (stableι hG θ p)
            (s ≫ πI ≫ dI ≫ identityComponentι (stable hG θ p)) ≤
          SubgroupFunctor.range t ∧
        SubgroupFunctor.range t =
          (toralCentralizer (stableι hG θ p)
            (s ≫ πI ≫ dI ≫ identityComponentι (stable hG θ p))).centralizer ∧
        SubgroupFunctor.range (t ≫ (adjointAt θ p).hom) = SubgroupFunctor.range t

/-- A homomorphism `φ : H ⟶ G` of connected reductive groups lifts to the simply
connected covers of their derived groups, in characteristic zero. -/
def DerivedCoverLiftStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k]
    (H G DH CH DG CG : GroupScheme (Spec (CommRingCat.of k)))
    (dH : DH ⟶ H) (πH : CH ⟶ DH) (dG : DG ⟶ G) (πG : CG ⟶ DG),
    IsSimplyConnectedDerivedCover dH πH → IsSimplyConnectedDerivedCover dG πG →
    ∀ φ : H ⟶ G, ∃ lift : CH ⟶ CG, lift ≫ πG ≫ dG = πH ≫ dH ≫ φ

/-- The inverse image of a maximal torus of a connected reductive group in the
simply connected cover of its derived group is represented by a maximal torus
of the cover. -/
def DerivedCoverMaximalTorusComapStatement : Prop :=
  ∀ (k : Type u) [Field k] (G D C : GroupScheme (Spec (CommRingCat.of k)))
    (d : D ⟶ G) (π : C ⟶ D), IsSimplyConnectedDerivedCover d π →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of k))) (t : T.toGrp ⟶ G),
      IsMaximalTorus t →
      ∃ (Tsc : CommGroupScheme (Spec (CommRingCat.of k))) (tsc : Tsc.toGrp ⟶ C),
        IsMaximalTorus tsc ∧
        SubgroupFunctor.range tsc = (SubgroupFunctor.range t).comap (π ≫ d)

/-- The fppf quotient of a torus over a field by a closed subgroup exists and is
a torus. -/
def TorusClosedQuotientStatement : Prop :=
  ∀ (k : Type u) [Field k] (T : CommGroupScheme (Spec (CommRingCat.of k))),
    IsTorus T.toGrp →
    ∀ N : SubgroupFunctor T.toGrp, N.IsClosedRepresentable →
      ∃ (V : CommGroupScheme (Spec (CommRingCat.of k))) (v : T.toGrp ⟶ V.toGrp),
        IsTorus V.toGrp ∧ RelativeRoot.IsFppfQuotient N v

/-- The five inputs above imply `TorusResolutionStatement`. -/
def TorusResolutionReductionStatement : Prop :=
  StableIdentityReductiveStatement.{u} → StableToralCentralizerStatement.{u} →
    DerivedCoverLiftStatement.{u} → DerivedCoverMaximalTorusComapStatement.{u} →
      TorusClosedQuotientStatement.{u} → TorusResolutionStatement.{u}

end Langlands.Stabilization.TwistedElliptic
