import Langlands.Stabilization.TwistedElliptic.Prenorm
import Langlands.Endoscopy.SimultaneousTransfer.Source

/-! # Special prenorms on the strongly regular locus

The special-pair condition is the innerness condition of Labesse III.4.3.
The quasi-split condition concerns the descended stable centralizer.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer Centralizer

universe u

variable {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}

namespace QuasiSplitChart

variable (L : QuasiSplitChart F) (q : Geom L.group)

/-- The centre of the auxiliary group on geometric points. -/
def centerJ : Subgroup (Geom L.group) :=
  L.J q ⊓ Subgroup.centralizer (L.J q : Set (Geom L.group))

/-- Labesse III.4.1 on the quasi-semisimple locus. The central translation
is `ζ_σ = q σ(q)⁻¹`. -/
def SemiSpecial : Prop :=
  Nonempty (L.PreservedPair q) ∧
  (∀ (σ : Gal F) (t : Geom L.group), σ • t ∈ L.J q ↔ t ∈ L.J q) ∧
  ∀ σ : Gal F, q * (σ • q)⁻¹ ∈ L.centerJ q

/-- The stable centralizer has a closed model in `G*` over the ground field. -/
def DescendsI : Prop :=
  ∃ (K : GroupScheme (Spec (CommRingCat.of F))) (i : K ⟶ L.group),
    IsClosedSubgroup i ∧
    SubgroupFunctor.range ((GroupScheme.baseChange (toAlgebraicClosure F)).map i) =
      SubgroupFunctor.range (L.stableInclusion q)

/-- A descended stable centralizer with quasi-split identity component. -/
def QuasiSplitI : Prop :=
  ∃ (K : GroupScheme (Spec (CommRingCat.of F))) (i : K ⟶ L.group)
    (_ : Smooth K.X.hom) (_ : IsAffineHom K.X.hom),
    IsClosedSubgroup i ∧
    SubgroupFunctor.range ((GroupScheme.baseChange (toAlgebraicClosure F)).map i) =
      SubgroupFunctor.range (L.stableInclusion q) ∧
    IsQuasiSplit (identityComponent K)

end QuasiSplitChart

namespace LPair

/-- Labesse III.4.3. Each conjugation induced by the cochain on `I` is
conjugation by a point of `I` itself. -/
def Special (A : LPair D) : Prop :=
  L.SemiSpecial A.point ∧
  ∀ σ : Gal F, ∃ c ∈ L.I A.point, ∀ t ∈ L.I A.point,
    A.a σ * t * (A.a σ)⁻¹ = c * t * c⁻¹

end LPair

namespace TwistedInnerForm

variable (D : TwistedInnerForm θ L)

/-- A point admitting a special pair that is a prenorm for `p θ`. -/
def SpecialPrenorm (p : rationalPoints G) (q : Geom L.group) : Prop :=
  ∃ A : LPair D, A.point = q ∧ A.Special ∧ A.IsPrenorm p

/-- The restriction of `Int(x) ψ` to the stable subgroup identifies the
two geometric groups and has inner Galois discrepancy. -/
def IdentifiesInner (hG : IsConnectedReductive G) (p : rationalPoints G)
    (q x : Geom L.group) : Prop :=
  let base := GroupScheme.baseChange (toAlgebraicClosure F)
  let e := D.groupIso ≪≫ (overClosure L.group).innerIso ((geomEquiv L.group).symm x)
  SubgroupFunctor.range (base.map (stableι hG θ p) ≫ e.hom) =
    SubgroupFunctor.range (L.stableInclusion q) ∧
  ∃ c : Gal F → Geom L.group, IsLocallyConstant c ∧
    (∀ σ, c σ ∈ L.I q) ∧
    ∀ (σ : Gal F) (t : Geom G), t ∈ geomStable hG θ p →
      geomIso e (σ • t) = c σ * (σ • geomIso e t) * (c σ)⁻¹

/-- The existence and inner-form assertions of III.4.9 at a given point. -/
def SpecialPrenormConclusion (hG : IsConnectedReductive G) (p : rationalPoints G) : Prop :=
  (∃ q : Geom L.group, D.SpecialPrenorm p q ∧ L.QuasiSplitI q) ∧
  ∀ A : LPair D, A.Special → A.IsPrenorm p →
    L.DescendsI A.point ∧
    ∀ x : Geom L.group, D.translate x (geometricPoint p) = A.point →
      D.translatedCochain x = A.a → D.IdentifiesInner hG p A.point x

end TwistedInnerForm

/-- The strongly regular case of Labesse III.4.9. -/
def RegularPrenormStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (L : QuasiSplitChart F)
    (D : TwistedInnerForm θ L) (p : rationalPoints G),
    Nonempty (RegularModel θ p) → D.SpecialPrenormConclusion hG p

end Langlands.Stabilization.TwistedElliptic
