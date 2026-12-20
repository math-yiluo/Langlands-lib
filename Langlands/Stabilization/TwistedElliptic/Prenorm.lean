import Langlands.Stabilization.TwistedElliptic.InnerForm
import Langlands.GroupScheme.Reductive.FieldExtensionProof

/-! # Geometric centralizers, L-pairs and prenorms

Labesse II.1 and III.3. The coordinate of a prenorm belongs to the
geometric quasi-split chart and need not be rational.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Centralizer

universe u

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

namespace QuasiSplitChart

variable (L : QuasiSplitChart F) (q : Geom L.group)

theorem reductiveClosure : IsConnectedReductive (overClosure L.group) :=
  connectedReductiveFieldExtensionStatement F (AlgebraicClosure F) L.group
    L.quasiSplit.isConnectedReductive

/-- The twisting automorphism after geometric base change. -/
abbrev twistClosure : overClosure L.group ≅ overClosure L.group :=
  (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso L.twist

/-- The adjoint action of the geometric point `q θ*`. -/
def actionAt : overClosure L.group ≅ overClosure L.group :=
  adjointAt L.twistClosure ((geomEquiv L.group).symm q)

/-- A geometric Borel pair preserved by the point. -/
structure PreservedPair where
  borel : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))
  torus : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))
  b : borel ⟶ overClosure L.group
  t : torus.toGrp ⟶ overClosure L.group
  pair : IsBorelPair b t
  preservesBorel :
    SubgroupFunctor.range (b ≫ (L.actionAt q).hom) = SubgroupFunctor.range b
  preservesTorus :
    SubgroupFunctor.range (t ≫ (L.actionAt q).hom) = SubgroupFunctor.range t

/-- The torus of the pair in coefficient coordinates. -/
def pairTorus (P : L.PreservedPair q) : Subgroup (Geom L.group) :=
  (rationalPoints.map P.t).range.map (geomEquiv L.group).toMonoidHom

variable [CharZero F]

/-- The subgroup `G_q°` on geometric points. -/
def connectedPoints : Subgroup (Geom L.group) :=
  let C := full L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q)
  (neutralPoints C.hom).map (geomEquiv L.group).toMonoidHom

/-- The inclusion of the geometric stable centralizer. -/
abbrev stableInclusion :=
  stableι L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q)

/-- Labesse's `I_q` on geometric points. -/
def I : Subgroup (Geom L.group) :=
  (rationalPoints.map (L.stableInclusion q)).range.map (geomEquiv L.group).toMonoidHom

/-- Labesse's `J_q` on geometric points, generated using the tori of the
preserved pairs. Independence of the pair is part of `PrenormStatement`. -/
def J : Subgroup (Geom L.group) :=
  L.connectedPoints q ⊔ ⨆ P : L.PreservedPair q, L.pairTorus q P

end QuasiSplitChart

variable [CharZero F] {θ : G ≅ G} {L : QuasiSplitChart F}

/-- Labesse III.3.2 in the quasi-semisimple locus. -/
structure LPair (D : TwistedInnerForm θ L) where
  point : Geom L.group
  quasiSemisimple : Nonempty (L.PreservedPair point)
  a : Gal F → Geom L.group
  continuous : IsLocallyConstant a
  mem : ∀ σ, a σ ∈ L.J point
  defect_eq : ∀ σ τ, defect a σ τ = defect D.u σ τ
  descent : D.Descent point a

namespace LPair

variable {D : TwistedInnerForm θ L} (A B : LPair D)

/-- Labesse III.3.3, retaining the common transporter for both equalities. -/
def IsPrenorm (p : rationalPoints G) : Prop :=
  ∃ x : Geom L.group, D.translate x (geometricPoint p) = A.point ∧
    D.translatedCochain x = A.a

/-- Conjugation of `L`-pairs as in III.3.2. -/
def Conjugate : Prop :=
  ∃ y : Geom L.group, (geomChart L.twist).conj y A.point = B.point ∧
    ∀ σ : Gal F, y * B.a σ * (σ • y)⁻¹ = A.a σ

/-- Equivalence of `L`-pairs as in III.3.5. -/
def Equivalent : Prop :=
  ∃ y : Geom L.group, (geomChart L.twist).conj y A.point = B.point ∧
    ∀ σ : Gal F, y * B.a σ * (σ • y)⁻¹ * (A.a σ)⁻¹ ∈ L.I A.point

end LPair

/-- Independence of the Borel pair in II.1 and the stable conjugacy test
of III.3.6 for any two given prenorms. -/
def PrenormStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] (L : QuasiSplitChart F),
    (∀ (q : Geom L.group) (P : L.PreservedPair q),
      L.J q = L.connectedPoints q ⊔ L.pairTorus q P) ∧
    ∀ {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
      (θ : G ≅ G) (D : TwistedInnerForm θ L),
      Equivalence (LPair.Equivalent (D := D)) ∧
      ∀ (p r : rationalPoints G) (A B : LPair D),
        A.IsPrenorm p → B.IsPrenorm r →
        (StablyConjugate hG θ p r ↔ A.Equivalent B)

end Langlands.Stabilization.TwistedElliptic
