import Langlands.Endoscopy.SimultaneousTransfer.AlgebraicOrbit
import Langlands.GroupScheme.Absolute.Borel
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.AffineHomImage
import Langlands.GroupScheme.Rational.UnipotentSmoothCenter
import Langlands.GroupScheme.Reductive.CommutingMultiplication
import Langlands.GroupScheme.SubgroupFunctor.ClosedZariskiDescent
import Langlands.GroupScheme.SubgroupIntersection

/-! # The stable centralizer in a rational twisted chart

Labesse, §§I.3 and II.1. For quasi-semisimple points we use the description
in Lemma II.1.4, taking the schematic image over the ground field.
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer QuotientIntegration

universe u

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Preservation of a Borel pair after extension to an algebraic closure. -/
def IsQuasiSemisimple (θ : G ≅ G) (p : rationalPoints G) : Prop :=
  let bc := GroupScheme.baseChange (toAlgebraicClosure F)
  let a := bc.map (adjointAt θ p).hom
  ∃ (B : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F))))
    (T : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure F))))
    (b : B ⟶ bc.obj G) (t : T.toGrp ⟶ bc.obj G),
    IsBorelPair b t ∧ SubgroupFunctor.range (b ≫ a) = SubgroupFunctor.range b ∧
      SubgroupFunctor.range (t ≫ a) = SubgroupFunctor.range t

/-- The centre of the twisted space, on every test scheme. -/
def twistedCenter (θ : G ≅ G) : SubgroupFunctor G :=
  center G ⊓ endomorphismFixedSubgroup θ.hom

namespace Centralizer

variable (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)

/-- The full scheme centralizer of `p θ`, represented by an equalizer. -/
def full (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G) :
    SubgroupFunctor.ClosedRepresentative (endomorphismFixedSubgroup (adjointAt θ p).hom) := by
  letI := hG.isAffineHom
  exact .ofIsClosedRepresentable (endomorphismFixedSubgroup_isClosedRepresentable _)

/-- A closed representative of the scheme centre of the ambient group. -/
def ambientCenter (hG : IsConnectedReductive G) : SubgroupFunctor.ClosedRepresentative (center G) := by
  letI := hG.isAffineHom
  apply SubgroupFunctor.ClosedRepresentative.ofIsClosedRepresentable
  obtain ⟨Z, z, hz, hr⟩ := center_hasClosedRepresentative (G := G)
  exact ⟨Z, z, hr, hz⟩

local notation "C" => (full hG θ p)
local notation "Z" => (ambientCenter hG)

instance fullAffine : IsAffineHom (C).group.X.hom := by
  let := hG.isAffineHom
  exact (C).closed.isAffineHom

instance fullFiniteType : LocallyOfFiniteType (C).group.X.hom := by
  let := hG.smooth
  let : IsClosedImmersion (C).hom.hom.hom.left := (C).closed
  rw [← Over.w (C).hom.hom.hom]
  infer_instance

/-- Intersection of the full fixed group with the scheme centre. -/
abbrev centralPart := subgroupIntersection (C).hom (Z).hom

/-- The central factor included into the full fixed group. -/
def centralPartι : centralPart hG θ p ⟶ (C).group := subgroupIntersectionFst (C).hom (Z).hom

instance centralPartAffine : IsAffineHom (centralPart hG θ p).X.hom :=
  (isClosedSubgroup_subgroupIntersectionFst (C).hom (Z).closed).isAffineHom

instance centralPartFiniteType : LocallyOfFiniteType (centralPart hG θ p).X.hom := by
  let : IsClosedImmersion (centralPartι hG θ p).hom.hom.left :=
    isClosedSubgroup_subgroupIntersectionFst (C).hom (Z).closed
  rw [← Over.w (centralPartι hG θ p).hom.hom]
  infer_instance

/-- The central factor commutes with every point of the full fixed group. -/
theorem centralPart_commute (U : Over (Spec (CommRingCat.of F)))
    (z : U ⟶ (centralPart hG θ p).X) (x : U ⟶ (C).group.X) :
    Commute (z ≫ (centralPartι hG θ p).hom.hom) x := by
  have hz : (z ≫ (centralPartι hG θ p).hom.hom) ≫ (C).hom.hom.hom ∈ (center G).carrier U := by
    rw [Category.assoc, ← Grp.comp_hom_hom, centralPartι, subgroupIntersection_condition]
    apply (Z).represents.2.le U
    exact SubgroupFunctor.mem_range.mpr ⟨z ≫ (subgroupIntersectionSnd (C).hom (Z).hom).hom.hom,
      Category.assoc _ _ _⟩
  apply (C).represents.1.right_cancellation
  rw [MonObj.mul_comp, MonObj.mul_comp]
  exact (commute_of_mem_center hz _).eq

variable [CharZero F]

instance fullSmooth : Smooth (C).group.X.hom :=
  affineCartierSmooth F _ inferInstance inferInstance

/-- Multiplication of `Z_L` and the algebraic identity component inside the full fixed group. -/
def multiplication : centralPart hG θ p ⊗ identityComponent (C).group ⟶ (C).group :=
  commutingSubgroupMultiplicationHom (centralPartι hG θ p) (identityComponentι (C).group)
    (fun U z x => centralPart_commute hG θ p U z (x ≫ (identityComponentι (C).group).hom.hom))

set_option backward.isDefEq.respectTransparency.types false in
instance productAffine : IsAffineHom (centralPart hG θ p ⊗ identityComponent (C).group).X.hom := by
  let : IsAffineHom (Limits.pullback.fst (centralPart hG θ p).X.hom
      (identityComponent (C).group).X.hom) := MorphismProperty.pullback_fst _ _ inferInstance
  change IsAffineHom (Limits.pullback.fst (centralPart hG θ p).X.hom
    (identityComponent (C).group).X.hom ≫ (centralPart hG θ p).X.hom)
  infer_instance

instance productFiniteType :
    LocallyOfFiniteType (centralPart hG θ p ⊗ identityComponent (C).group).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.fst (centralPart hG θ p).X.hom
    (identityComponent (C).group).X.hom ≫ (centralPart hG θ p).X.hom)
  infer_instance

/-- Labesse II.1.4 for quasi-semisimple `p θ`. The formula defines a subgroup
for any `p`, without asserting II.1.4 outside its stated scope. -/
abbrev stable := AffineHomImage.image (multiplication hG θ p)

/-- The map from the stable centralizer into `G`. -/
def stableι : stable hG θ p ⟶ G := AffineHomImage.inclusion (multiplication hG θ p) ≫ (C).hom

/-- Actual rational points of the stable centralizer, viewed inside `G(F)`. -/
def stablePoints : Subgroup (rationalPoints G) := (rationalPoints.map (stableι hG θ p)).range

/-- Labesse's rational index `ι_G(δ)` in III.1.3. -/
def iota : ℕ := Nat.card (LeftQuotient ((stablePoints hG θ p).subgroupOf
    ((rationalTwist θ).centralizer p)))

end Centralizer

open Centralizer

/-- The two inclusions of II.1.4 over `F`, the product description on geometric
points, and positivity of the rational index of III.1.3. -/
def StableCentralizerStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    let C := full hG θ p
    let I := SubgroupFunctor.range (stableι hG θ p)
    let D := SubgroupFunctor.range (identityComponentι C.group ≫ C.hom)
    IsClosedSubgroup (stableι hG θ p) ∧
    D ≤ I ∧ twistedCenter θ ≤ I ∧ I ≤ endomorphismFixedSubgroup (adjointAt θ p).hom ∧
    (∀ (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K],
      let U := (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F K))
      ∀ x : U ⟶ G.X, x ∈ I.carrier U ↔
        ∃ z ∈ (twistedCenter θ).carrier U, ∃ d ∈ D.carrier U, z * d = x) ∧
    neutralPoints C.hom ≤ stablePoints hG θ p ∧
    stablePoints hG θ p ≤ (rationalTwist θ).centralizer p ∧ 0 < iota hG θ p

end Langlands.Stabilization.TwistedElliptic
