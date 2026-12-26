import Langlands.Stabilization.TwistedElliptic.TorusClassSequence
import Langlands.Stabilization.Elliptic.GlobalTateNakayamaExhaust
import Langlands.Stabilization.Elliptic.TorusShaGaloisNatural
import Langlands.Endoscopy.LocalDuality.FundamentalClasses

/-! # Functorial Tate–Nakayama maps for the adelic-class sequence -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.Stabilization.TwistedElliptic.TorusClass

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global Representation Multiplicative
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

attribute [local instance] level_numberField levelFintype

variable {F : Type} [Field F] [NumberField F]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))} (f : S.toGrp ⟶ T.toGrp)

/-- Geometric cocharacters, followed by the given homomorphism. -/
def cocharacterMap : IntertwiningMap (geometricAction F S) (geometricAction F T) where
  toLinearMap := (TorusShaLattice.postcomp S (D := T) (Additive.ofMul f)
    (AlgebraicClosure F)).toIntLinearMap
  isIntertwining' σ := by
    apply LinearMap.ext
    intro x
    exact (cocharacterLattice.galoisRepresentation_postcompose F (AlgebraicClosure F)
      (G := S) (H := T) (Additive.ofMul f) σ x).symm

abbrev torsion (T : CommGroupScheme (Spec (CommRingCat.of F))) :=
  Multiplicative (TorsionCoinvariants (geometricAction F T))

abbrev onTorsion : torsion S →* torsion T := torsionMap (cocharacterMap f)

section Choice

variable (hT : IsTorus T.toGrp)

private def splitting : Level F := (split_larger F T hT ⊥).choose

private theorem splits : IsSplitTorus
    ((CommGroupScheme.baseChange (algebraBaseMap F (splitting hT))).obj T).toGrp :=
  (split_larger F T hT ⊥).choose_spec.2

private def tateHom : torsion T →* TorusAdeleH1 F T :=
  MonoidHom.mk' (fun x => geometricDuality F T (splitting hT) (splits hT) x.toAdd)
    (fun x y => geometricDuality_add F T (splitting hT) (splits hT) x.toAdd y.toAdd)

private theorem tateHom_at (E : Level F)
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
    (ξ : levelTorsion F T E) :
    tateHom hT (ofAdd (levelTransport F T E hs ξ)) = levelDuality F T E hs ξ := by
  change geometricDuality F T (splitting hT) (splits hT) _ = _
  rw [← geometricDuality_eq_level F T E hs (splitting hT) (splits hT)]
  exact geometricDuality_levelTransport F T E hs ξ

private theorem tateHom_surjective : Function.Surjective (tateHom hT) := by
  intro y
  obtain ⟨E, -, hs, z, hz⟩ := exists_level_levelClass F T hT y ⊥
  let ξ := (levelClassMap F T E hs).symm (groupCohomology.H1π _ z)
  refine ⟨ofAdd (levelTransport F T E hs ξ), ?_⟩
  rw [tateHom_at, levelDuality, show levelClassMap F T E hs ξ = _ from
    AddEquiv.apply_symm_apply _ _, levelOfH1_H1π, hz]

/-- The arithmetic Tate–Nakayama isomorphism in the direction from
cocharacters to locally constant classes. -/
def tate : torsion T ≃* TorusAdeleH1 F T :=
  MulEquiv.ofBijective (tateHom hT) ⟨fun _ _ h =>
    toAdd.injective (geometricDuality_injective F T (splitting hT) (splits hT) hT h),
    tateHom_surjective hT⟩

theorem tate_at (E : Level F)
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
    (ξ : levelTorsion F T E) :
    tate hT (ofAdd (levelTransport F T E hs ξ)) = levelDuality F T E hs ξ :=
  tateHom_at hT E hs ξ

end Choice

section Level

variable (E : Level F)
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj S).toGrp)
  (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)

private abbrev post := TorusShaLattice.postcomp S (D := T) (Additive.ofMul f) E

omit [NumberField F] in
private theorem post_action (g : Gal(E/F)) (x : latRep F S E) :
    cocharacterLattice.galoisRepresentation F E T g (post f E x) =
      post f E (cocharacterLattice.galoisRepresentation F E S g x) :=
  cocharacterLattice.galoisRepresentation_postcompose F E (G := S) (H := T)
    (Additive.ofMul f) g x

private theorem cochain_map (x : latRep F S E) (b : Gal(E/F) × Gal(E/F) → Ideles E)
    (g : Gal(E/F)) :
    coeffMap f (adelicTateCochain F S E x b g) = adelicTateCochain F T E (post f E x) b g := by
  unfold adelicTateCochain
  rw [map_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [post_action]
  exact (TorusShaGaloisNatural.adelicEvaluation_comp (T := S) (D := T) (Additive.ofMul f)
    E (cocharacterLattice.galoisRepresentation F E S (g * t) x) (b (g, t))).symm

private theorem transport_map (ξ : levelTorsion F S E) (η : levelTorsion F T E)
    (x : latRep F S E)
    (hx : Coinvariants.mk (integralAction (latRep F S E)) x = ξ.val)
    (hy : Coinvariants.mk (integralAction (latRep F T E)) (post f E x) = η.val) :
    onTorsion f (ofAdd (levelTransport F S E hs ξ)) = ofAdd (levelTransport F T E ht η) := by
  apply toAdd.injective
  apply Subtype.ext
  change Coinvariants.map _ _ (cocharacterMap f) (levelTransport F S E hs ξ).val =
    (levelTransport F T E ht η).val
  rw [levelTransport_val F S E hs ξ x hx, levelTransport_val F T E ht η _ hy,
    Coinvariants.map_mk]
  exact congrArg (Coinvariants.mk (geometricAction F T))
    (TorusShaLattice.towerExtension_comp E.1 S (D := T) (Additive.ofMul f) x).symm

include ht in
private theorem natural_at (hS : IsTorus S.toGrp) (hT : IsTorus T.toGrp)
    (ξ : levelTorsion F S E) :
    mapOne f (tate hS (ofAdd (levelTransport F S E hs ξ))) =
      tate hT (onTorsion f (ofAdd (levelTransport F S E hs ξ))) := by
  obtain ⟨x, hx⟩ := Coinvariants.mk_surjective _ ξ.val
  obtain ⟨a, ha⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (arithmeticClasses F E)
  choose b hb using fun p => QuotientGroup.mk_surjective (a p)
  obtain ⟨hn, z, hz, hzξ, hzσ⟩ := levelDuality_witness F S E hs a ha b hb ξ x hx
  have hn' : (∑ g : Gal(E/F),
      cocharacterLattice.galoisRepresentation F E T g (post f E x)) = 0 := by
    simp only [post_action, ← map_sum, hn, map_zero]
  let η : levelTorsion F T E := ⟨_, mk_mem_torsion F T E (post f E x) hn'⟩
  obtain ⟨-, w, hw, hwη, hwσ⟩ := levelDuality_witness F T E ht a ha b hb η (post f E x) rfl
  rw [transport_map f E hs ht ξ η x hx rfl, tate_at, tate_at, ← hzξ, ← hwη]
  apply Subtype.ext
  refine congrArg (Quotient.mk _) (Subtype.ext (funext fun σ => ?_))
  change coeffMap f (z.val σ) = w.val σ
  rw [hzσ, hwσ, cochain_map]

end Level

/-- Naturality, with the same fundamental class on both sides. -/
theorem tate_natural (hS : IsTorus S.toGrp) (hT : IsTorus T.toGrp) (x : torsion S) :
    mapOne f (tate hS x) = tate hT (onTorsion f x) := by
  obtain ⟨D, -, hD⟩ := split_larger F S hS ⊥
  obtain ⟨E, hle, ht⟩ := split_larger F T hT D
  let : Algebra D E := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower F D E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hs := hD.baseChange_fieldTower F D E S.toGrp
  obtain ⟨ξ, hξ⟩ := (levelTransport F S E hs).surjective x.toAdd
  have hx : ofAdd (levelTransport F S E hs ξ) = x := congrArg ofAdd hξ
  rw [← hx]
  exact natural_at f E hs ht hS hT ξ

end Langlands.Stabilization.TwistedElliptic.TorusClass
