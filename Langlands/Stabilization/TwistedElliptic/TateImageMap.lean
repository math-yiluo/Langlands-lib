import Langlands.Stabilization.TwistedElliptic.IdeleValueMap
import Langlands.Stabilization.TwistedElliptic.EndoscopicRoots

/-! # Pushing the graph of the Tate map forward along a homomorphism of tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Endoscopy.LocalDuality Endoscopy.TwistedConjugacy GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Adelic

open NumberField Global ClassFieldTheory.Global

variable {F : Type u} [Field F] [NumberField F]
  {U V : CommGroupScheme (Spec (CommRingCat.of F))} (f : U.toGrp ⟶ V.toGrp)

/-- The class of the pushforward of a cocycle is the pushforward of its class. -/
theorem mapContinuousH1Hom_lcClass (z : Cocycle (Gal F) (Classes U))
    (hz : IsLocallyConstant z.val) :
    mapContinuousH1Hom (classMap f) (classMap_action f) (lcClass z hz) =
      lcClass (mapCocycle (classMap f) (classMap_action f) z) (hz.comp (classMap f)) :=
  rfl

/-- A witness of `TateImage U ν c` at a finite Galois splitting field `E` of `U` which also
splits `V` is carried by `f` to a witness of
`TateImage V (ν ≫ geomTorusMap f) (f_* c)` at the same field. -/
theorem tateImage_map_of_isSplitTorus {ν : X U} {c : First U}
    (E : Type u) [iE : Field E] [nE : NumberField E] [aE : Algebra F E]
    [aK : Algebra E (AlgebraicClosure F)] [sE : IsScalarTower F E (AlgebraicClosure F)]
    [gE : IsGalois F E] [fE : Fintype Gal(E/F)]
    (hV : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj V).toGrp)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (a : RelativeIdeleCocycle F E) (b : Gal(E/F) × Gal(E/F) → Ideles E)
    (hx : cocharacterLattice.towerExtension F E (AlgebraicClosure F) U x = ν)
    (hnorm : (∑ g : Gal(E/F), cocharacterLattice.galoisRepresentation F E U g x) = 0)
    (ha : a.cohomologyClass = fundamentalClasses F E)
    (hb : ∀ p, QuotientGroup.mk (b p) = a p)
    (z : Cocycle (Gal F) (Classes U)) (hz : IsLocallyConstant z.val) (hzc : lcClass z hz = c)
    (hzv : ∀ σ, z.val σ = tateCochain U E x b (σ.restrictNormal E)) :
    TateImage V (ν ≫ geomTorusMap f) (mapContinuousH1Hom (classMap f) (classMap_action f) c) := by
  refine ⟨E, iE, nE, aE, aK, sE, gE, fE, hV, x ≫ baseMap f E, a, b, ?_, ?_, ha, hb,
    mapCocycle (classMap f) (classMap_action f) z, hz.comp (classMap f), ?_, fun σ => ?_⟩
  · rw [towerExtension_comp, hx]
  · rw [sum_galoisRepresentation_comp, hnorm, Limits.zero_comp]
  · rw [← hzc, mapContinuousH1Hom_lcClass]
  · change classMap f (z.val σ) = _
    rw [hzv, classMap_tateCochain]

end Adelic

end Langlands.Stabilization.TwistedElliptic
