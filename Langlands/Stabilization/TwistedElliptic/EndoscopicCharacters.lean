import Langlands.Stabilization.TwistedElliptic.AdelicCohomology
import Langlands.GroupScheme.AffinePointTopologicalGroup
import Mathlib.Topology.Algebra.Group.GroupTopology
import Mathlib.Topology.Algebra.PontryaginDual

/-! # Topology on degree-zero abelianized cohomology and endoscopic characters

The group topology is coinduced by adelic points in degree zero. This
implements the open-image convention of Kottwitz–Shelstad, Appendix C.1,
in the degrees of Labesse IV.1.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]

/-- The topology of evaluation of regular functions in the adele ring. -/
instance Adelic.pointsTopology (T : CommGroupScheme (Spec (CommRingCat.of F))) :
    TopologicalSpace (Points T 𝔸[F]) :=
  letI : TopologicalSpace (CommAlgCat.of F 𝔸[F]) := inferInstanceAs (TopologicalSpace 𝔸[F])
  GroupScheme.affinePointsTopologicalSpace T.toGrp (CommAlgCat.of F 𝔸[F])

namespace ThreeTori

variable (D : ThreeTori F)

/-- The finest group topology making the adelic edge continuous. -/
def adelicTopology : GroupTopology D.adelic.H0 := GroupTopology.coinduced D.adelicEdge

instance adelicSpace : TopologicalSpace D.adelic.H0 := D.adelicTopology.toTopologicalSpace

instance adelicTopologicalGroup : IsTopologicalGroup D.adelic.H0 :=
  D.adelicTopology.toIsTopologicalGroup

/-- The analogous group topology for adelic classes. -/
def classTopology : GroupTopology D.classes.H0 := GroupTopology.coinduced D.classEdge

instance classSpace : TopologicalSpace D.classes.H0 := D.classTopology.toTopologicalSpace

instance classTopologicalGroup : IsTopologicalGroup D.classes.H0 :=
  D.classTopology.toIsTopologicalGroup

end ThreeTori

namespace TorusResolution

variable {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} (R : TorusResolution i)

/-- Classes of ambient adelic points in the last term. -/
def ambientEdge : Points R.T 𝔸[F] →* R.AmbientH0 :=
  R.ambient.edge (extend R.T.toGrp) (action_extend R.T.toGrp)

def ambientTopology : GroupTopology R.AmbientH0 := GroupTopology.coinduced R.ambientEdge

instance ambientSpace : TopologicalSpace R.AmbientH0 := R.ambientTopology.toTopologicalSpace

instance ambientTopologicalGroup : IsTopologicalGroup R.AmbientH0 :=
  R.ambientTopology.toIsTopologicalGroup

/-- Endoscopic characters `𝔎(I,G;F)`, in the given torus resolution. -/
abbrev K := PontryaginDual R.ClassH0

/-- The adelic character group `𝔎(I,G;𝔸_F)`. -/
abbrev AdelicK := PontryaginDual R.AdelicH0

/-- The subgroup `𝔎(I,G;F)₁` of characters trivial on the ambient image. -/
def K₁ : Subgroup R.K where
  carrier := {χ | ∀ x, χ (R.ambientToClasses x) = 1}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro χ ψ h k x
    change χ (R.ambientToClasses x) * ψ (R.ambientToClasses x) = 1
    rw [h x, k x, one_mul]
  inv_mem' := by
    intro χ h x
    change (χ (R.ambientToClasses x))⁻¹ = 1
    rw [h x, inv_one]

/-- Comparison of resolutions on adelic and adelic-class cohomology, with
the ambient subgroup and the projection to adelic classes respected. -/
def Comparable (S : TorusResolution i) : Prop :=
  ∃ (a : R.AdelicH0 ≃ₜ* S.AdelicH0) (c : R.ClassH0 ≃ₜ* S.ClassH0),
    (∀ x, c (R.tori.projection.onH0 x) = S.tori.projection.onH0 (a x)) ∧
    (∀ x, x ∈ R.ambientToClasses.range ↔ c x ∈ S.ambientToClasses.range)

/-- Topology and duality conclusions in one model. -/
def CharacterProperties : Prop :=
  T2Space R.ClassH0 ∧ LocallyCompactSpace R.ClassH0 ∧
  T2Space R.AdelicH0 ∧ LocallyCompactSpace R.AdelicH0 ∧
  IsOpenMap R.tori.classEdge ∧ IsOpenMap R.tori.adelicEdge ∧
  Continuous R.tori.projection.onH0 ∧ Continuous R.ambientToClasses ∧
  IsClosed (R.ambientToClasses.range : Set R.ClassH0) ∧ CompactSpace R.E ∧
  ∃ e : PontryaginDual R.E ≃ₜ* R.K₁,
    ∀ (χ : PontryaginDual R.E) (x : R.ClassH0),
      (e χ).val x = χ (QuotientGroup.mk' R.ambientToClasses.range x)

end TorusResolution

open Centralizer

/-- Local compactness and the description of the dual of `E`, together with
independence up to compatible isomorphism of the torus model. -/
def EndoscopicCharacterStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p →
    ∀ R : TorusResolution (stableι hG θ p),
      R.CharacterProperties ∧ ∀ S : TorusResolution (stableι hG θ p), R.Comparable S

end Langlands.Stabilization.TwistedElliptic
