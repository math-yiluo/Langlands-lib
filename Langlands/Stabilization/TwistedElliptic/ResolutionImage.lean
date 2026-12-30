import Langlands.Stabilization.TwistedElliptic.EllipticIndex
import Langlands.Stabilization.TwistedElliptic.AdelicCoefficientProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicRestriction
import Langlands.Stabilization.TwistedElliptic.LevelTensor

/-! # The image of the degree-one map when `H²` of `S_sc` vanishes

Labesse, *Stable twisted trace formula: elliptic terms*, IV.1, proof of
Lemma IV.1.3, p. 511. If every adelic-class 2-cocycle of `S_sc` is a
coboundary, the image of `H¹ab(𝔸_F/F, I) → H¹ab(𝔸_F/F, G)` in the shifted
torus model depends only on `Tsc → T → V`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

universe u

namespace CoeffComplex

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (D : CoeffComplex Γ)

/-- Total cocycles `(a, b, c)` with `a = 1`. -/
def normalized : Subgroup D.cycles where
  carrier := {x | x.val.1 = 1}
  one_mem' := rfl
  mul_mem' {x y} hx hy := by
    change x.val.1 * y.val.1 = 1
    rw [show x.val.1 = 1 from hx, show y.val.1 = 1 from hy, one_mul]
  inv_mem' {x} hx := by
    change x.val.1⁻¹ = 1
    rw [show x.val.1 = 1 from hx, inv_one]

end CoeffComplex

variable {F : Type u} [Field F] [NumberField F]

open Adelic

namespace TorusResolution

variable {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} (R : TorusResolution i)

/-- The classes of cocycles `(1, b, c)` of `[Ssc → T → V]` in
`H¹ab(𝔸_F/F, G)`, that is, the classes `(1, b, 1)` of `[Tsc → T → 1]` with
`v ∘ b` a coboundary. -/
def toralImage : Subgroup R.AmbientClassH1 :=
  R.shiftedStable.classes.normalized.map
    (R.shiftedAmbient.classOf.comp R.shiftedInclusion.cycles)

/-- For anisotropic `Ssc` the image of the degree-one map is `toralImage`. -/
theorem range_eq_toralImage (h : IsAnisotropic R.Ssc.toGrp) :
    R.shiftedInclusion.onH0.range = R.toralImage := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    induction z using QuotientGroup.induction_on with
    | _ x =>
      obtain ⟨u,hu⟩ := vanishesTwo_classes R.Ssc R.maxSsc.1 h x.val.1 x.property.1
        x.property.2.2.1
      let w := R.shiftedStable.classes.toCycles
        ((adelicCoefficient (F := F)).1 R.shiftedStable).2 (u,1)
      have hw : w ∈ R.shiftedStable.classes.boundaries := ⟨(u,1),rfl⟩
      refine ⟨x / w, ?_, ?_⟩
      · change x.val.1 / w.val.1 = 1
        exact div_eq_one.mpr (funext fun p => (hu p.1 p.2).symm)
      · have he : R.shiftedStable.classes.classOf (x / w) =
            R.shiftedStable.classes.classOf x := by
          rw [map_div, show R.shiftedStable.classes.classOf w = 1 from
            (QuotientGroup.eq_one_iff w).mpr hw, div_one]
        change R.shiftedInclusion.onH0 (R.shiftedStable.classes.classOf (x / w)) =
          R.shiftedInclusion.onH0 (R.shiftedStable.classes.classOf x)
        rw [he]
  · rintro _ ⟨x, _, rfl⟩
    exact ⟨R.shiftedStable.classes.classOf x, rfl⟩

end TorusResolution

end Langlands.Stabilization.TwistedElliptic
