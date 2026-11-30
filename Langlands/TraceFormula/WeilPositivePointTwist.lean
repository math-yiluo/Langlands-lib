import Langlands.Global.AdelicNormOneDecomposition
import Langlands.TraceFormula.AdelicGroupAutomorphism

/-! # Galois twisting and the positive central factor in a Weil restriction -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula.AdelicGroupAutomorphism

namespace Langlands.TraceFormula

variable (F L : Type u) [Field F] [NumberField F] [Field L]
  [Algebra F L] [FiniteDimensional F L]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (σ : L ≃ₐ[F] L)

local notation "W" => weilGroup F L G
local notation "τ" => unitGaloisAut F L G σ

/-- The adelic Weil unit lands in the fixed points of coefficient conjugation. -/
theorem adelicAut_unitGaloisAut_map_unit (x : AdelicGroupPoints F G) :
    adelicAut F τ (map F G W (AffineWeil.unit F L G) x) =
      map F G W (AffineWeil.unit F L G) x := by
  let A := CommAlgCat.of F (Adeles F)
  let q := G.affinePointsTarget (AffineWeil.unit F L G) A x
  change (weilGroup F L G).affinePointsTarget (AffineWeil.unitGaloisAction F L G σ) A q = q
  apply (AffineWeil.unitGroundPointsEquiv F L G A).injective
  rw [AffineWeil.unitGaloisAction_groundPoints, show
    AffineWeil.unitGroundPointsEquiv F L G A q = TensorGaloisPoint.extend F L (Adeles F) G x
    from AffineWeil.unitGroundPointsEquiv_unit F L G A x,
    TensorGaloisPoint.conjugate_extend]

variable (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (i : T.toGrp ⟶ G)

/-- A positive point entering the Weil restriction through the unit is fixed. -/
theorem adelicAut_unitGaloisAut_positivePointMap (a : intrinsicSubgroup F T) :
    adelicAut F τ (positivePointMap F W T (i ≫ AffineWeil.unit F L G) a) =
      positivePointMap F W T (i ≫ AffineWeil.unit F L G) a := by
  rw [positivePointMap_apply, ← map_comp_apply]
  exact adelicAut_unitGaloisAut_map_unit F L G σ _

/-- Coefficient conjugation acts on the norm-one coordinate and fixes the positive
coordinate of the central direct product. -/
theorem adelicAut_unitGaloisAut_normOneDecomposition
    (j : T.toGrp ⟶ W) (hj : Function.Injective (characterRestrict j))
    [(characterRestrict j).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
    (hc : IsCentral j)
    (hunit : j = i ≫ AffineWeil.unit F L G)
    (p : intrinsicSubgroup F T × normOneSubgroup F W) :
    adelicAut F τ (normOneDecompositionMulEquiv F W T j hj I e hc p) =
      normOneDecompositionMulEquiv F W T j hj I e hc (p.1, normOneAut F τ p.2) := by
  have hfix : adelicAut F τ (positivePointMap F W T j p.1) =
      positivePointMap F W T j p.1 := by
    rw [hunit]
    exact adelicAut_unitGaloisAut_positivePointMap F L G σ T i p.1
  rw [normOneDecompositionMulEquiv_apply, normOneDecompositionMulEquiv_apply, map_mul, hfix]
  rfl

end Langlands.TraceFormula
