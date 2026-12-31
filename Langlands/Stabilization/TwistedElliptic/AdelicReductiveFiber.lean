import Langlands.GroupScheme.Descent.FiniteCoefficientReductiveExtension
import Langlands.GroupScheme.Reductive.AlmostAllPlacesQuasiSplitClauseReduction
import Langlands.GroupScheme.RelativeLevi.HenselianQuasiSplitProof
import Langlands.Stabilization.TwistedElliptic.CriterionAdelicLifting

/-! # Quasi-split fibres of reductive groups over the adeles -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open Langlands.Global Langlands.GroupScheme
open Langlands.GroupScheme.Descent.FiniteCoefficient

universe u

namespace Langlands.Stabilization.TwistedElliptic.Adelic

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]

/-- A reductive group over the adeles has quasi-split fibres over almost all
finite completions. The group need not descend to the number field. -/
theorem eventually_isQuasiSplit (N : GroupScheme (Spec (CommRingCat.of (Adeles F))))
    (hN : IsReductive N) :
    ∀ᶠ v : FinitePlace F in cofinite, IsQuasiSplit
      ((GroupScheme.baseChange (Spec.map (CommRingCat.ofHom (finiteProjection F v)))).obj N) := by
  let := hN.smooth
  let := hN.isAffineHom
  have : IsAffine N.X.left := isAffine_of_isAffineHom N.X.hom
  let : Algebra (ULift.{u} ℤ) (Adeles F) := ULift.algebra' ℤ (Adeles F)
  obtain ⟨D, -⟩ := exists_homModel (R := ULift.{u} ℤ) (A := Adeles F) homGeneral (𝟙 N) ∅
  let E := D.reductiveExtension hN
  have hE : IsReductive E.source := (D.reductiveExtension_spec hN).2.1
  have hZ : Algebra.FiniteType ℤ (ULift.{u} ℤ) :=
    Algebra.FiniteType.of_surjective (Algebra.ofId ℤ (ULift.{u} ℤ)) fun x => ⟨x.down, rfl⟩
  have : Algebra.FiniteType ℤ E.coefficients :=
    Algebra.FiniteType.trans hZ (E.coefficients.fg_iff_finiteType.mp E.finite)
  let i := algebraMap E.coefficients (Adeles F)
  filter_upwards [eventually_integral i] with v hv
  let V := v.adicCompletionIntegers F
  let p := ((finiteProjection F v).comp i).codRestrict V hv
  let b := Spec.map (CommRingCat.ofHom p)
  let j := Spec.algebraMap V (FiniteCompletion F v)
  let M := (GroupScheme.baseChange b).obj E.source
  let : HenselianLocalRing V :=
    AlmostAllPlacesQuasiSplitReduction.henselianLocalRing_adicCompletionIntegers F v
  have hM : IsReductive M := hE.baseChange b
  obtain ⟨-, B, l, hl⟩ := (henselianFiniteResidueQuasiSplit V M hM).1
  have hq : IsQuasiSplit ((GroupScheme.baseChange j).obj M) :=
    ⟨hM.isConnectedReductive_algebraMap _, _, _, hl.fieldPoint hM j⟩
  let a := Spec.map (CommRingCat.ofHom (finiteProjection F v))
  have e : a ≫ Spec.algebraMap E.coefficients (Adeles F) = j ≫ b := by
    unfold a j b Spec.algebraMap
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    rfl
  apply hq.of_iso
  exact (GroupScheme.baseChange a).mapIso E.sourceIso ≪≫
    (baseChangeCompIso _ a E.source).symm ≪≫
    eqToIso (congrArg (fun f => (GroupScheme.baseChange f).obj E.source) e) ≪≫
    baseChangeCompIso b j E.source

end Langlands.Stabilization.TwistedElliptic.Adelic
