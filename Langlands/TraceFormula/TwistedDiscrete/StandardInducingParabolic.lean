import Langlands.TraceFormula.TwistedDiscrete.InducedBoundaryPairing
import Langlands.Global.AdelicStandardFamilyPresentation
import Langlands.Global.AdelicIwasawaCompatibleMeasureProof
import Langlands.GroupScheme.Rational.ParabolicCharacterLattice
import Langlands.GroupScheme.Rational.ReductiveWeylFaithfulness
import Langlands.Representation.Plancherel.ParabolicRepresentedComparison
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # Induction at a standard parabolic of a fixed family -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : InductionData F G) (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
local notation "P" => fam.P J
local notation "M" => fam.M J
local notation "A" => AdelicGroupPoints F G
local notation "R" => RealCharacterParameter F P

omit [NumberField F] in
private theorem mono_factor : Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left := by
  let := (fam.isCompatible J).splitComponent.1.isSplitSubtorus.mono
  let := (fam.isCompatible J).levi.isClosedSubgroup.mono
  let := (fam.isCompatible J).parabolic.isClosedSubgroup.mono
  have : Mono (fam.a J ≫ fam.l J ≫ fam.p J).hom.hom.left := by
    change Mono ((fam.a J).hom.hom.left ≫ (fam.l J).hom.hom.left ≫ (fam.p J).hom.hom.left)
    infer_instance
  exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) (fam.isCompatible J).factor_comp)

omit [NumberField F] in
private theorem projection : ∃ q : P ⟶ M, fam.l J ≫ q = 𝟙 M := by
  obtain ⟨_, _, q, _, _, hq, _⟩ := (fam.isCompatible J).levi.exists_unipotentRadical_retraction
  exact ⟨q, hq⟩

/-- The induction data of a standard parabolic, using its given radical, Levi and
split component and the Iwasawa measure for the specified maximal compact. -/
def ofStandard (hK : IsIwasawaCompact (fam.p J) D.K) : InducingParabolic D M := by
  letI := fam.isClosedImmersion_p J
  let hμ := iwasawaCompatibleMeasureExistence F G P M (fam.U J) (fam.A J) (fam.p J) (fam.iU J)
    (fam.l J) (fam.a J) (fam.standardPresentation J) D.hG (fam.isUnipotentRadical J) D.K hK D.hmax
  letI : Module.Free ℤ (rationalCharacters P) :=
    ((fam.standardPresentation J).rationalCharacters_free_finite D.hG).1
  letI : Module.Finite ℤ (rationalCharacters P) :=
    ((fam.standardPresentation J).rationalCharacters_free_finite D.hG).2
  letI : FiniteDimensional ℝ R := Module.Finite.base_change ℤ ℝ _
  let n := Module.finrank ℝ R
  let bump : ContDiffBump (0 : Fin n → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  exact {
    «P» := fam.P J
    U := fam.U J
    «A» := fam.A J
    p := fam.p J
    iU := fam.iU J
    l := fam.l J
    π := (projection fam J).choose
    hπ := (projection fam J).choose_spec
    hUR := fam.isUnipotentRadical J
    hMul := Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication
      (fam.standardPresentation J) D.hG (fam.isUnipotentRadical J)
    a := fam.a J
    r := fam.standardPresentation J
    monoI := fam.mono_i
    finiteW := @Fintype.ofFinite _ (D.hG.finite_relativeWeylGroup _ fam.maximalSplit)
    monoF := mono_factor fam J
    hA := fam.isSplitTorus_splitComponent J
    hT := fam.isSplitTorus_torus
    hK := hK
    μM := hμ.choose
    haar := hμ.choose_spec.1
    hμM := hμ.choose_spec.2
    n := n
    e := (Module.finBasis ℝ R).equivFun.symm
    β := bump.normed volume
    hβ := ⟨bump.continuous_normed, bump.hasCompactSupport_normed, bump.nonneg_normed,
      bump.integral_normed⟩ }

variable (hK : IsIwasawaCompact (fam.p J) D.K)

theorem ofStandard_isForm (φ : A → ℂ) :
    (ofStandard D fam J hK).IsForm φ ↔ IsSquareIntegrableInducedForm D.K hK.isCompact
      D.rho D.hsmooth D.hcalc (fam.p J) (fam.iU J) (fam.l J) φ := Iff.rfl

theorem ofStandard_boundaryRestriction (φ : A → ℂ) (y : normOneSubgroup F M × D.K) :
    (ofStandard D fam J hK).boundaryRestriction φ y =
      φ (AdelicGroupPoints.map F M G (fam.l J ≫ fam.p J) y.1.val * y.2.val) := by
  rw [map_comp_apply_of_hom]
  rfl

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
