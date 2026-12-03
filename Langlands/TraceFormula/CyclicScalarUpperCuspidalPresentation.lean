import Langlands.TraceFormula.CyclicScalarUpperSummandUniqueness
import Langlands.TraceFormula.WeilFixedSummandGaloisStability
import Langlands.Automorphic.CuspidalPresentationUniverse
import Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonStatement

/-! # A σ-stable cuspidal presentation of a fixed Weil summand -/

noncomputable section

open MeasureTheory AlgebraicGeometry CategoryTheory NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open WeilGeneralLinearCuspidalTransport

universe u uW

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

attribute [local instance] liftComparisonRationalAddCommGroup liftComparisonContinuousAddCommGroup
  liftComparisonSmoothAddCommGroup liftComparisonFormsAddCommGroup liftComparisonLocalSpaceAddCommGroup

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [CompactSpace (AdeleQuotient L)]
  (r : ℕ) (σ : L ≃ₐ[K] L) (D : CyclicScalarCuspidalSpectra K L r σ)

set_option hygiene false in
local notation "W" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "Z" => Gm (Spec (CommRingCat.of K))
set_option hygiene false in
local notation "zE" => weilGeneralLinearScalarMap K L r
set_option hygiene false in
local notation "zIso" => splitTorus.gmIso (Spec (CommRingCat.of K))
set_option hygiene false in
local notation "hGE" => cyclicWeilGroup_isConnectedReductive K L r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r

private local instance : (characterRestrict zE).range.FiniteIndex := weilScalarCharacter_finiteIndex K L r
private local instance : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] [CompactSpace (AdeleQuotient L)] in
private theorem upperPresentationWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hcE" => upperPresentationWeilCentral K L r
set_option hygiene false in
local notation "SE" => fullAEL2CuspidalSubmodule K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE
set_option hygiene false in
local notation "Fixed" => {Q : D.twisted // D.perm Q = Q}

/-- A twist-fixed Weil summand has a cuspidal realization over `L`, with unitary central
character, σ-stable class and a presentation with irreducible admissible finite factors.
The quotient class map has dense range in that summand. -/
def CyclicScalarUpperCuspidalPresentationStatement (Q : Fixed) : Prop :=
  ∃ (R : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{u,uW} R)
    (Ψ : R.Space →ₗ[ℂ] SE),
    (∀ f, IsWeilFormClass K L r Z zE (Ψ f).val (R.realization.toContinuous f)) ∧
    (LinearMap.range Ψ).topologicalClosure = Q.1.val ∧
    HasUnitaryCentralCharacter R ∧ R.isoClass.IsGaloisStable σ ∧
    ∀ w, (P.localComponent w).IsIrreducible ∧ (P.localComponent w).IsAdmissible

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
theorem cyclicScalarUpperCuspidalPresentation (Q : Fixed) :
    CyclicScalarUpperCuspidalPresentationStatement.{u,uW} K L r σ D Q := by
  let : IsAffine (W).X.left := by
    let : IsAffineHom (W).X.hom := (hGE).isAffineHom
    exact isAffine_of_isAffineHom (W).X.hom
  let : LocallyOfFiniteType (W).X.hom := by
    let : Smooth (W).X.hom := (hGE).smooth
    infer_instance
  let : (characterRestrict zE).range.FiniteIndex := weilScalarCharacter_finiteIndex K L r
  let : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
    normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace
  obtain ⟨R, Ψ, hForms, hClosure⟩ := cyclicScalarUpperSummandRealization K L r σ D Q
  have hUnit := weilCuspidalRealization_hasUnitaryCentralCharacter K L r parabolicDynamic hGE
    Z zE hiE PUnit zIso hcE R Ψ hForms
  have hStable := weilFixedSummandGaloisStable K L r parabolicDynamic hGE Z zE hiE PUnit zIso hcE
    σ D.hΘ D.hΘμ Q.1.val (D.twisted_irreducible Q.1.val Q.1.2)
    (fun x hx => by
      obtain ⟨y, hy, heq⟩ := D.perm_spec Q.1 x hx
      exact ⟨y, Q.2 ▸ hy, heq⟩)
    R Ψ hForms (fun x => hClosure ▸ Submodule.le_topologicalClosure _ (LinearMap.mem_range_self Ψ x))
  obtain ⟨A, hI, hA⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence L r R
  obtain ⟨P₀, hP₀⟩ := R.exists_presentation_of_finiteSlice A hI hA
  obtain ⟨P, hP⟩ := CuspidalSpectralPresentation.exists_small.{u,u,uW} P₀ hP₀
  exact ⟨R, P, Ψ, hForms, hClosure, hUnit, hStable, hP⟩

end Langlands.TraceFormula
