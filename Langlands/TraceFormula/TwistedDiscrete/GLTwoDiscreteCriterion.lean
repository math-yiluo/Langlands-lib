import Langlands.TraceFormula.TwistedDiscrete.NonzeroGradientCriterion
import Langlands.Global.GeneralLinearStandardFamilyCompact
import Langlands.GroupScheme.GeneralLinearRelativeDimension
import Langlands.Automorphic.GroupSchemeActualDifferential

/-! # A discrete trace-class criterion for GL₂ over a number field -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicBlockEisensteinGeometry
open Langlands.Global.GeneralLinearStandardFamily Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete.GLTwo

open ProperLevi

variable (F : Type) [Field F] [NumberField F]

local notation "R" => CommRingCat.of F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) R

private local instance glAffine : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) R

private local instance glFinite : LocallyOfFiniteType (G).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin 2))
  inferInstance

/-- The identity representation and standard adelic compact for GL₂. -/
def inductionData : InductionData F G where
  hG := isConnectedReductive_generalLinear F (Fin 2)
  K := standardCompactPoints F 2
  hmax := standardCompactPoints_isMaximalCompact F 2
  N := 2
  rho := 𝟙 G
  hrho := IsClosedSubgroup.of_iso (Iso.refl G)
  d := Nat.card (Fin 2 × Fin 2)
  hsmooth := smoothOfRelativeDimensionStatement (Fin 2) R
  hcalc := Automorphic.GroupSchemeFunctions.adelicDifferentialCommutator_of_smooth F G
    (smoothOfRelativeDimensionStatement (Fin 2) R)

local notation "𝓓₀" => inductionData F
local notation "𝓕" => family F 2
set_option quotPrecheck false in
local notation "K∞" => (𝓓₀).K.comap (ofInfinite F G).toMonoidHom
set_option quotPrecheck false in
local notation "hI" => isIwasawaCompact_p F 2 (𝓕).bot
local notation "ν" => Aubert.General.RationalPointFamily.GL.upperCocharacter F 2

omit [NumberField F] in
/-- There is just one relative simple root for the upper Borel. -/
theorem simpleRoots :
    simpleRelativeRoots (diagonalTorus (Fin 2) R) ν =
      {simpleRootCharacter F (N := 2) 0} := by
  rw [simpleRelativeRoots_eq]
  apply Set.range_eq_singleton
  intro a
  rw [show a = 0 by omega]

/-- The ordinary canonical discrete action of every adelic test on GL₂ is trace class
under the two regularity statements and a nonzero split gradient at the upper Borel. -/
theorem canonicalTraceClass (hs : InducedFormSmoothStatement)
    (ha : HeightSectionAutomorphyStatement) {n : ℕ} {X : Fin n → smoothModel F (𝓓₀).d}
    {J : Finset (Fin n)} (hX : AdaptedFrame (𝓓₀).hsmooth K∞ X J)
    (hg : HasNonzeroSplitGradient (𝓓 := 𝓓₀) (𝓕) (𝓕).bot hI X) :
    CanonicalDiscreteTraceClass (isConnectedReductive_generalLinear F (Fin 2)) := by
  exact canonicalTraceClass_of_nonzeroSplitGradient (𝓓 := 𝓓₀)
    (hi := isMaximalSplitTorus_diagonalTorus F)
    (hν := Aubert.General.RationalPointFamily.GL.upperCocharacter_generic F 2)
    (hK := hI) hs ha (simpleRoots F) (isMaximalCompactSubgroup_levi F 2) hX hg

/-- The same hypotheses give a polynomially counted discrete spectrum. -/
theorem nonempty_countedSpectrum (hs : InducedFormSmoothStatement)
    (ha : HeightSectionAutomorphyStatement) {n : ℕ} {X : Fin n → smoothModel F (𝓓₀).d}
    {J : Finset (Fin n)} (hX : AdaptedFrame (𝓓₀).hsmooth K∞ X J)
    (hg : HasNonzeroSplitGradient (𝓓 := 𝓓₀) (𝓕) (𝓕).bot hI X) :
    Nonempty (CountedDiscreteSpectrum (𝓓₀).hsmooth
      (canonicalL2RightAction F G centralSplitTorusCharacter (𝓓₀).hG)) :=
  (nonempty_countedSpectrum_iff_canonicalTraceClass (hG := (𝓓₀).hG) (𝓓₀).hsmooth).mpr
    (canonicalTraceClass F hs ha hX hg)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete.GLTwo
