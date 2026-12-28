import Langlands.TraceFormula.TwistedDiscrete.NonzeroGradientCriterion
import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Global.AdelicEisensteinFamilyCompacts
import Langlands.Global.AdelicNormOneQuotientIso
import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.Global.AdelicSquareIntegrableInducedNormOne
import Langlands.Global.AdelicTopEisensteinContinuation
import Langlands.Geometry.Building.BruhatTitsAvailabilityProof

/-! # Canonical discrete trace class in relative semisimple rank at most one -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open ProperLevi

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]

section Compact
variable (fam : StandardParabolicFamily F G)

/-- Compactness on the minimal Levi in any relative rank, in the canonical quotient model. -/
theorem compactSpace_canonical_minimalLevi :
    CompactSpace (CanonicalQuotient F (fam.M fam.bot)) := by
  let := fam.compactSpace_normOneRationalQuotient_bot
  let e := canonicalNormOneQuotientHomeomorph F (fam.M fam.bot)
    (fam.isCompatible fam.bot).levi.isConnectedReductive
  exact e.surjective.compactSpace e.continuous

/-- No spectral or differential assumptions are needed on the minimal Levi. -/
theorem canonicalTraceClass_minimalLevi :
    CanonicalDiscreteTraceClass (fam.isCompatible fam.bot).levi.isConnectedReductive := by
  let := compactSpace_canonical_minimalLevi fam
  exact canonicalDiscreteTraceClass_of_compact

/-- If the relative simple system is empty then the minimal Levi maps isomorphically
onto the group. Transport its compact norm-one quotient to the canonical quotient. -/
theorem compactSpace_canonical_of_rankZero (hr : simpleRelativeRoots fam.i fam.ν = ∅) :
    CompactSpace (CanonicalQuotient F G) := by
  have htb : fam.top = fam.bot := Subtype.ext hr
  let : CompactSpace (NormOneRationalQuotient F (fam.M fam.top)) := by
    rw [htb]
    exact fam.compactSpace_normOneRationalQuotient_bot
  let : IsIso (fam.l fam.top ≫ fam.p fam.top) := fam.isIso_topLevi
  let e := asIso (fam.l fam.top ≫ fam.p fam.top)
  have hc : Continuous (normOneQuotientIso e) := by
    apply (LeftCosetSpace.continuous_iff (rationalNormOneSubgroup F (fam.M fam.top))).mpr
    exact (LeftCosetSpace.continuous_mk (rationalNormOneSubgroup F G)).comp
      (normOnePointsIso e).continuous
  let := (normOneQuotientIso e).surjective.compactSpace hc
  let u := canonicalNormOneQuotientHomeomorph F G fam.connectedReductive
  exact u.surjective.compactSpace u.continuous

/-- The rank-zero case of discrete trace class. -/
theorem canonicalTraceClass_of_rankZero (hr : simpleRelativeRoots fam.i fam.ν = ∅) :
    CanonicalDiscreteTraceClass fam.connectedReductive := by
  let := compactSpace_canonical_of_rankZero fam hr
  exact canonicalDiscreteTraceClass_of_compact

end Compact

/-- Existence of a frame realizing a nonzero split gradient at the minimal parabolic.
Only compacts meeting each standard Levi in a maximal compact are tested. -/
def HasMinimalGradientFrames (fam : StandardParabolicFamily F G) : Prop :=
  ∀ (D : InductionData F G) (hK : IsIwasawaCompact (fam.p fam.bot) D.K),
    (∀ Q, IsMaximalCompactSubgroup F (fam.M Q)
      (D.K.comap (AdelicGroupPoints.map F _ G (fam.l Q ≫ fam.p Q)).toMonoidHom)) →
    ∃ (n : ℕ) (X : Fin n → smoothModel F D.d) (J : Finset (Fin n)),
      AdaptedFrame D.hsmooth (D.K.comap (ofInfinite F G).toMonoidHom) X J ∧
      HasNonzeroSplitGradient (𝓓 := D) fam fam.bot hK X

variable (hG : IsConnectedReductive G) {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
  {ν : cocharacterLattice T} (hν : IsGenericCocharacter i ν)
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "Δ" => simpleRelativeRoots i ν

/-- The rank-one reduction with all auxiliary induction data chosen internally. -/
theorem canonicalTraceClass_of_rankOne (hs : InducedFormSmoothStatement)
    (ha : HeightSectionAutomorphyStatement) {α : characterLattice T} (hr : Δ = {α})
    (hg : HasMinimalGradientFrames (𝓕)) : CanonicalDiscreteTraceClass hG := by
  obtain ⟨K, hmax, hK, hM⟩ :=
    (𝓕).exists_goodCompact Langlands.Geometry.Building.bruhatTitsAvailability
  obtain ⟨d, hd⟩ := hG.exists_smoothOfRelativeDimension
  obtain ⟨N, ρ, hρ, -⟩ := InfinitePlaceGroupPoints.exists_closedMatrixRealization G hG
  let D : InductionData F G :=
    ⟨hG, K, hmax, N, ρ, hρ, d, hd, adelicDifferentialCommutator_of_smooth F G hd⟩
  obtain ⟨n, X, J, hX, hgrad⟩ := hg D hK hM
  exact canonicalTraceClass_of_nonzeroSplitGradient (𝓓 := D) (hi := hi) (hν := hν)
    (hK := hK) hs ha hr hM hX hgrad

/-- For relative semisimple rank at most one, only the nonempty simple system
requires a gradient calculation. -/
theorem canonicalTraceClass_of_subsingleton (hs : InducedFormSmoothStatement)
    (ha : HeightSectionAutomorphyStatement) (hr : (Δ).Subsingleton)
    (hg : (Δ).Nonempty → HasMinimalGradientFrames (𝓕)) : CanonicalDiscreteTraceClass hG := by
  rcases Set.eq_empty_or_nonempty (Δ) with he | ⟨α, hα⟩
  · exact canonicalTraceClass_of_rankZero (𝓕) he
  · exact canonicalTraceClass_of_rankOne hG hi hν hs ha (hr.eq_singleton_of_mem hα) (hg ⟨α, hα⟩)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
