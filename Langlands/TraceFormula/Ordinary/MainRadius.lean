import Langlands.TraceFormula.Ordinary.ProfileDetection
import Langlands.Stabilization.Spectral.CasimirRadius
import Langlands.TraceFormula.TwistedDiscrete.HeightConcentration

/-! # Main term at an imaginary radius by the Cartan Casimir -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.NormalizedDiscrete

universe w

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {d n : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
  {Y : Fin n → smoothModel F d} {J : Finset (Fin n)}

/-- Compatibility of a signed frame with the chosen radius. Its signed squares
are the Casimir of an invariant form with nonnegative real inverse quadratic
form on the real covectors of the Cartan frame. -/
def HasRadiusCasimir (C : ArchCartanFrame F G hs) (Y : Fin n → smoothModel F d)
    (J : Finset (Fin n)) : Prop :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F G hs
  letI := smoothLieGroup F G hs
  letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)
  letI : FiniteDimensional ℂ L := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] smoothModel F d))
  ∃ B : CartanCasimir C.H, B.element.val = signedSquares hs Y J ∧ B.Nonnegative C.basis

theorem HasRadiusCasimir.lower_bound {C : ArchCartanFrame F G hs}
    {K : Subgroup (InfiniteAdelicGroupPoints F G)} (hB : HasRadiusCasimir C Y J)
    (hY : AdaptedFrame hs K Y J) (t : ℝ) :
    ∃ A : ℝ, ∀ ν, infinitesimalRadius F G hs C ν = t → -A ≤ (hY.signedValue ν).re := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)
  let : FiniteDimensional ℂ L := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] smoothModel F d))
  obtain ⟨B, he, hp⟩ := hB
  obtain ⟨A, hA⟩ := B.lower_bound C.basis C.split hp (LinearEquiv.refl ℝ _) t
  refine ⟨A, fun ν ht => ?_⟩
  have hν := hA ν (C.parameter ν) (C.isParameter ν) ht
  have eq : B.element = ⟨signedSquares hs Y J, hY.2.2⟩ := Subtype.ext he
  rw [eq] at hν
  exact hν

variable [LocallyOfFiniteType G.X.hom]

namespace mainTerm

variable (hG : IsConnectedReductive G) (D : TestCompacts F G)
  (K : Subgroup (AdelicGroupPoints F G)) (hK : IsMaximalCompactSubgroup F G K)
  (hD : K.comap (ofInfinite F G).toMonoidHom = D.K) (C : ArchCartanFrame F G hs)
  (hY : AdaptedFrame hs D.K Y J) (hB : HasRadiusCasimir C Y J)

local notation "reg" => canonicalL2RightAction F G centralSplitTorusCharacter hG

include hK hD hY hB in
theorem finiteProfiles_of_halfMass (hm : CanonicalHalfMass hG hs Y) (t : ℝ) :
    (mainTerm hG).FiniteProfiles hG (radiusSet hG C t) D := by
  apply finiteProfiles_radius hG D K hK hD C t
  intro b
  obtain ⟨A, hA⟩ := hB.lower_bound hY t
  exact (mainTerm hG).profileCharacters_finite hG D b C t reg (norm_canonicalL2RightAction hG)
    (action_projection hG) (hY.canonicalSpectrum D.compact hm) hY
    (hY.canonicalSpectrum_X D.compact hm) ⟨A, fun ν hν => hA ν hν.1⟩

include hK hD hY hB in
theorem finiteProfiles_of_compact [CompactSpace (CanonicalQuotient F G)] (t : ℝ) :
    (mainTerm hG).FiniteProfiles hG (radiusSet hG C t) D :=
  finiteProfiles_of_halfMass hG D K hK hD C hY hB (canonicalHalfMass_of_compact hG) t

end mainTerm

namespace DiscreteComponent

variable [IsAffineHom G.X.hom] (D : DiscreteComponent.{w} F G)

local notation "I₀" => D.data.induction

/-- The proper terms are indexed by the same pairs as in the Weyl sum. -/
theorem finiteProfiles_of_proper (t : ℝ)
    (hm : (mainTerm (I₀).hG).FiniteProfiles (I₀).hG (D.data.atRadius t) D.A.D)
    (hp : ∀ i : D.data.Pair, (D.data.terms.properTerm i).FiniteProfiles
      (I₀).hG (D.data.atRadius t) D.A.D) : D.FiniteProfiles t := by
  intro i
  change Option D.data.Pair at i
  cases i with
  | none => exact hm
  | some i => exact hp i

variable {X : Fin n → smoothModel F D.data.induction.d}
  (hD : D.data.induction.K.comap (ofInfinite F G).toMonoidHom = D.A.D.K)
  (hX : AdaptedFrame D.data.induction.hsmooth D.A.D.K X J)
  (hB : HasRadiusCasimir D.data.frame X J)

include hD hX hB in
theorem finiteProfiles_of_halfMass (hm : CanonicalHalfMass (I₀).hG (I₀).hsmooth X) (t : ℝ)
    (hp : ∀ i : D.data.Pair, (D.data.terms.properTerm i).FiniteProfiles
      (I₀).hG (D.data.atRadius t) D.A.D) : D.FiniteProfiles t :=
  D.finiteProfiles_of_proper t (mainTerm.finiteProfiles_of_halfMass (I₀).hG D.A.D
    (I₀).K (I₀).hmax hD D.data.frame hX hB hm t) hp

include hD hX hB in
theorem estimated_of_compact [CompactSpace (CanonicalQuotient F G)] [IsEmpty D.data.Pair]
    (t : ℝ) (g : D.A.D.normOne) : D.Estimated t g :=
  D.estimated_of_finiteProfiles t (D.finiteProfiles_of_halfMass hD hX hB
    (canonicalHalfMass_of_compact (I₀).hG) t (fun i => isEmptyElim i)) g

end DiscreteComponent

end Langlands.TraceFormula.Ordinary
