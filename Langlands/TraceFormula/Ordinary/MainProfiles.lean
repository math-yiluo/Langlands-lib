import Langlands.TraceFormula.Ordinary.ProfileCharacters
import Langlands.TraceFormula.Ordinary.LabelInflation
import Langlands.TraceFormula.TwistedDiscrete.CanonicalProfileFiniteness

/-! # Compact profiles on the ordinary main term -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.SelectedTrace

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
  (ν : CanonicalInfinitesimalCharacter F G hs)

local notation "Ad" => AdelicGroupPoints F G
local notation "pr" => canonicalNormOneProjection hG

/-- The full adelic selection for one infinitesimal character, with no
additional outside condition. -/
def infinitesimalParts {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : Representation ℂ Ad E) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) : Set (isotypicParts ρ hρ) :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hs
  letI := InfiniteAdelicGroupPoints.smoothLieGroup F G hs
  letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  selectedParts 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) ρ hρ
    (ofInfinite F G).toMonoidHom ν ⊥ ⊥ 1

namespace TraceTerm

variable (T : TraceTerm.{0,0} (normOneSubgroup F G))

theorem infinitesimal_le (ρ : Representation ℂ Ad T.E) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hp : ∀ g x, T.ρ (pr g) x = ρ g x) :
    selectedSpan (T.parts {π | π.HasInfinitesimal hG ν}) ≤
      selectedSpan (infinitesimalParts ν ρ hρ) := by
  have he : ρ = T.ρ.comp pr := by
    ext g x
    exact (hp g x).symm
  subst ρ
  refine Submodule.topologicalClosure_mono (iSup_le fun i => ?_)
  have hi := (UnitaryClass.ofModel_hasInfinitesimal hG ν (T.model i.val)).mp i.property
  have hm : T.inflatedPart hG i.val ∈ infinitesimalParts ν (T.ρ.comp pr) hρ :=
    ⟨(T.model i.val).P.space, hi, rfl⟩
  exact le_iSup_of_le ⟨T.inflatedPart hG i.val, hm⟩ (T.inflatedPart_val hG i.val).ge

theorem profileSpace_le_adelic (ρ : Representation ℂ Ad T.E) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hp : ∀ g x, T.ρ (pr g) x = ρ g x) (D : TestCompacts F G) (b : D.ordinary.Bound) :
    T.profileSpace hG {π | π.HasInfinitesimal hG ν} D b ≤
      selectedSpan (infinitesimalParts ν ρ hρ) ⊓ profileAtLevel ρ hρ D.K b.level b.coeff := by
  refine inf_le_inf (T.infinitesimal_le hG ν ρ hρ hp) ?_
  have he : ρ = T.ρ.comp pr := by
    ext g x
    exact (hp g x).symm
  subst ρ
  exact le_rfl

end TraceTerm

namespace mainTerm

local notation "R" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "hR" => norm_canonicalL2RightAction hG

variable (D : TestCompacts F G) (K : Subgroup (AdelicGroupPoints F G))
  (hK : IsMaximalCompactSubgroup F G K) (hD : K.comap (ofInfinite F G).toMonoidHom = D.K)

include hK hD in
theorem finiteProfiles_infinitesimal :
    (mainTerm hG).FiniteProfiles hG {π | π.HasInfinitesimal hG ν} D := by
  have hf : ∀ (J : OpenSubgroup (FiniteAdelicGroupPoints F G)) (E : Submodule ℂ (D.K → ℂ)),
      FiniteDimensional ℂ E → FiniteDimensional ℂ ↥(selectedSpan (infinitesimalParts ν R hR) ⊓
        profileAtLevel R hR D.K J E) := by
    rw [← hD]
    intro J E hE
    exact (canonicalSelectedProfile_finite hG hs ν ⊥ ⊥ 1 K hK J E hE).1
  intro b
  have finite_of_le {U W : Submodule ℂ (mainTerm hG).E} (h : U ≤ W)
      (hw : FiniteDimensional ℂ W) : FiniteDimensional ℂ U :=
    Submodule.finiteDimensional_of_le h
  exact finite_of_le ((mainTerm hG).profileSpace_le_adelic hG ν R hR
    (action_projection hG) D b) (hf b.level b.coeff b.finite)

include hK hD in
theorem finiteProfiles_radius (C : ArchCartanFrame F G hs) (t : ℝ)
    (h : ∀ b, ((mainTerm hG).profileCharacters hG D b C t).Finite) :
    (mainTerm hG).FiniteProfiles hG (radiusSet hG C t) D :=
  (mainTerm hG).finiteProfiles_radius hG D C t h
    (fun ν => finiteProfiles_infinitesimal hG ν D K hK hD)

end mainTerm
end Langlands.TraceFormula.Ordinary
