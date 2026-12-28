import Langlands.TraceFormula.Ordinary.OutsideSplitRational
import Langlands.TraceFormula.Ordinary.OutsideSplitRadius
import Langlands.Global.AdelicMaximalCompactFactors
import Langlands.TraceFormula.Ordinary.MainProfiles

/-! # Finite support across all radii for rational split torus tests -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.SelectedTrace
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
local notation "T" => group ℚ
local notation "A" => AdelicGroupPoints ℚ T
local notation "B" => InfiniteAdelicGroupPoints ℚ T
local notation "pr" => canonicalNormOneProjection (reductive ℚ)
local notation "j" => ofInfinite ℚ T

theorem finite_infinite_compact (K : Subgroup B) (hK : IsCompact (K : Set B)) : Finite K := by
  have h1 : ∀ᶠ x : K in 𝓝 1, pr (j x.val) = 1 :=
    (continuous_subtype_val.continuousAt (x := (1 : K))).eventually rational_projection
  have hopen : IsOpen ({1} : Set K) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x (rfl : x = 1)
    filter_upwards [h1] with y hy
    have hm := compactSubgroup_le_normOneSubgroup ℚ T (K.map (j).toMonoidHom)
      (hK.image (j).continuous) (show j y.val ∈ K.map (j).toMonoidHom from ⟨_, y.property, rfl⟩)
    have he : j y.val = (1 : A) := congrArg Subtype.val
      ((canonicalNormOneProjection_coe (reductive ℚ) ⟨_,hm⟩).symm.trans hy)
    apply Subtype.ext
    simpa only [infinite_ofInfinite, map_one, Subgroup.coe_one] using
      congrArg (infinite ℚ T) he
  let := discreteTopology_of_isOpen_singleton_one hopen
  let := isCompact_iff_compactSpace.mp hK
  exact finite_of_compact_of_discrete

universe w
variable (D : DiscreteComponent.{w} ℚ T)
local notation "I₀" => D.data.induction
local notation "R" => canonicalL2RightAction ℚ T centralSplitTorusCharacter (reductive ℚ)
local notation "hR" => norm_canonicalL2RightAction (reductive ℚ)

theorem rational_profiles (t : ℝ) : (mainTerm (reductive ℚ)).FiniteProfiles (reductive ℚ)
    (D.data.atRadius t) D.A.D := by
  apply TraceTerm.finiteProfiles_radius _ _ _ D.data.frame t
  · intro b
    apply (Set.finite_singleton (trivialInfinitesimal (I₀).hsmooth)).subset
    rintro ν ⟨-, i, hν, -⟩
    exact infinitesimal_of_projection (reductive ℚ) (I₀).hsmooth rational_projection hν
  intro ν b
  let K := (I₀).K.comap (j).toMonoidHom
  let : Finite K := finite_infinite_compact K (I₀).hmax.isMaximalCompact_comap_ofInfinite.1
  have hf : FiniteDimensional ℂ ↥(selectedSpan (infinitesimalParts ν R hR) ⊓
      profileAtLevel R hR K b.level ⊤) :=
    (canonicalSelectedProfile_finite (reductive ℚ) (I₀).hsmooth ν ⊥ ⊥ 1 (I₀).K (I₀).hmax
      b.level ⊤ (by infer_instance)).1
  apply Submodule.finiteDimensional_of_le (S₂ := selectedSpan (infinitesimalParts ν R hR) ⊓
    profileAtLevel R hR K b.level ⊤)
  refine le_trans ((mainTerm (reductive ℚ)).profileSpace_le_adelic (reductive ℚ) ν R hR
    (mainTerm.action_projection (reductive ℚ)) D.A.D b) (inf_le_inf_left _ ?_)
  intro x hx
  exact (mem_profileAtLevel _ _ _ _ _ _).mpr
    ⟨((mem_profileAtLevel _ _ _ _ _ _).mp hx).1, fun _ => Submodule.mem_top⟩

/-- Supported pairs of radius and class detected by at least one real twist. -/
def rationalVisible (f : D.A.D.ordinary.space) : Set (Σ t : ℝ, D.support t) :=
  {p | p.2 ∈ visibleOrbits D p.1 f}

theorem finite_rationalVisible (f : D.A.D.ordinary.space) : (rationalVisible D f).Finite := by
  have hf := finite_visibleOrbits D (rational_profiles D (rationalRadius D)) f
  apply (hf.image (Sigma.mk (β := fun t => ↥(D.support t)) (rationalRadius D))).subset
  rintro ⟨t, π⟩ hp
  have he := radius_eq_rationalRadius D π
  subst t
  exact ⟨π, hp, rfl⟩

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
