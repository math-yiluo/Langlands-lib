import Langlands.TraceFormula.TwistedDiscrete.RelativeHeightGrowth
import Langlands.Stabilization.Spectral.InducingRadial
import Langlands.Analysis.FiniteSubspaceInterpolation

/-! # Scalar profiles of coroot sections in the inducing space -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.RestrictionSplitCentre

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open ProperLevi

/-- Pointwise membership in a finite-dimensional space of scalar functions
passes to every algebraic linear functional on the range of the family. -/
theorem profile_of_linear {B Z : Type*} (W : Submodule ℂ (B → ℂ)) [FiniteDimensional ℂ W]
    {f : B → Z → ℂ} (hf : ∀ g, (fun b => f b g) ∈ W) (L : (Z → ℂ) →ₗ[ℂ] ℂ) :
    (fun b => L (f b)) ∈ W := by
  obtain ⟨m, t, w, hw, he⟩ := finiteSubspaceInterpolation B Unit (fun _ => W)
  have hex (b : B) : f b = ∑ j, w () j b • f (t j) := by
    funext g
    simpa only [Fintype.sum_unique, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      he (fun b => f b g) ((le_iSup (fun _ : Unit => W) ()) (hf g)) b
  have h : (fun b => L (f b)) = ∑ j, L (f (t j)) • w () j := by
    funext b
    rw [hex b, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h]
  exact W.sum_mem fun j _ => W.smul_mem _ (hw () j)

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {𝓓 : InductionData F G}
local notation "A" => AdelicGroupPoints F G

section Sections
variable {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] {Y : InducingParabolic 𝓓 M}
  {Γ : Subgroup (AdelicGroupPoints F G)} (R : Y.RealizedAction 1 Γ)

include R in
/-- Linear extensions in both directions of the graph of continuous sections.
Their values away from that graph are immaterial. -/
theorem exists_section_maps :
    ∃ (P : Y.Space →ₗ[ℂ] (A → ℂ)) (Q : (A → ℂ) →ₗ[ℂ] Y.Space),
      ∀ x φ, Y.IsSection x φ → P x = φ ∧ Q φ = x := by
  let i := R.R.forms.subtype
  let e := (Langlands.Endoscopy.RationalPullback.Functions Γ).subtype.comp R.R.eval
  have hi := LinearMap.leftInverse_comp_of_inj R.R.forms.ker_subtype
  have he := LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr
    (show Function.Injective e from (Submodule.injective_subtype _).comp R.R.injective))
  refine ⟨e.comp i.leftInverse, i.comp e.leftInverse, fun x φ h => ?_⟩
  obtain ⟨w, rfl, hw⟩ := (R.model.graph _ _).mpr h
  have hw' : e w = φ := by
    simp only [MonoidHom.one_apply, Circle.coe_one, one_mul] at hw
    exact hw
  rw [← hw']
  change e (i.leftInverse (i w)) = e w ∧ i (e.leftInverse (e w)) = i w
  exact ⟨congrArg e (LinearMap.congr_fun hi w), congrArg i (LinearMap.congr_fun he w)⟩
end Sections

variable (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p J) K)
local notation "P" => fam.P J
local notation "B" => (fam.relativeSimpleRoots J → ℝ)
local notation "π" => AdelicGroupPoints.map F P G (fam.p J)
local notation "δ" => fam.relativeSplitCoordinateDensity J
local notation "z" => fam.relativeSplitAdelicPoint J

/-- The normalized section at a relative coroot height. -/
def corootSection (ψ : A → ℂ) (b : B) : A → ℂ :=
  heightSection fam J hK ψ (corootHeight fam J b)

/-- The full section, including evaluations outside the norm-one boundary,
uses just the scalar relative height modes. -/
theorem corootSection_profile (ψ : A → ℂ) (g : A) :
    (fun b => corootSection fam J hK ψ b g) ∈ relativeHeightModes fam J ψ := by
  let x := (fam.standardPositiveLog J).2.choose.symm (Multiplicative.ofAdd (-hK.height g))
  have hx : characterLog F P x.val = -hK.height g := by
    unfold x
    rw [← (fam.standardPositiveLog J).2.choose_spec,
      MulEquiv.apply_symm_apply]
    rfl
  let c := parameterPower F P (-halfModulusParameter F P) x.val
  refine Eq.mpr (congrArg (· ∈ relativeHeightModes fam J ψ) ?_)
    ((relativeHeightModes fam J ψ).smul_mem c (relativeHeightModes.mem fam J ψ (π x.val * g)))
  funext b
  let t := (fam.relativeSplitCoordinatesEquiv J).symm b
  let y := fam.relativeParabolicSplitPoint J t
  have hy : characterLog F P y = corootHeight fam J b :=
    fam.characterLog_relativeParabolicSplitPoint J b
  have hl : characterLog F P (y * x.val) + hK.height g = corootHeight fam J b := by
    rw [characterLog_mul, hy, hx, add_assoc, neg_add_cancel, add_zero]
  dsimp only [Pi.smul_apply, corootSection]
  rw [heightSection_eq fam J hK _ _ _ (Subgroup.mul_mem _
    (fam.relativeParabolicSplitPoint_mem J t) x.property) hl, StandardParabolicFamily.normalizedAction,
    StandardParabolicFamily.parameterPower_mul, map_mul, mul_assoc (π y), Complex.real_smul,
    sqrt_relativeSplitCoordinateDensity, smul_eq_mul, mul_comm _ c, mul_assoc]
  unfold y
  rw [fam.map_relativeParabolicSplitPoint]

/-- Every linear functional of the inducing sections has its profile in the
same finite-dimensional space as the pointwise constant term profiles. -/
theorem corootSection_linear_profile
    {Y : InducingParabolic 𝓓 (fam.M J)} {Γ : Subgroup (AdelicGroupPoints F G)}
    (R : Y.RealizedAction 1 Γ) {ψ : A → ℂ} [FiniteDimensional ℂ (relativeHeightModes fam J ψ)]
    {u : B → Y.Space} (hu : ∀ b, Y.IsSection (u b) (corootSection fam J hK ψ b))
    (L : Y.Space →ₗ[ℂ] ℂ) : (fun b => L (u b)) ∈ relativeHeightModes fam J ψ := by
  obtain ⟨_, Q, hQ⟩ := exists_section_maps R
  have he : (fun b => L (u b)) = fun b => (L.comp Q) (corootSection fam J hK ψ b) := by
    funext b
    rw [LinearMap.comp_apply, (hQ _ _ (hu b)).2]
  rw [he]
  exact profile_of_linear _ (corootSection_profile fam J hK ψ) _

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
