import Langlands.TraceFormula.TwistedDiscrete.StandardInducingParabolic
import Langlands.TraceFormula.TwistedDiscrete.RelativeHeightSection
import Langlands.TraceFormula.TwistedDiscrete.RankOneRadialEquation
import Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermEquivariance
import Langlands.Global.AdelicSquareIntegrableInducedNormOne

/-! # Minimal parabolic inducing forms from automorphic height sections -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open ProperLevi

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
local notation "A" => AdelicGroupPoints F G

section Equivariance
variable (J : StandardIndex F G fam.i fam.ν) {K : Subgroup (AdelicGroupPoints F G)}
local notation "P" => fam.P J
local notation "p" => AdelicGroupPoints.map F P G (fam.p J)
local notation "ρ" => halfModulusParameter F P

/-- The height section has the correct split covariance for every underlying function. -/
theorem heightSection_equivariant [IsClosedImmersion (fam.p J).hom.hom.left]
    (hK : IsIwasawaCompact (fam.p J) K) (ψ : A → ℂ) (b : RealCharacterDual F P) :
    IsSplitComponentEquivariant (fam.p J) (fam.l J) (heightSection fam J hK ψ b) := by
  intro a ha g
  let x := AdelicGroupPoints.map F (fam.M J) P (fam.l J) a
  have hx : x ∈ fam.positiveSplitComponent J := fam.map_levi_mem_positiveSplitComponent J ha
  obtain ⟨E, hE⟩ := (fam.standardPositiveLog J).2
  let y := E.symm (Multiplicative.ofAdd (b - hK.height (p x * g)))
  have hy : characterLog F P y.val + hK.height (p x * g) = b := by
    rw [← hE, show E y = _ from E.apply_symm_apply _, toAdd_ofAdd, sub_add_cancel]
  have hxy : characterLog F P (y.val * x) + hK.height g = b := by
    rw [characterLog_mul, add_assoc, ← hK.height_map_mul]
    exact hy
  change heightSection fam J hK ψ b (p x * g) = parameterPower F P ρ x * heightSection fam J hK ψ b g
  rw [heightSection_eq fam J hK ψ b _ y.property hy,
    heightSection_eq fam J hK ψ b _ ((fam.positiveSplitComponent J).mul_mem y.property hx) hxy]
  simp only [StandardParabolicFamily.normalizedAction, StandardParabolicFamily.parameterPower_mul, map_mul, mul_assoc,
    parameterPower_neg]
  field_simp [parameterPower_ne_zero]

end Equivariance

variable (D : InductionData F G) (hK : IsIwasawaCompact (fam.p fam.bot) D.K)
local notation "B" => fam.bot
local notation "Y" => InducingParabolic.ofStandard D fam B hK
local notation "Kinf" => D.K.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G))
local notation "H" => RealCharacterDual F (fam.P B)
local notation "X" => (fam.relativeSimpleRoots B → ℝ)

/-- In the minimal case, automorphy of the height section suffices. -/
theorem heightSection_mem_of_automorphic (ψ : A → ℂ) (b : H)
    (h : fam.IsAutomorphicOn D.hsmooth Kinf D.rho B (heightSection fam B hK ψ b)) :
    heightSection fam B hK ψ b ∈ inducingForms Y := by
  let := fam.isClosedImmersion_p B
  exact (fam.isSquareIntegrableInducedForm_iff_normOneLeviSquare B hK.isCompact D.rho D.hsmooth D.hcalc
    h (heightSection_equivariant fam B hK ψ b)).mpr
      (fam.integrable_normOneLeviSquare_bot hK.isCompact h.2.1.1 h.1)

/-- A finite height expansion in inducing forms suffices for the automorphy hypothesis. -/
theorem heightSection_automorphic_of_expansion [IsClosedImmersion (fam.p B).hom.hom.left]
    (ψ : A → ℂ) (hψ : fam.HasSquareIntegrableHeightExpansion D.rho D.hsmooth D.hcalc B hK ψ) (b : H) :
    fam.IsAutomorphicOn D.hsmooth Kinf D.rho B (heightSection fam B hK ψ b) := by
  have h : (Y).IsForm (heightSection fam B hK ψ b) := heightSection_mem fam B hK hψ b
  exact h.1

/-- The family of minimal sections associated to a coroot line, realized inside the
inducing submodule for the standard presentation. -/
def minimalHeightFamily (ψ : A → ℂ) (b v : X)
    (h : ∀ t : ℝ, fam.IsAutomorphicOn D.hsmooth Kinf D.rho B
      (heightSection fam B hK ψ (corootHeight fam B (b + t • v)))) : ℝ → inducingForms Y :=
  fun t => ⟨_, heightSection_mem_of_automorphic fam D hK ψ _ (h t)⟩

section Family
variable {ψ : AdelicGroupPoints F G → ℂ} {b v : fam.relativeSimpleRoots fam.bot → ℝ}
  (h : ∀ t : ℝ, fam.IsAutomorphicOn D.hsmooth (D.K.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G))) D.rho fam.bot
    (heightSection fam fam.bot hK ψ (corootHeight fam fam.bot (b + t • v))))
local notation "u" => minimalHeightFamily fam D hK ψ b v h

theorem minimalHeightFamily_boundary (t : ℝ) (y : normOneSubgroup F (fam.M B) × D.K) :
    (Y).boundaryRestriction (u t).val y =
      Real.sqrt (fam.relativeSplitCoordinateDensity B (b + t • v)).toReal •
        ψ (fam.relativeSplitAdelicPoint B (b + t • v) *
          (AdelicGroupPoints.map F (fam.M B) G (fam.l B ≫ fam.p B) y.1.val * y.2.val)) := by
  let := fam.isClosedImmersion_p B
  rw [InducingParabolic.ofStandard_boundaryRestriction]
  exact heightSection_boundary fam B hK ψ _ y.1 y.2

theorem minimalHeightFamily_right {k : A} (hk : k ∈ D.K) (hp : ∀ g, ψ (g * k) = ψ g)
    (t : ℝ) (g : A) : (u t).val (g * k) = (u t).val g := by
  let := fam.isClosedImmersion_p B
  exact heightSection_right fam B hK hk hp _ _

/-- The rates and degree are extracted from the automorphy of the original function. -/
theorem minimalHeightFamily_radial
    (hM : ∀ J : StandardIndex F G fam.i fam.ν, IsMaximalCompactSubgroup F (fam.M J)
      (D.K.comap (AdelicGroupPoints.map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom))
    (hψ : fam.IsAutomorphicOn D.hsmooth Kinf D.rho B ψ) :
    ∃ (r : Finset ℂ) (m : ℕ), HasRadialFamily (fun i : r => i.val) m u := by
  have hl : IsSplitHeightLine fam B ψ (corootHeight fam B v) u :=
    heightSection_corootLine fam B hK b v (fun t => heightSection_mem_of_automorphic fam D hK ψ _ (h t))
  exact hl.radialFamily_of_automorphic fam B D.hmax hK hM D.hsmooth D.hrho hψ

end Family

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
