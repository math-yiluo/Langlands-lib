import Langlands.TraceFormula.TwistedDiscrete.InducedHeightSection
import Langlands.Global.AdelicWeakShellAveraging
import Langlands.Global.AdelicNestedSplitDensity

/-! # Boundary restriction of height sections in relative coroot coordinates -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)}
local notation "P" => fam.P J
local notation "A" => AdelicGroupPoints F G
local notation "M" => fam.M J
local notation "H" => RealCharacterDual F P
local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "xP" => fam.relativeParabolicSplitPoint J
local notation "xG" => fam.relativeSplitAdelicPoint J
set_option quotPrecheck false in
local notation "e" => (fam.relativeSplitCoordinatesEquiv J).symm
local notation "δ" => fam.relativeSplitCoordinateDensity J
local notation "j" => AdelicGroupPoints.map F M G (fam.l J ≫ fam.p J)

/-- The positive square root of the coordinate density is the normalizing character. -/
theorem sqrt_relativeSplitCoordinateDensity (c : X) :
    (Real.sqrt (δ c).toReal : ℂ) = parameterPower F P (-halfModulusParameter F P) (xP (e c)) := by
  obtain ⟨a, ha, he⟩ : ∃ a : ℝ, 0 ≤ a ∧ fam.halfModulus J (xP (e c)) = (a : ℂ) :=
    ⟨_, Real.sqrt_nonneg _, fam.halfModulus_eq_sqrt J _⟩
  have hd : (δ c).toReal = (a ^ 2)⁻¹ := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_inv, Complex.ofReal_pow, ← he]
    exact fam.relativePositiveDensity_toReal J (e c)
  rw [hd, Real.sqrt_inv, Real.sqrt_sq ha, Complex.ofReal_inv, ← he, parameterPower_neg]
  rfl

/-- Relative coroot coordinates as a linear map into the full parabolic height space. -/
def corootHeight : X →ₗ[ℝ] H where
  toFun c := ∑ a, c a • fam.relativeCoroot J a
  map_add' c d := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t c := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
    smul_smul]

variable (hK : IsIwasawaCompact (fam.p J) K)

/-- Evaluate the canonical height section on a norm-one Levi point times a compact
point. The equality holds for every function and at every coroot coordinate. -/
theorem heightSection_boundary [IsClosedImmersion (fam.p J).hom.hom.left]
    (ψ : A → ℂ) (c : X) (m : normOneSubgroup F M) (k : K) :
    heightSection fam J hK ψ (corootHeight fam J c) (j m.val * k.val) =
      Real.sqrt (δ c).toReal • ψ (xG c * (j m.val * k.val)) := by
  have hzero : hK.height (j m.val * k.val) = 0 := by
    rw [map_comp_apply_of_hom, hK.height_map_mul, hK.height_of_mem k.property,
      InducedInnerProductIntegrable.characterLog_map_of_mem_normOne (fam.l J) m.property, add_zero]
  have hl : characterLog F P (xP (e c)) + hK.height (j m.val * k.val) = corootHeight fam J c := by
    rw [hzero, add_zero, fam.characterLog_relativeParabolicSplitPoint]
    rfl
  rw [heightSection_eq fam J hK _ _ _ (fam.relativeParabolicSplitPoint_mem J (e c)) hl,
    StandardParabolicFamily.normalizedAction, fam.map_relativeParabolicSplitPoint,
    Complex.real_smul, sqrt_relativeSplitCoordinateDensity]

/-- An affine path of coroot coordinates gives a split height line with the image
direction, including when some coordinates coincide or are constant. -/
theorem heightSection_corootLine {V : Submodule ℂ (A → ℂ)} {ψ : A → ℂ} (b v : X)
    (h : ∀ t : ℝ, heightSection fam J hK ψ (corootHeight fam J (b + t • v)) ∈ V) :
    IsSplitHeightLine fam J ψ (corootHeight fam J v) (fun t => ⟨_, h t⟩) := by
  have h' : ∀ t : ℝ, heightSection fam J hK ψ (corootHeight fam J b + t • corootHeight fam J v) ∈ V :=
    fun t => by simpa only [map_add, map_smul] using h t
  have hu := heightSection_line fam J hK _ _ h'
  convert hu using 1
  funext t
  apply Subtype.ext
  simp only [map_add, map_smul]

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
