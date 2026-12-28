import Langlands.TraceFormula.Ordinary.LeviCenterValues
import Langlands.TraceFormula.Ordinary.SplitOrbitDimension
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Global.AdelicAutomorphicExponentDecompositionReduction

/-! A uniform bound on split orbits of radical-invariant center eigenfunctions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500

open CategoryTheory AlgebraicGeometry NumberField
open scoped Classical CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.Ordinary

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)

local notation "H" => AdelicGroupPoints F G
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "SG" => InfinitePlotSmoothFunctions F G
local notation "DG" => plotSmoothCenterAction F G hs hc

/-- Each central operator acts on every smooth infinite slice by a single
scalar independent of the finite coordinate. -/
def IsCenterEigenfunction (ψ : H → ℂ) : Prop :=
  ∀ z : AdelicEnvelopingCenter F G hs, ∃ c : ℂ,
    ∀ b (h : functionInfiniteSlice F G ψ b ∈ SG), DG z ⟨_, h⟩ = c • ⟨_, h⟩

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : Langlands.Global.StandardIndex F G fam.i fam.ν)

local notation "M" => fam.M J
local notation "U" => fam.U J
local notation "M∞" => InfiniteAdelicGroupPoints F M
local notation "U∞" => InfiniteAdelicGroupPoints F U
local notation "R∞" => CommAlgCat.of F (InfiniteAdeleRing F)
local notation "jU" => fam.iU J ≫ fam.p J
local notation "jM" => fam.l J ≫ fam.p J

/-- The dimension bound depends on the parabolic and is uniform in the
infinitesimal character of the function. -/
theorem exists_splitOrbitBound_of_center :
    ∃ b : ℕ, ∀ ψ : H → ℂ, (∀ k, functionInfiniteSlice F G ψ k ∈ SG) →
      (∀ (u : AdelicGroupPoints F U) (x : H), ψ (map F U G jU u * x) = ψ x) →
      IsCenterEigenfunction hs hc ψ → SplitOrbitBound fam J b ψ := by
  let hsM := fam.leviSmooth J
  let hcM := adelicDifferentialCommutator_of_smooth F M hsM
  let DM := plotSmoothCenterAction F M hsM hcM
  have hJ := fam.isCompatible J
  obtain ⟨p, hfin, hres⟩ := parabolicLeviCenterRestriction F G (fam.P J) M U (fam.p J)
    (fam.iU J) (fam.l J) fam.connectedReductive hJ.parabolic (fam.isUnipotentRadical J)
    hJ.levi (fam.isIso_subgroupMultiplication_levi_radical J) hs hsM hc hcM (1 : G∞)
  obtain ⟨b, hb⟩ := exists_range_bound_of_finite (V := H → ℂ) p hfin
  refine ⟨b, fun ψ hsm hinv heig => ?_⟩
  let R := G.plotSmoothRightAction R∞ (B := mixedEmbedding.mixedSpace F)
    (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom
  let w (x : H) : SG := ⟨functionInfiniteSlice F G ψ (finite F G x), hsm _⟩
  let f (x : H) := R (infinite F G x) (w x)
  have hf (x : H) (a : G∞) : (f x).val a = ψ (ofInfinite F G a * x) := by
    change ψ (pair F G (a * infinite F G x) (finite F G x)) = _
    rw [ofInfinite_eq_pair, ← one_mul (finite F G x), ← pair_mul, pair_projections]
  have hu (x : H) (u : U∞) (a : G∞) :
      (f x).val ((U).affinePointsTarget jU R∞ u * a) = (f x).val a := by
    rw [hf, hf, map_mul, ← map_ofInfinite, mul_assoc, hinv]
  let res := infiniteLeviRestriction (q := fam.p J) (fam.l J) (1 : G∞)
  let v (x : H) := res (f x)
  let Ψ := leviCenterValues hsM hcM v
  have hscalar : ScalarRestriction p Ψ := by
    intro z
    obtain ⟨c, hz⟩ := heig z
    refine ⟨c, fun y => ?_⟩
    funext x
    have hx : DG z (f x) = c • f x := by
      unfold f
      rw [← plotSmoothCenterAction_rightTranslation F G hs hc fam.connectedReductive]
      rw [show DG z (w x) = c • w x from hz _ (hsm _), map_smul]
    have hv : DM (p z) (v x) = c • v x := by
      change DM (p z) (res (f x)) = _
      rw [← hres (f x) (hu x), hx, map_smul]
    change (DM (p z * y) (v x)).val 1 = c • (DM y (v x)).val 1
    rw [mul_comm, map_mul, Module.End.mul_apply, hv, map_smul]
    rfl
  obtain ⟨hfd, hdim⟩ := hb Ψ hscalar
  let j (m : M∞) (x : H) := map F M G jM (ofInfinite F M m) * x
  have hj (x : H) : j 1 x = x := by simp only [j, map_one, one_mul]
  have hv (x : H) (m : M∞) : (v x).val m = ψ (j m x) := by
    change (f x).val ((M).affinePointsTarget jM R∞ m * 1) = _
    rw [mul_one, hf, ← map_ofInfinite]
  have hcov (m : M∞) (x : H) (n : M∞) : (v (j m x)).val n = (v x).val (n * m) := by
    rw [hv, hv]
    simp only [j, map_mul, mul_assoc]
  have hsub : fam.splitComponentOrbitSpan J ψ ≤ LinearMap.range Ψ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, u, hu', rfl⟩, rfl⟩
    obtain ⟨m, hm, hmem⟩ := exists_positive_evaluation_mem_range hsM hcM
      hJ.levi.isConnectedReductive v j hj hcov hJ.splitComponent ⟨u, hu'⟩
    obtain ⟨z, hz⟩ := hmem
    refine ⟨z, hz.trans ?_⟩
    symm
    funext x
    change ψ (map F (fam.P J) G (fam.p J)
      (map F (fam.A J).toGrp (fam.P J) (fam.a J ≫ fam.l J) u) * x) = (v x).val m
    rw [hv]
    unfold j
    rw [hm, positivePointMap_apply, ← map_comp_apply_of_hom, ← map_comp_apply_of_hom,
      Category.assoc]
  exact ⟨FiniteDimensional.of_injective _ (Submodule.inclusion_injective hsub),
    (Submodule.finrank_mono hsub).trans hdim⟩

end Langlands.TraceFormula.Ordinary
