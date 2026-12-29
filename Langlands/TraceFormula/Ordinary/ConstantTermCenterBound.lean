import Langlands.TraceFormula.Ordinary.ParabolicCenterBound
import Langlands.TraceFormula.Ordinary.ConstantTermDimension
import Langlands.Global.AdelicParabolicConstantTermAutomorphy

/-! Uniform bounds for split translations of constant terms of center eigenfunctions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.Ordinary

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom} {hc : AdelicDifferentialCommutator F G hs}
  (fam : StandardParabolicFamily F G)

local notation "H" => AdelicGroupPoints F G
local notation "Idx" => Langlands.Global.StandardIndex F G fam.i fam.ν

variable (hs hc) in
/-- A rationally invariant adelically smooth function with a common center
eigenvalue on all infinite slices for each central element. -/
def IsSmoothRationalEigenfunction (φ : H → ℂ) : Prop :=
  IsAdelicSmoothFunction F G φ ∧
    IsLeftInvariantUnder F G (AdelicGroupPoints.rationalSubgroup F G) φ ∧
    IsCenterEigenfunction hs hc φ

/-- A constant term has the same central eigenvalue on every infinite slice. -/
theorem IsCenterEigenfunction.constantTerm {φ : H → ℂ} (he : IsCenterEigenfunction hs hc φ)
    (hsm : IsAdelicSmoothFunction F G φ)
    (hi : IsLeftInvariantUnder F G (AdelicGroupPoints.rationalSubgroup F G) φ) (J : Idx) :
    IsCenterEigenfunction hs hc (fam.constantTerm J φ) := by
  intro z
  obtain ⟨c, hz⟩ := he z
  obtain ⟨L, hL, hfix⟩ := hsm.2.2
  have hreg : IsUnipotentAverageRegular (fam.iU J ≫ fam.p J) L φ :=
    ⟨hsm.1, hsm.2.1, fun x hx => hi x (rationalImage_le_rationalSubgroup _ hx), hfix⟩
  have hU := (fam.isUnipotentRadical J).1
  refine ⟨c, fun k hk => ?_⟩
  have h := hreg.centerAction_subgroupConstantTerm_eq_zero hs hc hU.smooth hU.connectedSpace
    hU.isUnipotent hL (z - c • 1) (fun a ha => by
      rw [map_sub, map_smul, map_one, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, hz a ha, sub_self]) k hk
  rwa [map_sub, map_smul, map_one, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, sub_eq_zero] at h

variable (hs hc) in
/-- One bound works simultaneously for every proper standard constant term
of every smooth rationally invariant center eigenfunction. -/
theorem exists_constantTermDimensionBound_of_center :
    ∃ b : ℕ, ∀ φ : H → ℂ, IsSmoothRationalEigenfunction hs hc φ →
      ConstantTermDimensionBound fam b φ := by
  choose n hn using exists_splitOrbitBound_of_center hs hc fam
  let : Finite Idx := fam.finite_standardIndex
  let : Fintype Idx := Fintype.ofFinite _
  refine ⟨Finset.univ.sup n, fun φ ⟨hsm, hi, he⟩ J _ => ?_⟩
  have hU := fam.isUnipotentRadical J
  obtain ⟨L, hL, hfix⟩ := hsm.2.2
  have hreg : IsUnipotentAverageRegular (fam.iU J ≫ fam.p J) L φ :=
    ⟨hsm.1, hsm.2.1, fun x hx => hi x (rationalImage_le_rationalSubgroup _ hx), hfix⟩
  have hrad := (inducingConstantTermCovariance (fam.p J) (fam.iU J) hU φ hsm.1
    (fun x hx => hi x (rationalImage_le_rationalSubgroup _ hx))).2.2
  have h := hn J (fam.constantTerm J φ)
    (hreg.subgroupConstantTerm_slice_mem hs hU.1.smooth hU.1.connectedSpace hU.1.isUnipotent hL)
    (fun u => hrad _ ⟨u, rfl⟩) (he.constantTerm fam hsm hi J)
  exact ⟨h.1, h.2.trans (Finset.le_sup (f := n) (Finset.mem_univ J))⟩

end Langlands.TraceFormula.Ordinary
