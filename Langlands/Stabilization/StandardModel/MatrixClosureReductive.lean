import Langlands.Stabilization.StandardModel.MatrixTorusConjugacyProof
import Langlands.Stabilization.StandardModel.MatrixSchemeStatement
import Langlands.Stabilization.Elliptic.DualModel.Connected
import Langlands.Stabilization.Elliptic.DualModel.Zariski
import Langlands.GroupScheme.MatrixRepresentationPolynomialImage
import Langlands.GroupScheme.Reductive.AlgebraicallyClosedPseudoReductive
import Langlands.GroupScheme.Reductive.UnipotentRadicalMaximal
import Langlands.GroupScheme.Unipotent.RationalPointsProof

/-! # Reductivity of the closure scheme of a complex matrix group -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.FlagCore

namespace Langlands.Stabilization.StandardModel.MatrixClosure
open Endoscopy.Parameter Coefficient Elliptic.DualModelConstruction
local notation "RC" => CommRingCat.of ℂ
variable {n : ℕ} {G : GroupScheme (Spec RC)} {H : Subgroup (ComplexGL n)}

set_option backward.isDefEq.respectTransparency false

theorem algebraic_range (ρ : MatrixRepresentation G (Fin n)) (hρ : IsClosedSubgroup ρ) :
    Algebraic ρ.rationalMatrix.range := by
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  apply mem_of_forall_entryPolynomial
  obtain ⟨S,hS⟩ := ρ.affineMatrix_range_isPolynomiallyDefined ℂ
  refine ⟨S, fun g => ?_⟩
  rw [← hS]
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨baseAffineTestIso.inv ≫ x, ?_⟩
    rw [← rationalMatrix_baseAffineTestIso, Iso.hom_inv_id_assoc]
  · rintro ⟨x,rfl⟩
    exact ⟨baseAffineTestIso.hom ≫ x, rationalMatrix_baseAffineTestIso ρ x⟩

theorem neutral_range [Smooth G.X.hom] [IsAffineHom G.X.hom] [ConnectedSpace G.X.left]
    (ρ : MatrixRepresentation G (Fin n)) :
    neutral ρ.rationalMatrix.range = ρ.rationalMatrix.range := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : ConnectedSpace ρ.rationalMatrix.range := isConnected_iff_connectedSpace.mp
    (isConnected_range_rationalMatrix ρ)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · intro x hx
    refine ⟨⟨x,hx⟩,?_,rfl⟩
    change _ ∈ connectedComponent (1 : ρ.rationalMatrix.range)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial

theorem radical [IsAffineHom G.X.hom] (ρ : MatrixRepresentation G (Fin n))
    (hρ : IsClosedSubgroup ρ) (hr : ρ.rationalMatrix.range = H) (hH : Reductive H) :
    HasTrivialUnipotentRadical G := by
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  have : Mono ρ.hom.hom := Over.mono_of_mono_left _
  intro U j hj hs hc hU hn
  have : IsAffineHom U.X.hom := hj.isAffineHom
  have : IsReduced U.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ U.X.hom
  have : IsClosedImmersion j.hom.hom.left := hj
  have hcl : IsClosedSubgroup (ρ.restrict j) := by
    change IsClosedImmersion (j.hom.hom.left ≫ ρ.hom.hom.left)
    infer_instance
  have ht : (ρ.restrict j).rationalMatrix.range = ⊥ := by
    apply hH.2 _ _ (algebraic_range _ hcl) (neutral_range _)
    · intro g hg
      rw [← hr] at hg
      obtain ⟨x,rfl⟩ := hg
      rintro _ ⟨y,rfl⟩
      rw [MatrixRepresentation.rationalMatrix_restrict, ← map_inv, ← map_mul, ← map_mul]
      have hmem := hn base x (y ≫ j.hom.hom) trivial (SubgroupFunctor.mem_range.mpr ⟨y,rfl⟩)
      obtain ⟨z,hz⟩ := SubgroupFunctor.mem_range.mp hmem
      exact ⟨z, by rw [MatrixRepresentation.rationalMatrix_restrict, hz]⟩
    · rintro _ ⟨y,rfl⟩
      exact (perfectFieldUnipotentRationalPoints ℂ U).1 hU _ (ρ.restrict j) y
    · rintro _ ⟨y,rfl⟩
      rw [← hr, MatrixRepresentation.rationalMatrix_restrict]
      exact ⟨_,rfl⟩
  refine le_antisymm ?_ (fun T => show (⊥ : Subgroup (T ⟶ G.X)) ≤ _ from bot_le)
  let i : Grp.trivial (Over (Spec RC)) ⟶ G := 0
  rw [← UnipotentRadicalExistence.range_trivial_eq_bot G i]
  apply SubgroupFunctor.range_le_of_algClosed_points
    (UnipotentRadicalExistence.trivial_isCandidate G).isClosedSubgroup
  intro x hx
  obtain ⟨y,rfl⟩ := SubgroupFunctor.mem_range.mp hx
  have hy : (ρ.restrict j).rationalMatrix y ∈ (ρ.restrict j).rationalMatrix.range := ⟨y,rfl⟩
  rw [ht, Subgroup.mem_bot, MatrixRepresentation.rationalMatrix_restrict] at hy
  have hxe : y ≫ j.hom.hom = 1 := ρ.rationalMatrix_injective (by rw [hy,map_one])
  rw [hxe]
  exact Subgroup.one_mem _

abbrev rep (H : Subgroup (ComplexGL n)) : MatrixRepresentation (scheme H) (Fin n) := incl H

theorem rep_range (h : Algebraic H) : (rep H).rationalMatrix.range = H := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact pointMap_mem h x
  · exact fun _ hg => exists_pointMap_eq h hg

theorem reductive (hH : Reductive H) (hc : neutral H = H) :
    IsConnectedReductive (scheme H) := by
  have hconn : IsConnected (H : Set (ComplexGL n)) := by
    rw [← hc]
    refine ⟨⟨1, Subgroup.one_mem _⟩, ?_⟩
    change IsPreconnected (Subtype.val '' connectedComponent (1 : H))
    exact isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have : IsAffineHom (scheme H).X.hom := (isClosedSubgroup_incl H).isAffineHom
  exact IsPseudoReductive.isConnectedReductive_of_isAlgClosed
    ⟨inferInstance, inferInstance, connectedSpace_scheme hconn,
      radical (rep H) (isClosedSubgroup_incl H) (rep_range hH.1) hH⟩

end Langlands.Stabilization.StandardModel.MatrixClosure
