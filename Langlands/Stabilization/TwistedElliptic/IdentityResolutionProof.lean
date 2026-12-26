import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawaSteps
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupPreimageCentralizerProof
import Langlands.GroupScheme.SubgroupIntersectionKernelComparison
import Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModelReduction
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.Torus.HeightExistence

/-! # A torus resolution of the identity of a connected reductive group -/

noncomputable section

open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.AlgebraicFundamentalGroup

universe u

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- For the identity morphism the subgroup `S` is the entire chosen maximal torus. -/
private theorem toralCentralizer_id_eq (hG : IsConnectedReductive G) (a : Choice F G) :
    toralCentralizer (𝟙 G) (a.scInclusion ≫ a.covering ≫ a.derivedInclusion) =
      SubgroupFunctor.range a.inclusion := by
  have ht := torusCentralizer_scInclusion_eq hG a
  rw [torusCentralizer_eq_centralizer_range,
    maximalTorusCentralizer F G hG _ a.inclusion a.isMaximal] at ht
  unfold toralCentralizer
  rw [Category.comp_id, ht]
  apply SubgroupFunctor.ext
  intro U
  apply Subgroup.ext
  intro x
  exact ⟨fun hx => hx.2, fun hx => ⟨⟨x, Category.comp_id x⟩, hx⟩⟩

/-- The map to the trivial torus represents the quotient by the whole torus. -/
private theorem quotient_by_whole_torus {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (hT : IsTorus T.toGrp) :
    RelativeRoot.IsFppfQuotient ((SubgroupFunctor.range i).comap i)
      (0 : T.toGrp ⟶ (trivialCommGroupScheme _).toGrp) := by
  let v : T.toGrp ⟶ (trivialCommGroupScheme _).toGrp := 0
  have hs : Smooth T.X.hom := hT.smooth
  have hf : Flat T.X.hom := by infer_instance
  have hp : LocallyOfFinitePresentation T.X.hom := by infer_instance
  have hsurj : Surjective T.X.hom := by
    have h : η[T.X].left ≫ T.X.hom = 𝟙 _ := Over.w η[T.X]
    refine ⟨fun x => ⟨η[T.X].left x, ?_⟩⟩
    rw [← Scheme.Hom.comp_apply, h]
    rfl
  have hv : v.hom.hom.left = T.X.hom := by
    rw [← Category.comp_id v.hom.hom.left]
    exact Over.w v.hom.hom
  change RelativeRoot.IsFppfQuotient _ v
  unfold RelativeRoot.IsFppfQuotient
  rw [hv]
  refine ⟨hf, hsurj, hp, ?_⟩
  apply SubgroupFunctor.ext
  intro U
  apply Subgroup.ext
  intro x
  rw [mem_range_kernelι_iff]
  exact ⟨fun _ => ⟨x, rfl⟩, fun _ => toUnit_unique _ _⟩

/-- Use the same derived cover on the two sides, transported to the identity
component on the source side. The two covering tori are identical. -/
theorem identityResolution : IdentityResolutionStatement.{u} := by
  intro F _ _ G hG
  have := hG.smooth
  have := hG.isAffineHom
  have := hG.connectedSpace
  obtain ⟨a⟩ := nonempty_choice F G hG
  let j : G ⟶ G := 𝟙 G
  have : IsOpenImmersion j.hom.hom.left :=
    inferInstanceAs (IsOpenImmersion (𝟙 G.X.left))
  have : IsClosedImmersion j.hom.hom.left :=
    inferInstanceAs (IsClosedImmersion (𝟙 G.X.left))
  let e := IdentityComponent.isoOfIsOpenImmersion G j
  have he : e.hom ≫ identityComponentι G = 𝟙 G :=
    IdentityComponent.isoOfIsOpenImmersion_hom_identityComponentι G j
  have hS : toralCentralizer (𝟙 G) (a.scInclusion ≫ a.covering ≫
      (a.derivedInclusion ≫ e.hom) ≫ identityComponentι G) =
        SubgroupFunctor.range a.inclusion := by
    rw [Category.assoc, he, Category.comp_id]
    exact toralCentralizer_id_eq hG a
  refine ⟨{
    closed := by change IsClosedImmersion (𝟙 G.X.left); infer_instance
    DI := a.derived
    CI := a.cover
    DG := a.derived
    CG := a.cover
    dI := a.derivedInclusion ≫ e.hom
    πI := a.covering
    dG := a.derivedInclusion
    πG := a.covering
    coverI := ⟨hG.of_iso e.symm, a.isCover.isDerivedSubgroup.comp_iso_via_comap e,
      a.isCover.isSimplyConnectedCover⟩
    coverG := a.isCover
    lift := 𝟙 _
    square := by rw [Category.id_comp, Category.comp_id, Category.assoc, he, Category.comp_id]
    Ssc := a.scTorus
    s := a.scInclusion
    maxSsc := a.scInclusion_isMaximalTorus
    T := a.torus
    t := a.inclusion
    maxT := a.isMaximal
    contains := hS.le
    centralizes := by
      rw [hS, ← torusCentralizer_eq_centralizer_range,
        maximalTorusCentralizer F G hG _ a.inclusion a.isMaximal]
    Tsc := a.scTorus
    tsc := a.scInclusion
    maxTsc := a.scInclusion_isMaximalTorus
    preimage := range_subgroupIntersectionFst_eq_comap _ _
    f := 𝟙 _
    f_spec := by simp
    r := subgroupIntersectionSnd (a.covering ≫ a.derivedInclusion) a.inclusion
    r_spec := (subgroupIntersection_condition _ _).symm
    V := trivialCommGroupScheme _
    torusV := (isSplitTorus_trivial _).isTorus
    v := 0
    quotient := by rw [hS]; exact quotient_by_whole_torus _ a.isMaximal.1
    complex := fun _ _ => toUnit_unique _ _
  }⟩

end Langlands.Stabilization.TwistedElliptic
