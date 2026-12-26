import Langlands.Stabilization.TwistedElliptic.TorusResolutionSteps
import Langlands.GroupScheme.SimplyConnected.DerivedCoverMaximalTorusPreimageProof
import Langlands.GroupScheme.SimplyConnected.DerivedCoverMaximalTorusPreimageReduction
import Langlands.GroupScheme.Torus.SelfCentralizingPullback
import Langlands.GroupScheme.Torus.MaximalSelfCentralizing
import Langlands.GroupScheme.Torus.MaximalAmbient
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerReduction
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Derived.MaximalSplitTorusProof
import Langlands.GroupScheme.CentralIsogeny.TorusCentralizerReflection
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Rational.TorusSplitPartTransfer
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Torus.RelativeReductive

/-! # The inverse image of a maximal torus in a simply connected derived cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- The range of the first projection of a subgroup intersection is the inverse
image of the range of the second map. -/
theorem range_subgroupIntersectionFst_eq_comap {S : Scheme.{u}} {P R G : GroupScheme S}
    (p : P ⟶ G) (r : R ⟶ G) :
    SubgroupFunctor.range (subgroupIntersectionFst p r) = (SubgroupFunctor.range r).comap p := by
  apply SubgroupFunctor.ext
  intro U
  apply Subgroup.ext
  intro x
  rw [SubgroupFunctor.mem_comap]
  have hpb := subgroupIntersection_isPullback p r
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    refine SubgroupFunctor.mem_range.mpr ⟨y ≫ (subgroupIntersectionSnd p r).hom.hom, ?_⟩
    rw [Category.assoc, Category.assoc, ← hpb.w]
  · intro hx
    obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp hx
    exact SubgroupFunctor.mem_range.mpr ⟨hpb.lift x z hz.symm, hpb.lift_fst _ _ _⟩

/-- Precomposing with an isomorphism does not change the range. -/
theorem range_iso_comp {S : Scheme.{u}} {P P' G : GroupScheme S} (e : P' ≅ P) (f : P ⟶ G) :
    SubgroupFunctor.range (e.hom ≫ f) = SubgroupFunctor.range f := by
  apply SubgroupFunctor.ext
  intro U
  apply Subgroup.ext
  intro x
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact SubgroupFunctor.mem_range.mpr ⟨y ≫ e.hom.hom.hom, by
      rw [Category.assoc, ← Grp.comp_hom_hom]⟩
  · intro hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    refine SubgroupFunctor.mem_range.mpr ⟨y ≫ e.inv.hom.hom, ?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom, ← Category.assoc e.inv, e.inv_hom_id,
      Category.id_comp]

set_option maxHeartbeats 1000000 in
/-- The inverse image of a maximal torus of a connected reductive group in the
simply connected cover of its derived group is represented by a maximal torus of
the cover. -/
theorem derivedCoverMaximalTorusComap : DerivedCoverMaximalTorusComapStatement.{u} := by
  intro k _ G D C d π h T t ht
  have hP : IsTorus (subgroupIntersection (π ≫ d) t) :=
    derivedCoverMaximalTorusPreimage k G D C T d π t h ht
  let P : CommGroupScheme (Spec (CommRingCat.of k)) :=
    { toGrp := subgroupIntersection (π ≫ d) t
      comm := hP.isCommMonObj }
  let tsc : P.toGrp ⟶ C := subgroupIntersectionFst (π ≫ d) t
  have hclosed : IsClosedSubgroup tsc := isClosedSubgroup_subgroupIntersectionFst (π ≫ d) ht.2.1
  have hrange : SubgroupFunctor.range tsc = (SubgroupFunctor.range t).comap (π ≫ d) :=
    range_subgroupIntersectionFst_eq_comap (π ≫ d) t
  refine ⟨P, tsc, ?_, hrange⟩
  apply isMaximalTorus_of_torusCentralizer_eq hP hclosed
  -- pass to an algebraic closure
  let K := AlgebraicClosure k
  let b := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let B := GroupScheme.baseChange b
  let T' := (CommGroupScheme.baseChange b).obj T
  obtain ⟨A, j, f, hA, hj, hjself, hcomm⟩ :=
    exists_selfCentralizing_sourceTorus_after_fieldExtension (K := K)
      maximalTorusCentralizer derivedMaximalSplitTorus h ht
  have hπ : IsCentralIsogeny (B.map π) := h.isSimplyConnectedCover.isCentralIsogeny.baseChange b
  have : IsClosedImmersion (B.map d).hom.hom.left := (h.isDerivedSubgroup.1.baseChange b)
  have : Mono (B.map d).hom.hom := Over.mono_of_mono_left _
  have hcent := range_subgroupIntersectionFst_le_torusCentralizer_of_reflection
    (T := T') (B.map π) (B.map d) (B.map t) j f hcomm (hπ.torusCentralizer_comap hA j)
  have hfst : SubgroupFunctor.range (subgroupIntersectionFst (B.map π ≫ B.map d) (B.map t)) =
      SubgroupFunctor.range j :=
    range_subgroupIntersectionFst_eq_of_selfCentralizing (T := T') _ _ j f hcomm hjself hcent
  -- compare with the base change of `tsc`
  let e := subgroupIntersectionBaseChangeIso b (π ≫ d) t
  have he : e.hom ≫ subgroupIntersectionFst (B.map (π ≫ d)) (B.map t) = B.map tsc := by
    change (PreservesPullback.iso (GroupScheme.baseChange b) (π ≫ d) t).hom ≫
        pullback.fst _ _ = B.map (pullback.fst (π ≫ d) t)
    exact PreservesPullback.iso_hom_fst _ _ _
  have hBrange : SubgroupFunctor.range (B.map tsc) = SubgroupFunctor.range j := by
    rw [← he, range_iso_comp, Functor.map_comp]
    exact hfst
  have hBclosed : IsClosedSubgroup (B.map tsc) := hclosed.baseChange b
  have : IsClosedImmersion (B.map tsc).hom.hom.left := hBclosed
  have : Mono (B.map tsc).hom.hom := Over.mono_of_mono_left _
  have hBrep : (SubgroupFunctor.range (B.map tsc)).IsRepresentedBy (B.map tsc) :=
    ⟨inferInstance, rfl⟩
  let g := hBrep.liftOfLE j hBrange.ge
  have hg : g ≫ B.map tsc = j := SubgroupFunctor.IsRepresentedBy.liftOfLE_comp _ _ _
  let P' := (CommGroupScheme.baseChange b).obj P
  have hself : torusCentralizer (T := P') (B.map tsc) = SubgroupFunctor.range (B.map tsc) := by
    apply le_antisymm
    · calc torusCentralizer (T := P') (B.map tsc)
          ≤ torusCentralizer j := torusCentralizer_le_of_factor (A := P') (B := A) _ _ g hg
        _ = SubgroupFunctor.range j := hjself
        _ = SubgroupFunctor.range (B.map tsc) := hBrange.symm
    · exact range_le_torusCentralizer (T := P') (B.map tsc)
  exact torusCentralizer_eq_range_of_baseChange K hP.isRelativeTorus.isAffineHom tsc hclosed hself

end Langlands.Stabilization.TwistedElliptic
