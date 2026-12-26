import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsBorel
import Langlands.Endoscopy.LocalDuality.MaximalTorusQuotientProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof

/-! # Coroots of an admissible torus lift to the simply connected cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.EndoscopicTorus

open GroupScheme GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Homomorphisms of group schemes are determined by their composites with a monomorphism. -/
theorem grp_cancel_mono {S : Scheme.{u}} {V W Z : GroupScheme S} (j : W ⟶ Z) [Mono j.hom.hom]
    (a b : V ⟶ W) (h : a ≫ j = b ≫ j) : a = b :=
  Grp.hom_ext _ _ ((cancel_mono j.hom.hom).mp
    (by rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, h]))

variable {F : Type u} [Field F] {L : QuasiSplitChart F} (T : EndoscopicTorus L)

/-- The maximal torus of the resolution with the derived cover of the group. -/
def choice : AlgebraicFundamentalGroup.Choice F L.group :=
  ⟨T.R.T, T.R.t, T.R.maxT, T.R.DG, T.R.CG, T.R.dG, T.R.πG, T.R.coverG⟩

/-- The map from the simply connected torus of the resolution to the preimage torus. -/
def toPreimage : T.R.Tsc.toGrp ⟶ T.choice.scTorus.toGrp :=
  pullback.lift T.R.tsc T.R.r T.R.r_spec.symm

theorem toPreimage_fst : T.toPreimage ≫ T.choice.scInclusion = T.R.tsc :=
  pullback.lift_fst _ _ _

theorem toPreimage_snd :
    T.toPreimage ≫ CommGroupScheme.groupHom T.choice.scToTorus = T.R.r :=
  pullback.lift_snd _ _ _

theorem range_scInclusion_le :
    SubgroupFunctor.range T.choice.scInclusion ≤ SubgroupFunctor.range T.R.tsc := by
  rw [T.R.preimage]
  intro U x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  change y ≫ T.choice.scInclusion.hom.hom ≫ (T.R.πG ≫ T.R.dG).hom.hom ∈
    (SubgroupFunctor.range T.R.t).carrier U
  have hc := subgroupIntersection_condition (T.choice.covering ≫ T.choice.derivedInclusion)
    T.choice.inclusion
  rw [← Grp.comp_hom_hom]
  change y ≫ (T.choice.scInclusion ≫ T.choice.covering ≫ T.choice.derivedInclusion).hom.hom ∈ _
  rw [hc, Grp.comp_hom_hom, ← Category.assoc]
  exact SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩

/-- The simply connected torus of the resolution is the preimage torus of the maximal torus. -/
def scIso : T.R.Tsc.toGrp ≅ T.choice.scTorus.toGrp := by
  have : IsClosedImmersion T.R.tsc.hom.hom.left := T.R.maxTsc.2.1
  have : Mono T.R.tsc.hom.hom := Over.mono_of_mono_left _
  have : IsClosedImmersion T.R.t.hom.hom.left := T.R.maxT.2.1
  have : Mono T.R.t.hom.hom := Over.mono_of_mono_left _
  let m := (exists_lift_of_range_le T.R.tsc _ T.range_scInclusion_le).choose
  have hm : m ≫ T.R.tsc = T.choice.scInclusion :=
    (exists_lift_of_range_le T.R.tsc _ T.range_scInclusion_le).choose_spec
  exact
    { hom := T.toPreimage
      inv := m
      hom_inv_id := grp_cancel_mono T.R.tsc _ _ (by
        rw [Category.assoc, hm, T.toPreimage_fst, Category.id_comp])
      inv_hom_id := by
        apply pullback.hom_ext
        · change (m ≫ T.toPreimage) ≫ T.choice.scInclusion = 𝟙 _ ≫ T.choice.scInclusion
          rw [Category.assoc, T.toPreimage_fst, hm, Category.id_comp]
        · change (m ≫ T.toPreimage) ≫ CommGroupScheme.groupHom T.choice.scToTorus =
            𝟙 _ ≫ CommGroupScheme.groupHom T.choice.scToTorus
          rw [Category.assoc, T.toPreimage_snd, Category.id_comp]
          apply grp_cancel_mono T.R.t
          rw [Category.assoc, T.R.r_spec, ← Category.assoc, hm]
          exact subgroupIntersection_condition _ _ }

theorem scIso_hom_snd :
    T.scIso.hom ≫ CommGroupScheme.groupHom T.choice.scToTorus = T.R.r :=
  T.toPreimage_snd

/-- The simply connected torus of the resolution and the preimage torus, as commutative group
schemes. -/
def scIsoC : T.R.Tsc ≅ T.choice.scTorus := CommGroupScheme.isoOfGroupIso T.scIso

theorem scIsoC_hom_scToTorus : T.scIsoC.hom ≫ T.choice.scToTorus = Additive.ofMul T.R.r :=
  congrArg Additive.ofMul T.scIso_hom_snd

theorem scIsoC_inv_r : T.scIsoC.inv ≫ Additive.ofMul T.R.r = T.choice.scToTorus := by
  rw [← T.scIsoC_hom_scToTorus, Iso.inv_hom_id_assoc]

/-- Composition with the map `T_sc → T` is injective on geometric cocharacters. -/
theorem r_injective : Function.Injective fun y : Adelic.X T.R.Tsc => y ≫ geomTorusMap T.R.r := by
  intro y y' h
  have key : ∀ z : Adelic.X T.R.Tsc, z ≫ geomTorusMap T.R.r =
      T.choice.corootMap (AlgebraicClosure F)
        (z ≫ (CommGroupScheme.baseChange (toAlgebraicClosure F)).map T.scIsoC.hom) := by
    intro z
    change z ≫ (CommGroupScheme.baseChange (toAlgebraicClosure F)).map (Additive.ofMul T.R.r) =
      (z ≫ (CommGroupScheme.baseChange (toAlgebraicClosure F)).map T.scIsoC.hom) ≫
        (CommGroupScheme.baseChange (toAlgebraicClosure F)).map T.choice.scToTorus
    rw [Category.assoc, ← Functor.map_comp, T.scIsoC_hom_scToTorus]
  have h' := (T.choice.corootMap_injective (AlgebraicClosure F)) ((key y).symm.trans
    (h.trans (key y')))
  have h'' := congrArg (fun z => z ≫
    (CommGroupScheme.baseChange (toAlgebraicClosure F)).map T.scIsoC.inv) h'
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id] at h''
  rwa [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id] at h''

/-- Every coroot of the geometric root datum lifts to the simply connected torus. -/
theorem exists_coroot_lift [CharZero F] {J : Type u}
    {P : RootDatum J (Ch T.R.T) (Adelic.X T.R.T)}
    (hP : letI := isAffineHom_overClosure (L := L)
      IsRootDatumOf (T := geometric T.R.T)
        ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.t) P) (a : J) :
    ∃ y : Adelic.X T.R.Tsc, y ≫ geomTorusMap T.R.r = P.coroot a := by
  have hspan := AlgebraicFundamentalGroup.Choice.corootImage_eq_corootSpan
    (K := AlgebraicClosure F) L.quasiSplit.isConnectedReductive T.choice (P := P) hP
  have hmem : P.coroot a ∈ T.choice.corootImage (AlgebraicClosure F) := by
    rw [hspan]
    exact Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨ν, hν⟩ := hmem
  refine ⟨ν ≫ (CommGroupScheme.baseChange (toAlgebraicClosure F)).map T.scIsoC.inv, ?_⟩
  rw [← hν]
  change (ν ≫ (CommGroupScheme.baseChange (toAlgebraicClosure F)).map T.scIsoC.inv) ≫
      (CommGroupScheme.baseChange (toAlgebraicClosure F)).map (Additive.ofMul T.R.r) =
    ν ≫ (CommGroupScheme.baseChange (toAlgebraicClosure F)).map T.choice.scToTorus
  rw [Category.assoc, ← Functor.map_comp, T.scIsoC_inv_r]

end Langlands.Stabilization.TwistedElliptic.EndoscopicTorus
