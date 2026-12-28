import Langlands.Stabilization.TwistedElliptic.FixedTorusGeneration
import Langlands.Stabilization.TwistedElliptic.StableTorusIntersection
import Langlands.Stabilization.TwistedElliptic.AlignmentConstruction
import Langlands.Stabilization.TwistedElliptic.CentralEnlargement
import Langlands.Stabilization.TwistedElliptic.DerivedCoverMaximalTorusComapProof
import Langlands.Stabilization.TwistedElliptic.EllipticTransport
import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsNorm

/-! # Alignment from generation of the fixed torus modulo the center -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 Endoscopy.SimultaneousTransfer Centralizer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}

namespace EndoscopicTorus

variable (T : EndoscopicTorus L) {q : Geom L.group} (M : StableModel L q)

omit [NumberField F] in
/-- The fixed torus in the simply connected group maps into the fixed subgroup. -/
theorem fixedCover_le : SubgroupFunctor.range (T.j ≫ T.R.r ≫ T.R.t) ≤ SubgroupFunctor.range T.i := by
  intro U x hx
  obtain ⟨w, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  rw [T.fixed]
  refine ⟨SubgroupFunctor.mem_range.mpr ⟨w ≫ (T.j ≫ T.R.r).hom.hom, ?_⟩, ?_⟩
  · simp only [Grp.comp_hom_hom, Category.assoc]
  · rw [Category.assoc, ← Grp.comp_hom_hom, Category.assoc, Category.assoc, ← T.restricts,
      ← Category.assoc T.R.r, T.r_twist, Category.assoc T.twistSc.hom,
      ← Category.assoc T.j, T.j_twist]

/-- To contain the fixed group, a closed subgroup need only contain the twisted
center and the image of the fixed cover torus. -/
theorem fixed_le_of_generation (hgen : FixedTorusGenerationStatement.{u})
    {H : GroupScheme (Spec (CommRingCat.of F))} (i : H ⟶ L.group) (hi : IsClosedSubgroup i)
    (hz : twistedCenter L.twist ≤ SubgroupFunctor.range i)
    (hu : SubgroupFunctor.range (T.j ≫ T.R.r ≫ T.R.t) ≤ SubgroupFunctor.range i) :
    SubgroupFunctor.range T.i ≤ SubgroupFunctor.range i := by
  have := L.quasiSplit.isConnectedReductive.isAffineHom
  apply range_le_of_algebraicClosurePoints T.i i hi
  intro z
  obtain ⟨x, hx⟩ := EllipticTransport.exists_pt z
  obtain ⟨y, hy⟩ := hgen T x
  let U := (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (AlgebraicClosure F)))
  let a := onPoints T.i x
  let b := onPoints (T.j ≫ T.R.r ≫ T.R.t) y
  have ha : a ∈ (SubgroupFunctor.range T.i).carrier U := SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩
  have hb : b ∈ (SubgroupFunctor.range (T.j ≫ T.R.r ≫ T.R.t)).carrier U :=
    SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
  have hab : a * b⁻¹ ∈ (twistedCenter L.twist).carrier U := by
    refine ⟨hy, ?_⟩
    exact ((T.fixed U _).mp (mul_mem ha (inv_mem (T.fixedCover_le U hb)))).2
  have hm := mul_mem (hz U hab) (hu U hb)
  rw [inv_mul_cancel_right] at hm
  obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp hm
  obtain ⟨w', hw'⟩ := EllipticTransport.exists_pt' w
  refine SubgroupFunctor.mem_range.mpr ⟨w', ?_⟩
  apply Over.OverMorphism.ext
  have hw2 := congrArg CommaMorphism.left hw
  simp only [a, onPoints, affinePointsTarget_apply, Over.comp_left] at hw2
  simp only [Over.comp_left, hw', hw2, hx]

/-- A connected group mapping into the fixed torus maps into the connected
stable centralizer at every point of the ambient torus. -/
theorem connected_le_neutral (hq : q ∈ T.incl.range)
    {B : CommGroupScheme (Spec (CommRingCat.of F))} (b : B.toGrp ⟶ L.group) (hb : IsTorus B.toGrp)
    (hi : SubgroupFunctor.range b ≤ SubgroupFunctor.range T.i) :
    SubgroupFunctor.range b ≤ SubgroupFunctor.range (identityComponentι M.I ≫ M.i) := by
  let c := toAlgebraicClosure F
  let C := full L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q)
  let f := (GroupScheme.baseChange c).map b
  have hf : SubgroupFunctor.range f ≤ SubgroupFunctor.range C.hom := by
    have h := SubgroupFunctor.baseChange_mono c hi
    rw [T.fixed_range, SubgroupFunctor.inf_baseChange, SubgroupFunctor.range_baseChange,
      SubgroupFunctor.range_baseChange, FiniteOrderFixedComponent.endomorphismFixedSubgroup_baseChange] at h
    rw [C.represents.2]
    intro U x hx
    exact (T.mem_fixed_iff_of_torus hq (h U hx).1).mp (h U hx).2
  let g := C.represents.liftOfLE f (by rw [← C.represents.2]; exact hf)
  have hg : g ≫ C.hom = f := C.represents.liftOfLE_comp _ _
  have : ConnectedSpace (overClosure B.toGrp).X.left :=
    (hb.baseChange (K := AlgebraicClosure F)).connectedSpace
  have hle : SubgroupFunctor.range f ≤
      SubgroupFunctor.range (identityComponentι C.group ≫ C.hom) := by
    exact SubgroupFunctor.range_le_of_factor (IdentityComponent.factor _ g)
      (by rw [← Category.assoc, IdentityComponent.factor_identityComponentι, hg])
  have : Mono (identityComponentι M.I ≫ M.i).hom.hom :=
    ((IdentityComponent.isClosedSubgroup_identityComponentι M.I).comp M.closed).mono_overHom
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc (k := F) (K := AlgebraicClosure F)
  apply SubgroupFunctor.le_range_of_baseChange_le c _
  rw [SubgroupFunctor.range_baseChange, SubgroupFunctor.range_baseChange]
  change SubgroupFunctor.range f ≤ SubgroupFunctor.range
    ((GroupScheme.baseChange (toAlgebraicClosure F)).map (identityComponentι M.I ≫ M.i))
  rw [← M.identityGeometricIso_hom_comp, SubgroupFunctor.range_iso_comp]
  exact hle.trans (range_identityComponent_full_le _ _ _)

/-- Any torus containing the image of the fixed cover torus centralizes the
whole fixed group and so lies in the prescribed ambient torus. -/
theorem torus_le_of_generation (hgen : FixedTorusGenerationStatement.{u})
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (s : S.toGrp ⟶ L.group) (hS : IsTorus S.toGrp)
    (hu : SubgroupFunctor.range (T.j ≫ T.R.r ≫ T.R.t) ≤ SubgroupFunctor.range s) :
    SubgroupFunctor.range s ≤ SubgroupFunctor.range T.R.t := by
  have := L.quasiSplit.isConnectedReductive.isAffineHom
  obtain ⟨C, c, hc, hc'⟩ := fieldCentralizerRepresentability F S L.group
    hS.isConnectedReductive_of_fieldSplitting.isAffineHom s
  have hfix : SubgroupFunctor.range T.i ≤ torusCentralizer s := by
    rw [← hc.2]
    apply T.fixed_le_of_generation hgen c hc'
    · rw [hc.2]
      intro U x hx V p t
      exact mem_center.mp hx.1 V p _
    · rw [hc.2]
      intro U x hx V p t
      obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp ((SubgroupFunctor.range s).comp_mem p (hu U hx))
      rw [← hw]
      exact (Commute.all w t).map (IsMonHom.monoidHom s.hom.hom V)
  have he : SubgroupFunctor.range T.R.t = (SubgroupFunctor.range T.i).centralizer := by
    rw [← T.toral]
    exact T.R.centralizes
  rw [he]
  intro U x hx V p y hy
  obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp ((SubgroupFunctor.range s).comp_mem p hx)
  have h := (hfix V hy V (𝟙 _) w).symm
  rwa [Category.id_comp, hw] at h

/-- Extend the image of the fixed cover torus to a maximal torus in the
identity component of the stable centralizer. Its image stays inside `T`. -/
theorem exists_maximal_of_generation (hgen : FixedTorusGenerationStatement.{u})
    (hq : q ∈ T.incl.range) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (s : S.toGrp ⟶ identityComponent M.I),
      IsMaximalTorus s ∧ SubgroupFunctor.range (s ≫ identityComponentι M.I ≫ M.i) ≤
        SubgroupFunctor.range T.R.t := by
  have hi := T.connected_le_neutral M hq _ T.torusUsc T.fixedCover_le
  have hclosed := (IdentityComponent.isClosedSubgroup_identityComponentι M.I).comp M.closed
  let g := hclosed.isRepresentedBy_range.liftOfLE _ hi
  have hg : g ≫ identityComponentι M.I ≫ M.i = T.j ≫ T.R.r ≫ T.R.t :=
    hclosed.isRepresentedBy_range.liftOfLE_comp _ hi
  have := T.torusUsc.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : QuasiCompact g.hom.hom.left := HomImage.quasiCompact_hom _
  have hU : IsTorus (SchematicImage.image g) := IsTorus.isTorus_schematicImage T.torusUsc g
  let U : CommGroupScheme (Spec (CommRingCat.of F)) :=
    { toGrp := SchematicImage.image g, comm := hU.isCommMonObj }
  obtain ⟨S, s, hs, f, hf⟩ := exists_maximalTorus_extension_of_finiteType
    (identityComponent M.I) (T := U) (SchematicImage.inclusion g) hU
    (HomImage.isClosedSubgroup_inclusion g)
  refine ⟨S, s, hs, T.torus_le_of_generation hgen _ hs.1 ?_⟩
  exact SubgroupFunctor.range_le_of_factor (SchematicImage.projection g ≫ f)
    (by rw [Category.assoc, reassoc_of% hf, reassoc_of% (SchematicImage.projection_inclusion g), hg])

end EndoscopicTorus

set_option maxHeartbeats 1200000 in
/-- The stable model of a special datum has an aligned resolution at any
admissible torus containing its point, under fixed-torus generation. -/
theorem SpecialData.resolutionAlignment_of_generation (hgen : FixedTorusGenerationStatement.{u})
    (X : SpecialData D) (T : EndoscopicTorus L) (hq : X.point ∈ T.incl.range) :
    ∃ R : TorusResolution X.model.i, Nonempty (T.ResolutionAlignment R) := by
  have hi : SubgroupFunctor.range T.i ≤ SubgroupFunctor.range X.model.i := by
    apply T.fixed_le_of_generation hgen _ X.model.closed X.model.twistedCenter_le
    refine (T.connected_le_neutral X.model hq _ T.torusUsc T.fixedCover_le).trans ?_
    exact SubgroupFunctor.range_le_of_factor (identityComponentι X.model.I) rfl
  obtain ⟨S, s, hs, ht⟩ := T.exists_maximal_of_generation X.model hgen hq
  obtain ⟨A, a, ha, hpre⟩ := derivedCoverMaximalTorusComap F _ _ _ _ _ X.R.coverI S s hs
  refine X.resolutionAlignment_of_toralCentralizer T a ha (T.toralCentralizer_eq X.model X.P
    hq hi ha ?_)
  intro U x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  have hy : y ≫ a.hom.hom ∈ (SubgroupFunctor.range a).carrier U :=
    SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
  rw [hpre, SubgroupFunctor.mem_comap] at hy
  obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp hy
  apply ht
  refine SubgroupFunctor.mem_range.mpr ⟨z, ?_⟩
  rw [Grp.comp_hom_hom, ← Category.assoc, hz]
  simp only [Grp.comp_hom_hom, Category.assoc]

end Langlands.Stabilization.TwistedElliptic
