import Langlands.Stabilization.TwistedElliptic.TorusResolutionSteps
import Langlands.Stabilization.TwistedElliptic.TorusResolutionExact
import Langlands.GroupScheme.SimplyConnected.DerivedCoverProof
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion

/-! # Assembling the torus resolution from its inputs -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer Centralizer

universe u

variable {F : Type u} [Field F] {I G : GroupScheme (Spec (CommRingCat.of F))}

/-- The image of a commutative group lies in the centralizer of its image. -/
theorem range_comp_le_toralCentralizer (i : I ⟶ G)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (a : A.toGrp ⟶ I) :
    SubgroupFunctor.range (a ≫ i) ≤ toralCentralizer i a := by
  intro U x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  refine ⟨SubgroupFunctor.mem_range.mpr ⟨y ≫ a.hom.hom, ?_⟩, ?_⟩
  · rw [Grp.comp_hom_hom, Category.assoc]
  · intro V b z hz
    obtain ⟨w, rfl⟩ := SubgroupFunctor.mem_range.mp hz
    rw [← Category.assoc]
    exact (Commute.all (b ≫ y) w).map (IsMonHom.monoidHom (a ≫ i).hom.hom V)

/-- A closed subgroup functor contained in a closed subgroup restricts to a
closed subgroup functor of it. -/
theorem isClosedRepresentable_comap_of_le {T : GroupScheme (Spec (CommRingCat.of F))}
    {t : T ⟶ G} (ht : IsClosedSubgroup t) {N : SubgroupFunctor G}
    (hN : N.IsClosedRepresentable) (hle : N ≤ SubgroupFunctor.range t) :
    (N.comap t).IsClosedRepresentable := by
  obtain ⟨C, j, hj, hjc⟩ := hN
  have : IsClosedImmersion t.hom.hom.left := ht
  have : Mono t.hom.hom := Over.mono_of_mono_left _
  have htrep : (SubgroupFunctor.range t).IsRepresentedBy t := ⟨inferInstance, rfl⟩
  have hjle : SubgroupFunctor.range j ≤ SubgroupFunctor.range t := by
    rw [hj.2]
    exact hle
  let j' := htrep.liftOfLE j hjle
  have hj' : j' ≫ t = j := SubgroupFunctor.IsRepresentedBy.liftOfLE_comp _ _ _
  have : Mono j.hom.hom := hj.1
  have : Mono j'.hom.hom := by
    have : Mono (j'.hom.hom ≫ t.hom.hom) := by
      rw [← Grp.comp_hom_hom, hj']
      infer_instance
    exact mono_of_mono _ t.hom.hom
  refine ⟨C, j', ⟨inferInstance, ?_⟩, ?_⟩
  · apply SubgroupFunctor.ext
    intro U
    apply Subgroup.ext
    intro x
    rw [SubgroupFunctor.mem_comap, ← hj.2]
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
      refine SubgroupFunctor.mem_range.mpr ⟨y, ?_⟩
      rw [Category.assoc, ← Grp.comp_hom_hom, hj']
    · intro hx
      obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hx
      refine SubgroupFunctor.mem_range.mpr ⟨y, ?_⟩
      apply (cancel_mono t.hom.hom).mp
      rw [Category.assoc, ← Grp.comp_hom_hom, hj', hy]
  · have : IsClosedImmersion j.hom.hom.left := hjc
    have : IsClosedImmersion (j'.hom.hom.left ≫ t.hom.hom.left) := by
      rw [← Over.comp_left, ← Grp.comp_hom_hom, hj']
      infer_instance
    exact IsClosedImmersion.of_comp_isClosedImmersion j'.hom.hom.left t.hom.hom.left

/-- The five inputs of `TorusResolutionSteps` imply `TorusResolutionStatement`. -/
theorem torusResolution_of_steps : TorusResolutionReductionStatement.{u} := by
  intro hred htor hlift hcomap hquot F _ _ G hG θ p hqs
  refine ⟨?_, fun R => R.geometricExact⟩
  have hclosed : IsClosedSubgroup (stableι hG θ p) := (stableCentralizer hG θ p).1
  obtain ⟨DG, CG, dG, πG, coverG⟩ := simplyConnectedDerivedCoverExistence F G hG
  obtain ⟨DI, CI, dI, πI, coverI⟩ :=
    simplyConnectedDerivedCoverExistence F (identityComponent (stable hG θ p)) (hred hG θ p hqs)
  obtain ⟨lift, hl⟩ := hlift F _ G DI CI DG CG dI πI dG πG coverI coverG
    (identityComponentι (stable hG θ p) ≫ stableι hG θ p)
  have hCI := coverI.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : Smooth CI.X.hom := hCI.smooth
  have : IsAffineHom CI.X.hom := hCI.isAffineHom
  obtain ⟨Ssc, s, hs⟩ := maximalTorusExistence F CI
  obtain ⟨hSclosed, T, t, ht, hcont, hcent, hstab⟩ := htor hG θ p hqs DI CI dI πI coverI Ssc s hs
  obtain ⟨Tsc, tsc, htsc, hpre⟩ := hcomap F G DG CG dG πG coverG T t ht
  set a := s ≫ πI ≫ dI ≫ identityComponentι (stable hG θ p) with ha
  set S := toralCentralizer (stableι hG θ p) a with hS
  have : IsClosedImmersion t.hom.hom.left := ht.2.1
  have : Mono t.hom.hom := Over.mono_of_mono_left _
  have : IsClosedImmersion tsc.hom.hom.left := htsc.2.1
  have : Mono tsc.hom.hom := Over.mono_of_mono_left _
  have htrep : (SubgroupFunctor.range t).IsRepresentedBy t := ⟨inferInstance, rfl⟩
  have htscrep : (SubgroupFunctor.range tsc).IsRepresentedBy tsc := ⟨inferInstance, rfl⟩
  -- the image of `Ssc` in `G` lies in `S`, hence in `T`
  have himage : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ Ssc.toGrp.X),
      x ≫ (s ≫ lift ≫ πG ≫ dG).hom.hom ∈ S.carrier U := by
    intro U x
    have h1 : s ≫ lift ≫ πG ≫ dG = a ≫ stableι hG θ p := by
      rw [hl, ha]
      simp only [Category.assoc]
    rw [h1]
    exact range_comp_le_toralCentralizer _ a U (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩)
  -- `f`
  have hfle : SubgroupFunctor.range (s ≫ lift) ≤ SubgroupFunctor.range tsc := by
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [hpre, SubgroupFunctor.mem_comap]
    apply hcont
    have := himage U y
    simpa only [Grp.comp_hom_hom, Category.assoc] using this
  let f := htscrep.liftOfLE (s ≫ lift) hfle
  have hf : f ≫ tsc = s ≫ lift := SubgroupFunctor.IsRepresentedBy.liftOfLE_comp _ _ _
  -- `r`
  have hrle : SubgroupFunctor.range (tsc ≫ πG ≫ dG) ≤ SubgroupFunctor.range t := by
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hy : y ≫ tsc.hom.hom ∈ (SubgroupFunctor.range tsc).carrier U :=
      SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
    rw [hpre, SubgroupFunctor.mem_comap] at hy
    simpa only [Grp.comp_hom_hom, Category.assoc] using hy
  let r := htrep.liftOfLE (tsc ≫ πG ≫ dG) hrle
  have hr : r ≫ t = tsc ≫ πG ≫ dG := SubgroupFunctor.IsRepresentedBy.liftOfLE_comp _ _ _
  -- `V`
  obtain ⟨V, v, hV, hv⟩ := hquot F T ht.1 (S.comap t)
    (isClosedRepresentable_comap_of_le ht.2.1 hSclosed hcont)
  have hcomplex : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ Ssc.toGrp.X),
      x ≫ f.hom.hom ≫ (r ≫ v).hom.hom = 1 := by
    intro U x
    rw [Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc, ← mem_range_kernelι_iff,
      hv.2.2.2, SubgroupFunctor.mem_comap]
    have h2 : (x ≫ f.hom.hom) ≫ r.hom.hom ≫ t.hom.hom =
        x ≫ (s ≫ lift ≫ πG ≫ dG).hom.hom := by
      rw [← Grp.comp_hom_hom r t, hr, Category.assoc, ← Grp.comp_hom_hom f,
        ← Category.assoc f, hf]
      simp only [Category.assoc]
    rw [Category.assoc, h2]
    exact himage U x
  let R : TorusResolution (stableι hG θ p) :=
    { closed := hclosed
      DI := DI
      CI := CI
      DG := DG
      CG := CG
      dI := dI
      πI := πI
      dG := dG
      πG := πG
      coverI := coverI
      coverG := coverG
      lift := lift
      square := hl
      Ssc := Ssc
      s := s
      maxSsc := hs
      T := T
      t := t
      maxT := ht
      contains := hcont
      centralizes := hcent
      Tsc := Tsc
      tsc := tsc
      maxTsc := htsc
      preimage := hpre
      f := f
      f_spec := hf
      r := r
      r_spec := hr
      V := V
      torusV := hV
      v := v
      quotient := hv
      complex := hcomplex }
  exact ⟨R, hstab⟩

end Langlands.Stabilization.TwistedElliptic
