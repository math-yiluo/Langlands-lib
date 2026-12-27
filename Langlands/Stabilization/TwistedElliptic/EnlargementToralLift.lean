import Langlands.Stabilization.TwistedElliptic.TransporterInputs
import Langlands.Stabilization.TwistedElliptic.EnlargementCentreProof
import Langlands.Stabilization.TwistedElliptic.StableModelGenerationProof
import Langlands.Stabilization.TwistedElliptic.CentralEnlargement
import Langlands.Stabilization.TwistedElliptic.CriterionStableLift
import Langlands.Stabilization.TwistedElliptic.CriterionPrescribed
import Langlands.GroupScheme.SimplyConnected.CommutatorCoverImage

/-! # Local lifts to the tori of the simply connected covers -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

namespace Enlargement

section Field

variable {k : Type u} [Field k]

private theorem exists_local_lift {U X Y : Over (Spec (CommRingCat.of k))}
    (f : X ⟶ Y) [Flat f.left] [Surjective f.left] [LocallyOfFinitePresentation f.left]
    (x : U ⟶ Y) : ∃ (V : Over (Spec (CommRingCat.of k))) (a : V ⟶ U) (y : V ⟶ X),
      Flat a.left ∧ Surjective a.left ∧ LocallyOfFinitePresentation a.left ∧
      a ≫ x = y ≫ f := by
  let V := Over.mk (pullback.fst x.left f.left ≫ U.hom)
  let a : V ⟶ U := Over.homMk (pullback.fst x.left f.left) rfl
  let y : V ⟶ X := Over.homMk (pullback.snd x.left f.left) (by
    rw [← Over.w f, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w x]
    rfl)
  have hy : a ≫ x = y ≫ f := Over.OverMorphism.ext pullback.condition
  refine ⟨V, a, y, ?_, ?_, ?_, hy⟩
  · change Flat (pullback.fst _ _)
    infer_instance
  · change Surjective (pullback.fst _ _)
    infer_instance
  · change LocallyOfFinitePresentation (pullback.fst _ _)
    infer_instance

open CommutatorCoverImage in
/-- A point lifts locally to the simply connected cover up to a central factor. -/
theorem local_central_derived {G D C : GroupScheme (Spec (CommRingCat.of k))}
    {d : D ⟶ G} {π : C ⟶ D} (h : IsSimplyConnectedDerivedCover d π)
    {U : Over (Spec (CommRingCat.of k))} (x : U ⟶ G.X) :
    ∃ (V : Over (Spec (CommRingCat.of k))) (a : V ⟶ U) (c : V ⟶ C.X),
      Flat a.left ∧ Surjective a.left ∧ LocallyOfFinitePresentation a.left ∧
      (a ≫ x) * (c ≫ (π ≫ d).hom.hom)⁻¹ ∈ (center G).carrier V := by
  obtain ⟨R, i, hRaff, hRlft, -, -, hi, hsurj⟩ :=
    reductiveCentralTorusSurjectivity k G D d h.isConnectedReductive h.isDerivedSubgroup
  have hG := h.isConnectedReductive
  have hC : IsConnectedReductive C :=
    h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  let q := CommutatorCoverImage.coverMultiplication (d := d) (π := π) i hi
  have hqd : q.hom.hom = (R.toGrp.X ◁ π.hom.hom) ≫ subgroupProductMap i d := by
    change subgroupMultiplication i (π ≫ d) = _
    rw [subgroupMultiplication, subgroupProductMap, MonObj.comp_mul, whiskerLeft_fst_assoc,
      whiskerLeft_snd_assoc]
    rfl
  have : Surjective π.hom.hom.left := h.isSimplyConnectedCover.isCentralIsogeny.surjective
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    (inferInstance : MorphismProperty.IsMultiplicative @Surjective.{u}).toIsStableUnderComposition
  have hwsurj : Surjective (R.toGrp.X ◁ π.hom.hom).left :=
    MorphismProperty.pullbackMap (P := @Surjective.{u}) (inferInstance : Surjective (𝟙 _))
      (inferInstance : Surjective π.hom.hom.left) (by simp) (Over.w π.hom.hom).symm
  have : Surjective q.hom.hom.left := by
    have : Surjective (subgroupProductMap i d).left := ⟨hsurj⟩
    rw [hqd, Over.comp_left]
    infer_instance
  have : IsAffineHom R.toGrp.X.hom := hRaff
  have : LocallyOfFiniteType R.toGrp.X.hom := hRlft
  have : IsAffineHom C.X.hom := hC.isAffineHom
  have : Smooth C.X.hom := hC.smooth
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Flat q.hom.hom.left :=
    subgroupMultiplication_flat_of_surjective i (π ≫ d) (commute_of_isCentral i hi)
      (by assumption)
  have : LocallyOfFiniteType (R.toGrp.X ⊗ C.X).hom := by
    change LocallyOfFiniteType (pullback.fst R.toGrp.X.hom C.X.hom ≫ R.toGrp.X.hom)
    infer_instance
  have : LocallyOfFiniteType (q.hom.hom.left ≫ G.X.hom) := by
    rwa [Over.w]
  have : LocallyOfFiniteType q.hom.hom.left := locallyOfFiniteType_of_comp _ G.X.hom
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : LocallyOfFinitePresentation q.hom.hom.left := inferInstance
  obtain ⟨V, a, y, hf, hs, hp, he⟩ := exists_local_lift q.hom.hom x
  refine ⟨V, a, y ≫ snd R.toGrp.X C.X, hf, hs, hp, ?_⟩
  rw [he, show q.hom.hom = subgroupMultiplication i (π ≫ d) from rfl,
    subgroupMultiplication, MonObj.comp_mul, ← Category.assoc, ← Category.assoc,
    mul_inv_cancel_right]
  exact hi V _

/-- Points lying in every closed subgroup containing two commuting
connected reductive subgroups locally split as products of their points. -/
private theorem local_product_of_generation {Z A H : GroupScheme (Spec (CommRingCat.of k))}
    (z : Z ⟶ H) (d : A ⟶ H) (hZ : IsConnectedReductive Z) (hA : IsConnectedReductive A)
    (hH : IsConnectedReductive H) (hz : SubgroupFunctor.range z ≤ center H)
    {U : Over (Spec (CommRingCat.of k))} (x : U ⟶ H.X)
    (hx : ∀ (K : GroupScheme (Spec (CommRingCat.of k))) (i : K ⟶ H),
      IsClosedSubgroup i → SubgroupFunctor.range z ≤ SubgroupFunctor.range i →
      SubgroupFunctor.range d ≤ SubgroupFunctor.range i → x ∈ (SubgroupFunctor.range i).carrier U) :
    ∃ (V : Over (Spec (CommRingCat.of k))) (a : V ⟶ U) (w : V ⟶ Z.X) (y : V ⟶ A.X),
      Flat a.left ∧ Surjective a.left ∧ LocallyOfFinitePresentation a.left ∧
      a ≫ x = (w ≫ z.hom.hom) * (y ≫ d.hom.hom) := by
  let f := commutingSubgroupMultiplicationHom z d (fun T w g =>
    commute_of_mem_center (hz T ⟨w, rfl⟩) (g ≫ d.hom.hom))
  have hE := (directProductReductive k Z A).2.1 hZ hA
  have := hE.smooth
  have := hE.isAffineHom
  have := hE.connectedSpace
  have := hH.smooth
  have := hH.isAffineHom
  have : GeometricallyIntegral (Z ⊗ A).X.hom :=
    smoothConnectedAffineGeometry.1 k _ inferInstance inferInstance inferInstance
  let i := SchematicImage.inclusion f
  let b := SchematicImage.projection f
  have hbi : b ≫ i = f := SchematicImage.projection_inclusion f
  have hmem (T : Over (Spec (CommRingCat.of k))) (w : T ⟶ Z.X) (g : T ⟶ A.X) :
      (w ≫ z.hom.hom) * (g ≫ d.hom.hom) ∈ (SubgroupFunctor.range i).carrier T := by
    refine SubgroupFunctor.mem_range.mpr ⟨lift w g ≫ b.hom.hom, ?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom, hbi]
    exact comp_subgroupMultiplication z d w g
  have hzi : SubgroupFunctor.range z ≤ SubgroupFunctor.range i := by
    intro T y hy
    obtain ⟨w, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    simpa only [MonObj.one_comp, mul_one] using hmem T w 1
  have hdi : SubgroupFunctor.range d ≤ SubgroupFunctor.range i := by
    intro T y hy
    obtain ⟨g, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    simpa only [MonObj.one_comp, one_mul] using hmem T 1 g
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp
    (hx _ i (HomImage.isClosedSubgroup_inclusion f) hzi hdi)
  have : Flat b.hom.hom.left := HomImage.flat_projection f
  have : Surjective b.hom.hom.left := HomImage.surjective_projection f
  have : LocallyOfFinitePresentation b.hom.hom.left := HomImage.locallyOfFinitePresentation_projection f
  obtain ⟨V, a, v, hf, hs, hp, he⟩ := exists_local_lift b.hom.hom y
  refine ⟨V, a, v ≫ fst Z.X A.X, v ≫ snd Z.X A.X, hf, hs, hp, ?_⟩
  rw [← hy, ← Category.assoc, he, Category.assoc, ← Grp.comp_hom_hom, hbi,
    ← comp_subgroupMultiplication, lift_comp_fst_snd]
  rfl

end Field

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i} (P : Enlargement M R)

/-- The enlarged stable group is locally the product of the added torus
and the identity component of the original stable model. -/
theorem local_stable_factors {U : Over (Spec (CommRingCat.of F))} {x : U ⟶ P.H.X}
    (hx : x ∈ (SubgroupFunctor.range P.i).carrier U) :
    ∃ (V : Over (Spec (CommRingCat.of F))) (a : V ⟶ U)
      (z : V ⟶ P.Z.toGrp.X) (g : V ⟶ (identityComponent M.I).X),
      Flat a.left ∧ Surjective a.left ∧ LocallyOfFinitePresentation a.left ∧
      a ≫ x = (z ≫ P.z.hom.hom) * (g ≫ (identityComponentι M.I ≫ M.i ≫ P.j).hom.hom) := by
  apply local_product_of_generation _ _ P.torus.isConnectedReductive_of_fieldSplitting
    R.coverI.isConnectedReductive P.reductive P.central
  intro K i hi hz hd
  have gen : SubgroupFunctor.range M.i ≤ (SubgroupFunctor.range i).comap P.j := by
    have hc := SubgroupPreimage.isClosedSubgroup P.j i hi
    rw [← SubgroupPreimage.range_inclusion]
    refine M.range_le_of_isClosedSubgroup _ _ hc ?_ ?_
    · rw [SubgroupPreimage.range_inclusion]
      intro T y hy
      obtain ⟨g, rfl⟩ := SubgroupFunctor.mem_range.mp hy
      rw [SubgroupFunctor.mem_comap]
      apply hd
      exact SubgroupFunctor.mem_range.mpr ⟨g, by simp only [Grp.comp_hom_hom, Category.assoc]⟩
    · rw [SubgroupPreimage.range_inclusion, ← P.overlap]
      exact fun T _ h => hz T h
  obtain ⟨V, a, w, g, hf, hs, hp, he⟩ := P.local_factors x
  have hw : w ≫ P.z.hom.hom ∈ (SubgroupFunctor.range P.z).carrier V := ⟨w, rfl⟩
  have hg : g ∈ (SubgroupFunctor.range M.i).carrier V := by
    rw [← P.restrict]
    have h := (SubgroupFunctor.range P.i).comp_mem a hx
    rw [he] at h
    exact (mul_mem_cancel_left (P.contains V hw)).mp h
  have : Mono i.hom.hom := hi.mono_overHom
  apply SubgroupFunctor.mem_range_of_comp_mem_range i a
  rw [he]
  exact mul_mem (hz V hw) (gen V hg)

/-- A central point of the identity component centralizes the enlarged stable group. -/
theorem centralizer_of_component {U : Over (Spec (CommRingCat.of F))}
    {x : U ⟶ (identityComponent M.I).X}
    (hx : x ∈ (center (identityComponent M.I)).carrier U) :
    x ≫ (identityComponentι M.I ≫ M.i ≫ P.j).hom.hom ∈
      (SubgroupFunctor.range P.i).centralizer.carrier U := by
  let d := identityComponentι M.I ≫ M.i ≫ P.j
  intro V f y hy
  obtain ⟨W, p, z, g, hf, hs, hl, he⟩ := P.local_stable_factors hy
  have hcomm : Commute (p ≫ f ≫ x ≫ d.hom.hom) (g ≫ d.hom.hom) := by
    unfold Commute SemiconjBy
    simpa only [MonObj.mul_comp, Category.assoc] using
      congrArg (fun t => t ≫ d.hom.hom) (hx W (p ≫ f) g).eq
  have hz : z ≫ P.z.hom.hom ∈ (center P.H).carrier W := P.central _ ⟨z, rfl⟩
  have h := (commute_of_mem_center hz _).symm.mul_right hcomm
  rw [← he] at h
  unfold Commute SemiconjBy
  apply Over.OverMorphism.ext
  rw [← cancel_epi p.left]
  have heq : p ≫ ((f ≫ x ≫ d.hom.hom) * y) = p ≫ (y * (f ≫ x ≫ d.hom.hom)) := by
    rw [MonObj.comp_mul, MonObj.comp_mul, h.eq]
  exact congrArg CommaMorphism.left heq

private theorem local_lift_of_factors {G D C : GroupScheme (Spec (CommRingCat.of F))}
    {d : D ⟶ G} {π : C ⟶ D} (h : IsSimplyConnectedDerivedCover d π) (j : G ⟶ P.H)
    (A : SubgroupFunctor P.H) (hz : SubgroupFunctor.range P.z ≤ A)
    (hc : ∀ {T : Over (Spec (CommRingCat.of F))} {g : T ⟶ G.X},
      g ∈ (center G).carrier T → g ≫ j.hom.hom ∈ A.carrier T)
    {U V : Over (Spec (CommRingCat.of F))} (x : U ⟶ P.H.X)
    (a : V ⟶ U) (z : V ⟶ P.Z.toGrp.X) (g : V ⟶ G.X)
    [Flat a.left] [Surjective a.left] [LocallyOfFinitePresentation a.left]
    (he : a ≫ x = (z ≫ P.z.hom.hom) * (g ≫ j.hom.hom)) :
    ∃ (W : Over (Spec (CommRingCat.of F))) (p : W ⟶ U) (k : W ⟶ C.X),
      Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left ∧
      (p ≫ x) * (k ≫ (π ≫ d ≫ j).hom.hom)⁻¹ ∈ A.carrier W := by
  obtain ⟨W, b, k, hf, hs, hp, hk⟩ := local_central_derived h g
  refine ⟨W, b ≫ a, k, ?_, ?_, ?_, ?_⟩
  · rw [Over.comp_left]
    infer_instance
  · rw [Over.comp_left]
    infer_instance
  · rw [Over.comp_left]
    infer_instance
  · have hw : (b ≫ z) ≫ P.z.hom.hom ∈ A.carrier W := hz W ⟨_, rfl⟩
    rw [Category.assoc, he, MonObj.comp_mul, mul_assoc]
    simpa only [Grp.comp_hom_hom, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc] using
      (A.carrier W).mul_mem hw (hc hk)

/-- Lift an enlarged stable point locally to the stable cover modulo the centralizer. -/
theorem local_stable_lift {U : Over (Spec (CommRingCat.of F))} {x : U ⟶ P.H.X}
    (hx : x ∈ (SubgroupFunctor.range P.i).carrier U) :
    ∃ (W : Over (Spec (CommRingCat.of F))) (p : W ⟶ U) (k : W ⟶ R.CI.X),
      Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left ∧
      (p ≫ x) * (k ≫ P.stableCover.hom.hom)⁻¹ ∈
        (SubgroupFunctor.range P.i).centralizer.carrier W := by
  obtain ⟨V, a, z, g, hf, hs, hp, he⟩ := P.local_stable_factors hx
  rw [P.stableCover_factor]
  exact P.local_lift_of_factors R.coverI (identityComponentι M.I ≫ M.i ≫ P.j)
    (SubgroupFunctor.range P.i).centralizer (fun T {_} hw V f y _ => P.central T hw V f y)
    (fun hg => P.centralizer_of_component hg) x a z g he

/-- Lift an enlarged point locally to the ambient cover modulo the centre. -/
theorem local_ambient_lift {U : Over (Spec (CommRingCat.of F))} (x : U ⟶ P.H.X) :
    ∃ (W : Over (Spec (CommRingCat.of F))) (p : W ⟶ U) (k : W ⟶ R.CG.X),
      Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left ∧
      (p ≫ x) * (k ≫ P.ambientCover.hom.hom)⁻¹ ∈ (center P.H).carrier W := by
  obtain ⟨V, a, z, g, hf, hs, hp, he⟩ := P.local_factors x
  refine P.local_lift_of_factors R.coverG P.j _ P.central ?_ x a z g he
  intro T c hc
  have ht := P.centralizer_of_comap ⊤ (fun _ {_} _ => Subgroup.mem_top _) (x := c)
    (fun V f y _ => hc V f y)
  exact mem_center.mpr fun V f y => ht V f y (Subgroup.mem_top _)

end Enlargement

/-- Local toral lifts for the stable and ambient groups of an enlargement. -/
theorem enlargementToralLift : EnlargementToralLiftStatement.{u} := by
  intro F _ _ L q M R P
  constructor
  · intro s
    obtain ⟨W, p, k, hf, hs, hp, hk⟩ := P.local_stable_lift
      (x := wideMap P.stableTorus s) (P.stableTorus_mem s)
    have h : (p ≫ s) ≫ P.stableTorus.hom.hom = p ≫ wideMap P.stableTorus s := Category.assoc _ _ _
    rw [← h] at hk
    obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp (P.mem_torus_of_stable_lift hk)
    exact ⟨W, p, t, hf, hs, hp, by rw [← h]; exact hk⟩
  · intro τ
    obtain ⟨W, p, k, hf, hs, hp, hk⟩ := P.local_ambient_lift (wideMap P.t τ)
    have h : (p ≫ τ) ≫ P.t.hom.hom = p ≫ wideMap P.t τ := Category.assoc _ _ _
    rw [← h] at hk
    obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp (P.mem_torus_of_ambient_lift hk)
    exact ⟨W, p, t, hf, hs, hp, by rw [← h]; exact hk⟩

end Langlands.Stabilization.TwistedElliptic
