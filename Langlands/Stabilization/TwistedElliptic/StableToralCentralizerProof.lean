import Langlands.Stabilization.TwistedElliptic.OrbitalNeutralComparison
import Langlands.Stabilization.TwistedElliptic.ResolutionCover
import Langlands.Stabilization.TwistedElliptic.StableTorusCommutation
import Langlands.GroupScheme.Absolute.RegularCocharacterDescent
import Langlands.GroupScheme.Rational.MaximalTorusFiniteType
import Langlands.GroupScheme.Rational.TorusCentralizerTorusComparison
import Langlands.GroupScheme.Rational.NormalRadicalConjugacy
import Langlands.GroupScheme.Torus.ImageProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.FieldCentralizerRepresentabilityProof
import Langlands.GroupScheme.QuasiSemisimpleFixedProof

/-! # The torus of the stable centralizer from the geometric fixed subgroup -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer Endoscopy.SimultaneousTransfer

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {F : Type u} [Field F] {G I : GroupScheme (Spec (CommRingCat.of F))}
  {A S : CommGroupScheme (Spec (CommRingCat.of F))}

/-- A closed torus whose geometric centralizer is represented by a maximal torus
has a maximal torus as centralizer over the ground field. -/
private theorem descend_centralizer (hG : IsConnectedReductive G)
    (a : A.toGrp ⟶ G) (hA : IsTorus A.toGrp) (ha : IsClosedSubgroup a)
    (h : let f := toAlgebraicClosure F
         let bc := GroupScheme.baseChange f
         ∃ (T : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure F))))
           (t : T.toGrp ⟶ bc.obj G), IsMaximalTorus t ∧
           (torusCentralizer (T := (CommGroupScheme.baseChange f).obj A)
             (bc.map a)).IsRepresentedBy t) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ G),
      IsMaximalTorus t ∧ (torusCentralizer a).IsRepresentedBy t := by
  have := hG.smooth
  have := hG.isAffineHom
  obtain ⟨M, m, hm, hc⟩ := fieldCentralizerRepresentability F A G ha.isAffineHom a
  obtain ⟨T', t', ht', hr⟩ := h
  have hr' := hm.baseChange (toAlgebraicClosure F)
  rw [← torusCentralizer_baseChange] at hr'
  have hM : IsTorus M := IsTorus.of_baseChange (K := AlgebraicClosure F)
    (IsTorus.of_iso (hr'.isoOfIsRepresentedBy hr) ht'.1)
  obtain ⟨T, t, ht, r, he⟩ := exists_maximalTorus_extension_of_finiteType G a hA ha
  exact ⟨T, t, ht, ht.isRepresentedBy_torusCentralizer_of_isTorus r he m hm hc hM⟩

variable [CharZero F] (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)

/-- Apply the geometric theorem using the inclusion of the full fixed group
and transport the maximal torus across the identity component comparison. -/
private theorem neutral_torus_centralizer (h : QuasiSemisimpleFixedStatement.{u})
    (hp : IsQuasiSemisimple θ p) (a : A.toGrp ⟶ identityComponent (stable hG θ p))
    (ha : IsMaximalTorus a) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ G),
      IsMaximalTorus t ∧ (torusCentralizer
        (a ≫ identityComponentι (stable hG θ p) ≫ stableι hG θ p)).IsRepresentedBy t := by
  apply descend_centralizer hG _ ha.1 (ha.2.1.comp
    ((IdentityComponent.isClosedSubgroup_identityComponentι _).comp (stableCentralizer hG θ p).1))
  obtain ⟨e, he⟩ := exists_stableIdentityIso hG θ p
  obtain ⟨B, D, b, d, hBD, hb, hd⟩ := hp
  let f := toAlgebraicClosure F
  let bc := GroupScheme.baseChange f
  let C := full hG θ p
  obtain ⟨_, hfix⟩ := h (AlgebraicClosure F) (bc.obj G) (hG.baseChange_fieldPoint f)
    (bc.mapIso (adjointAt θ p)) B D b d hBD hb hd (bc.obj C.group) (bc.map C.hom)
    (OrbitalSign.full_represents_baseChange hG θ p (AlgebraicClosure F)) (C.closed.baseChange f)
  let A' := (CommGroupScheme.baseChange f).obj A
  let E := IdentityComponent.baseChangeIso C.group (algebraMap F (AlgebraicClosure F))
  have hmax : IsMaximalTorus (T := A') (bc.map (a ≫ e.hom)) :=
    (maximalTorusBaseChange F (AlgebraicClosure F) _ A _ ha.1 (ha.comp_iso e).2.1).mp
      (ha.comp_iso e)
  obtain ⟨T, t, ht, hr⟩ := hfix.2 A' _ (hmax.comp_iso E)
  refine ⟨T, t, ht, ?_⟩
  have he' : (bc.map (a ≫ e.hom) ≫ E.hom) ≫ identityComponentι (bc.obj C.group) ≫
      bc.map C.hom = bc.map (a ≫ identityComponentι (stable hG θ p) ≫ stableι hG θ p) := by
    rw [Category.assoc, IdentityComponent.baseChangeIso_hom_identityComponentι_assoc,
      ← he, ← Functor.map_comp, ← Functor.map_comp, Category.assoc]
  rw [he'] at hr
  exact hr

section Containment

variable {D C H : GroupScheme (Spec (CommRingCat.of F))} {d : D ⟶ H} {π : C ⟶ D}
  {s : S.toGrp ⟶ C} {a : A.toGrp ⟶ H}

omit [CharZero F] in
/-- A product of a central point with a neutral point centralizes the whole
torus `a` if it centralizes the image of the maximal cover torus. -/
private theorem mem_torusCentralizer_of_product
    (hc : IsSimplyConnectedDerivedCover d π) (hs : IsMaximalTorus s)
    (ha : SubgroupFunctor.range a ≤ torusCentralizer (s ≫ π ≫ d))
    (j : H ⟶ I) [Mono j.hom.hom] {U : Over (Spec (CommRingCat.of F))}
    {z : U ⟶ I.X} (hz : z ∈ (center I).carrier U) (y : U ⟶ H.X)
    (hx : z * (y ≫ j.hom.hom) ∈ (torusCentralizer ((s ≫ π ≫ d) ≫ j)).carrier U) :
    z * (y ≫ j.hom.hom) ∈ (torusCentralizer (a ≫ j)).carrier U := by
  have hz' : z ∈ (torusCentralizer ((s ≫ π ≫ d) ≫ j)).carrier U :=
    fun V q _ => mem_center.mp hz V q _
  have hy : y ∈ (torusCentralizer (s ≫ π ≫ d)).carrier U := by
    rw [← torusCentralizer_comp_comap_of_mono _ j, SubgroupFunctor.mem_comap]
    exact (mul_mem_cancel_left hz').mp hx
  apply Subgroup.mul_mem
  · exact fun V q _ => mem_center.mp hz V q _
  · change y ∈ ((torusCentralizer (a ≫ j)).comap j).carrier U
    rw [torusCentralizer_comp_comap_of_mono]
    intro V q t
    exact commute_of_mem_coverTorusCentralizer hc hs
      ((torusCentralizer (s ≫ π ≫ d)).comp_mem q hy) (ha V ⟨t, rfl⟩)

omit [CharZero F] in
private theorem toral_closed (i : I ⟶ G) (hi : IsClosedSubgroup i) (w : S.toGrp ⟶ I)
    (hS : IsAffineHom S.X.hom) : (toralCentralizer i w).IsClosedRepresentable := by
  obtain ⟨M, m, hm, hmc⟩ := fieldCentralizerRepresentability F S G hS (w ≫ i)
  unfold toralCentralizer
  rw [← torusCentralizer_eq_centralizer_range, ← hm.2]
  exact ⟨_, _, isRepresentedBy_subgroupIntersectionHom hi hmc,
    isClosedSubgroup_subgroupIntersectionHom hi hmc⟩

omit [CharZero F] in
private theorem range_comp_le_toral (j : H ⟶ I) (i : I ⟶ G)
    {w : S.toGrp ⟶ H} (r : S.toGrp ⟶ A.toGrp) (hr : r ≫ a = w) :
    SubgroupFunctor.range ((a ≫ j) ≫ i) ≤ toralCentralizer i (w ≫ j) := by
  unfold toralCentralizer
  rw [← torusCentralizer_eq_centralizer_range]
  have le : SubgroupFunctor.range ((a ≫ j) ≫ i) ≤ torusCentralizer ((w ≫ j) ≫ i) :=
    range_le_torusCentralizer_of_factor _ _ r (by rw [← Category.assoc, ← Category.assoc, hr])
  intro U x hx
  exact ⟨SubgroupFunctor.range_le_of_factor (i' := i) (a ≫ j) rfl U hx, le U hx⟩

omit [CharZero F] in
/-- For a subgroup between a torus and its commutative centralizer,
the centralizer is unchanged. -/
private theorem centralizer_between {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {t : T.toGrp ⟶ G} {v : A.toGrp ⟶ G} {Z : SubgroupFunctor G}
    (hr : (torusCentralizer v).IsRepresentedBy t)
    (hl : SubgroupFunctor.range v ≤ Z) (hu : Z ≤ SubgroupFunctor.range t) :
    SubgroupFunctor.range t = Z.centralizer := by
  apply le_antisymm
  · intro U x hx V q y hy
    obtain ⟨b, rfl⟩ := SubgroupFunctor.mem_range.mp (hu V hy)
    exact range_le_torusCentralizer t U hx V q b
  · rw [hr.2]
    intro U x hx V q b
    exact hx V q _ (hl V ⟨b, rfl⟩)

omit [CharZero F] in
private theorem range_comp_fixed_centralizer
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {t : T.toGrp ⟶ G} {v : A.toGrp ⟶ G}
    (hr : (torusCentralizer v).IsRepresentedBy t)
    (e : G ≅ G) (hf : v ≫ e.hom = v) :
    SubgroupFunctor.range (t ≫ e.hom) = SubgroupFunctor.range t := by
  have hfinv : v ≫ e.inv = v := by
    calc
      _ = (v ≫ e.hom) ≫ e.inv := by rw [hf]
      _ = v := by rw [Category.assoc, e.hom_inv_id, Category.comp_id]
  have hc := torusCentralizer_eq_comap_of_iso v e.symm
  rw [Iso.symm_hom, hfinv] at hc
  exact (hr.comp_iso e).2.trans (hc.symm.trans hr.2.symm)

end Containment

section Stable

variable {D C : GroupScheme (Spec (CommRingCat.of F))}
  {d : D ⟶ identityComponent (stable hG θ p)} {π : C ⟶ D} {s : S.toGrp ⟶ C}
  {a : A.toGrp ⟶ identityComponent (stable hG θ p)}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {t : T.toGrp ⟶ G}

/-- The characteristic-zero closed subgroup `S` is smooth. Test containment
in the ambient maximal torus on geometric points, where the stable group
is the product of a central subgroup and its identity component. -/
private theorem stable_toral_le (hc : IsSimplyConnectedDerivedCover d π)
    (hs : IsMaximalTorus s)
    (ha : SubgroupFunctor.range a ≤ torusCentralizer (s ≫ π ≫ d))
    (ht : IsMaximalTorus t)
    (hr : (torusCentralizer ((a ≫ identityComponentι (stable hG θ p)) ≫
      stableι hG θ p)).IsRepresentedBy t)
    (hZ : (toralCentralizer (stableι hG θ p)
      ((s ≫ π ≫ d) ≫ identityComponentι (stable hG θ p))).IsClosedRepresentable) :
    toralCentralizer (stableι hG θ p) ((s ≫ π ≫ d) ≫ identityComponentι (stable hG θ p)) ≤
      SubgroupFunctor.range t := by
  let i := stableι hG θ p
  let j := identityComponentι (stable hG θ p)
  let w := (s ≫ π ≫ d) ≫ j
  have := hG.smooth
  have := hG.isAffineHom
  have : Mono i.hom.hom := (stableCentralizer hG θ p).1.mono_overHom
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  obtain ⟨B, b, hb, hbc⟩ := hZ
  have : IsClosedImmersion b.hom.hom.left := hbc
  have : LocallyOfFiniteType B.X.hom := by rw [← Over.w b.hom.hom]; infer_instance
  have : Smooth B.X.hom := affineCartierSmooth F B hbc.isAffineHom inferInstance
  rw [← hb.2]
  apply range_le_of_algebraicClosurePoints _ _ ht.2.1
  intro x
  have hx : x ≫ b.hom.hom ∈ (toralCentralizer i w).carrier _ := hb.2.le _ ⟨x, rfl⟩
  obtain ⟨u, hu⟩ := SubgroupFunctor.mem_range.mp hx.1
  have hux : u ∈ (torusCentralizer w).carrier _ := by
    rw [← torusCentralizer_comp_comap_of_mono _ i, SubgroupFunctor.mem_comap, hu,
      torusCentralizer_eq_centralizer_range]
    exact hx.2
  rw [← hu, hr.2]
  change u ∈ ((torusCentralizer ((a ≫ j) ≫ i)).comap i).carrier _
  rw [torusCentralizer_comp_comap_of_mono]
  obtain ⟨z, hz, y, hy⟩ := stable_center_neutral hG θ p (K := AlgebraicClosure F)
    (b := 𝟙 _ ≫ toAlgebraicClosure F) u
  rw [← hy] at hux ⊢
  exact mem_torusCentralizer_of_product hc hs ha j hz y hux

end Stable

/-- Labesse's ambient torus from the geometric fixed subgroup theorem. -/
theorem stableToralCentralizer_of_quasiSemisimpleFixed
    (h : QuasiSemisimpleFixedStatement.{u}) : StableToralCentralizerStatement.{u} := by
  intro F _ _ G hG θ p hp D C d π hc S s hs
  let i := stableι hG θ p
  let j := identityComponentι (stable hG θ p)
  have hH := hc.isConnectedReductive
  have := hH.smooth
  have := hH.isAffineHom
  have := hc.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  obtain ⟨B, b, q, hB, hb, hq⟩ := torusImageClosedTorusStatement F _ S.toGrp hs.1 (s ≫ π ≫ d)
  obtain ⟨A, a, ha, r, hr⟩ := exists_maximalTorus_extension_of_finiteType _ b hB hb
  have hfac : (q ≫ r) ≫ a = s ≫ π ≫ d := by rw [Category.assoc, hr, hq]
  obtain ⟨T, t, ht, ht'⟩ := neutral_torus_centralizer hG θ p h hp a ha
  have hrep : (torusCentralizer ((a ≫ j) ≫ i)).IsRepresentedBy t := by
    rw [Category.assoc]
    exact ht'
  have hz := toral_closed i (stableCentralizer hG θ p).1 ((s ≫ π ≫ d) ≫ j) hs.2.1.isAffineHom
  have hu := stable_toral_le hG θ p hc hs
    (range_le_torusCentralizer_of_factor _ _ _ hfac) ht hrep hz
  rw [← Category.assoc π d, ← Category.assoc s (π ≫ d)]
  refine ⟨hz, T, t, ht, hu, centralizer_between hrep (range_comp_le_toral j i _ hfac) hu,
    range_comp_fixed_centralizer hrep (adjointAt θ p) ?_⟩
  rw [Category.assoc (a ≫ j),
    (range_le_endomorphismFixedSubgroup_iff _ _).mp (stable_le_full hG θ p)]

/-- The centralizer in the ambient group of Labesse's `S` is a stable
maximal torus containing `S`. -/
theorem stableToralCentralizer : StableToralCentralizerStatement.{u} :=
  stableToralCentralizer_of_quasiSemisimpleFixed quasiSemisimpleFixed

end Langlands.Stabilization.TwistedElliptic
