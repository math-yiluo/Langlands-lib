import Langlands.Stabilization.TwistedElliptic.AlignedSubgroups
import Langlands.GroupScheme.SimplyConnected.CoverPreimageToolkit
import Langlands.GroupScheme.CentralIsogeny.TorusCentralizerReflection
import Langlands.GroupScheme.SubgroupFunctor.OpenEquality
import Langlands.GroupScheme.Absolute.ParabolicTransport

/-! # Tori and their lifted actions in an adelic pair -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

variable {F : Type u} [Field F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {R : TorusResolution i}

private theorem centralizer_of_range_le {H : GroupScheme (Spec (CommRingCat.of F))}
    {T S : CommGroupScheme (Spec (CommRingCat.of F))} {t : T.toGrp ⟶ H} {s : S.toGrp ⟶ H}
    (hle : SubgroupFunctor.range s ≤ SubgroupFunctor.range t) :
    SubgroupFunctor.range t ≤ torusCentralizer s := by
  intro U x hx V p a
  obtain ⟨b, hb⟩ := SubgroupFunctor.mem_range.mp ((SubgroupFunctor.range t).comp_mem p hx)
  obtain ⟨c, hc⟩ := SubgroupFunctor.mem_range.mp (hle V ⟨a, rfl⟩)
  change c ≫ t.hom.hom = a ≫ s.hom.hom at hc
  have e : Commute b c := mul_comm _ _
  rw [← hb, ← hc, commute_iff_eq, ← MonObj.mul_comp, ← MonObj.mul_comp, e.eq]

private theorem cover_torus_centralizer
    {C D H : GroupScheme (Spec (CommRingCat.of F))}
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (s : S.toGrp ⟶ C)
    (π : C ⟶ D) (d : D ⟶ H) [Mono d.hom.hom] (hπ : IsSimplyConnectedCover π)
    (hs : IsMaximalTorus s) :
    (torusCentralizer (s ≫ π ≫ d)).comap (π ≫ d) = SubgroupFunctor.range s := by
  rw [← Category.assoc s π d, SubgroupFunctor.comap_comp π d,
    torusCentralizer_comp_comap_of_mono, hπ.isCentralIsogeny.torusCentralizer_comap hs.1]
  exact maximalTorusCentralizer F C hπ.isSimplyConnected.isSemisimple.isConnectedReductive S s hs

namespace AdelicPair

variable (P : AdelicPair R)

theorem stableCover_torus :
    R.s ≫ P.stableCover = R.f ≫ R.r ≫ P.incl ≫ P.t := by
  unfold stableCover ambientCover
  rw [P.incl_spec, ← Category.assoc R.r, R.r_spec]
  simp only [Category.assoc]
  rw [← Category.assoc R.f, R.f_spec, Category.assoc]

theorem stableCover_torus_centralizer :
    (torusCentralizer (R.s ≫ P.stableCover)).comap P.stableCover = SubgroupFunctor.range R.s := by
  let d := R.dI ≫ identityComponentι I ≫ i ≫ P.j
  have : Mono R.dI.hom.hom := R.coverI.isDerivedSubgroup.isRepresentedBy.1
  have : Mono (identityComponentι I).hom.hom := Over.mono_of_mono_left _
  have : Mono i.hom.hom := R.closed.mono_overHom
  have : Mono P.j.hom.hom := P.closedJ.mono_overHom
  have : Mono d.hom.hom := by
    simp only [d, Grp.comp_hom_hom]
    infer_instance
  rw [P.stableCover_eq]
  simp only [Category.assoc]
  exact cover_torus_centralizer R.s R.πI d R.coverI.isSimplyConnectedCover R.maxSsc

theorem ambientCover_torus_centralizer :
    (torusCentralizer (R.tsc ≫ P.ambientCover)).comap P.ambientCover = SubgroupFunctor.range R.tsc := by
  let : Mono (R.dG ≫ P.j).hom.hom := (R.coverG.isDerivedSubgroup.1.comp P.closedJ).mono_overHom
  exact cover_torus_centralizer R.tsc R.πG (R.dG ≫ P.j) R.coverG.isSimplyConnectedCover R.maxTsc

theorem stable_torus_in_T : SubgroupFunctor.range (R.s ≫ P.stableCover) ≤
    SubgroupFunctor.range P.t := by
  exact SubgroupFunctor.range_le_of_factor (R.f ≫ R.r ≫ P.incl)
    (by rw [P.stableCover_torus]; simp only [Category.assoc])

theorem stable_torus_centralized :
    SubgroupFunctor.range P.t ≤ torusCentralizer (R.s ≫ P.stableCover) :=
  centralizer_of_range_le P.stable_torus_in_T

theorem ambient_torus_centralized :
    SubgroupFunctor.range P.t ≤ torusCentralizer (R.tsc ≫ P.ambientCover) := by
  apply centralizer_of_range_le
  apply SubgroupFunctor.range_le_of_factor (R.r ≫ P.incl)
  rw [Category.assoc, P.incl_spec, ← Category.assoc, R.r_spec, ambientCover]
  simp only [Category.assoc]

include P in
theorem cover_torus_preimage :
    (SubgroupFunctor.range R.tsc).comap R.lift = SubgroupFunctor.range R.s := by
  apply le_antisymm
  · intro U x hx
    rw [← P.stableCover_torus_centralizer]
    change x ≫ P.stableCover.hom.hom ∈ (torusCentralizer (R.s ≫ P.stableCover)).carrier U
    apply P.stable_torus_centralized
    change x ≫ R.lift.hom.hom ∈ (SubgroupFunctor.range R.tsc).carrier U at hx
    obtain ⟨a, ha⟩ := SubgroupFunctor.mem_range.mp hx
    rw [stableCover, Grp.comp_hom_hom, ← Category.assoc, ← ha]
    refine SubgroupFunctor.mem_range.mpr ⟨a ≫ (R.r ≫ P.incl).hom.hom, ?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom, Category.assoc R.r, P.incl_spec,
      ← Category.assoc R.r, R.r_spec, ambientCover]
    simp only [Grp.comp_hom_hom, Category.assoc]
  · intro U x hx
    obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    change (a ≫ R.s.hom.hom) ≫ R.lift.hom.hom ∈ (SubgroupFunctor.range R.tsc).carrier U
    rw [Category.assoc, ← Grp.comp_hom_hom, ← R.f_spec, Grp.comp_hom_hom, ← Category.assoc]
    exact ⟨_, rfl⟩

theorem mem_stableTorus_iff {U : Over (Spec (CommRingCat.of F))} {x : U ⟶ P.H.X} :
    x ∈ (SubgroupFunctor.range (P.s ≫ P.t)).carrier U ↔
      x ∈ (SubgroupFunctor.range P.a).carrier U ∧ x ∈ (SubgroupFunctor.range P.t).carrier U := by
  constructor
  · intro hx
    refine ⟨P.stable_torus_range U hx, ?_⟩
    exact SubgroupFunctor.range_le_of_factor P.s rfl U hx
  · rintro ⟨ha, ht⟩
    obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp ht
    have hs : t ∈ (SubgroupFunctor.range P.s).carrier U := by rw [P.intersection]; exact ha
    obtain ⟨s, rfl⟩ := SubgroupFunctor.mem_range.mp hs
    refine SubgroupFunctor.mem_range.mpr ⟨s, ?_⟩
    rw [Grp.comp_hom_hom, Category.assoc]

theorem stable_torus_in_S : SubgroupFunctor.range (R.s ≫ P.stableCover) ≤
    SubgroupFunctor.range (P.s ≫ P.t) := by
  intro U x hx
  refine P.mem_stableTorus_iff.mpr ⟨?_, P.stable_torus_in_T U hx⟩
  obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  rw [Grp.comp_hom_hom, ← Category.assoc]
  exact P.stableCover_mem _

/-- Within the enlarged stabilizer, centralizing the stable cover torus forces membership
in the indicated torus intersection. -/
theorem stable_centralizer_le :
    SubgroupFunctor.range P.a ⊓ torusCentralizer (R.s ≫ P.stableCover) ≤
      SubgroupFunctor.range (P.s ≫ P.t) := by
  intro U x hx
  obtain ⟨V, p, hf, hs, hl, g, hg⟩ := P.local_part x
  let : Mono (P.s ≫ P.t).hom.hom := (P.closedS.comp P.maxT.2.1).mono_overHom
  apply SubgroupFunctor.isFppfLocal_range _ _ _ p hf hs hl
  have ha := (SubgroupFunctor.range P.a).comp_mem p hx.1
  refine P.mem_stableTorus_iff.mpr ⟨ha, hg.toral_iff.mpr (R.contains V ?_)⟩
  refine ⟨hg.stable_iff.mp ha, ?_⟩
  intro W q y hy
  obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hy
  apply ((hg.pull q).commute_iff _).mp
  have he := hx.2 W (q ≫ p) a
  rw [P.stableCover_eq] at he
  simpa only [Grp.comp_hom_hom, Category.assoc] using he

theorem stable_torus_maximal (T' : CommGroupScheme (Spec (CommRingCat.of F)))
    (t' : T'.toGrp ⟶ P.H) (f : P.S.toGrp ⟶ T'.toGrp) (_ : IsTorus T'.toGrp)
    (ht : IsClosedSubgroup t') (ha : SubgroupFunctor.range t' ≤ SubgroupFunctor.range P.a)
    (hf : f ≫ t' = P.s ≫ P.t) : IsIso f := by
  let : Mono (P.s ≫ P.t).hom.hom := (P.closedS.comp P.maxT.2.1).mono_overHom
  let : Mono t'.hom.hom := ht.mono_overHom
  have hle := SubgroupFunctor.range_le_of_factor f hf
  refine SubgroupFunctor.isIso_factor_of_range_eq _ _ f hf (le_antisymm hle ?_)
  intro U x hx
  exact P.stable_centralizer_le U ⟨ha U hx,
    centralizer_of_range_le (P.stable_torus_in_S.trans hle) U hx⟩

/-- The intersection torus viewed as a subgroup of the enlarged stabilizer. -/
def stableTorusInclusion : P.S.toGrp ⟶ P.A :=
  let : Mono (P.s ≫ P.t).hom.hom := (P.closedS.comp P.maxT.2.1).mono_overHom
  let : Mono P.a.hom.hom := P.closedA.mono_overHom
  SubgroupFunctor.factorOfRangeLE P.stable_torus_range

theorem stableTorusInclusion_spec : P.stableTorusInclusion ≫ P.a = P.s ≫ P.t := by
  let : Mono (P.s ≫ P.t).hom.hom := (P.closedS.comp P.maxT.2.1).mono_overHom
  let : Mono P.a.hom.hom := P.closedA.mono_overHom
  exact SubgroupFunctor.factorOfRangeLE_comp P.stable_torus_range

theorem maximal_stableTorusInclusion : IsMaximalTorus P.stableTorusInclusion := by
  refine ⟨P.torusS, P.closedA.of_comp ?_, ?_⟩
  · rw [P.stableTorusInclusion_spec]
    exact P.closedS.comp P.maxT.2.1
  · intro T' t' f hT ht hf
    exact P.stable_torus_maximal T' (t' ≫ P.a) f hT (ht.comp P.closedA)
      (SubgroupFunctor.range_le_of_factor t' rfl)
      (by rw [← Category.assoc, hf, P.stableTorusInclusion_spec])

end AdelicPair

variable [NumberField F]

/-- A local conjugator of a point centralizing the torus comes from the torus
itself if the preimage of its centralizer is the torus and the ambiguity also
centralizes the torus. It therefore acts trivially on torus points. -/
theorem LiftedConjugation.IsAction.fixes_torus
    {C H : GroupScheme (Spec (CommRingCat.of F))} {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {ρ : C ⟶ H} {Z : SubgroupFunctor H} {K : Subgroup (WidePoints H)}
    (L : LiftedConjugation.IsAction ρ Z K) {s : S.toGrp ⟶ C}
    (hpre : (torusCentralizer (s ≫ ρ)).comap ρ = SubgroupFunctor.range s)
    (hZ : Z ≤ torusCentralizer (s ≫ ρ)) (b : WidePoints H) (hb : b ∈ K)
    (hc : b ∈ (torusCentralizer (s ≫ ρ)).carrier _) (v : WidePoints S.toGrp) :
    LiftedConjugation ρ Z b (wideMap s v) (wideMap s v) := by
  obtain ⟨_, U, p, k, hf, hs, hp, hk, _⟩ := (L.1 b hb (wideMap s v)).exists
  refine ⟨U, p, k, hf, hs, hp, hk, ?_⟩
  have hm : k ∈ (SubgroupFunctor.range s).carrier U := by
    rw [← hpre]
    let D := torusCentralizer (s ≫ ρ)
    have hd := D.comp_mem p hc
    change k ≫ ρ.hom.hom ∈ D.carrier U
    simpa only [inv_mul_cancel_left, inv_inv] using
      (D.carrier U).inv_mem ((D.carrier U).mul_mem ((D.carrier U).inv_mem hd) (hZ U hk))
  obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hm
  rw [wideMap, affinePointsTarget_apply, ← Category.assoc]
  have e : Commute a (p ≫ v) := mul_comm _ _
  rw [← MonObj.mul_comp, e.eq, MonObj.mul_comp, mul_inv_cancel_right]

namespace AdelicPair

variable (P : AdelicPair R) (ha : LiftedConjugationStatement.{u})

include ha in
theorem stable_fixes_torus (b : WidePoints P.H) (hb : b ∈ (wideMap (P.s ≫ P.t)).range)
    (e : WidePoints R.Ssc.toGrp) :
    LiftedConjugation P.stableCover (SubgroupFunctor.range P.a).centralizer b
      (wideMap R.s e) (wideMap R.s e) := by
  refine (P.stable_action ha).fixes_torus P.stableCover_torus_centralizer ?_ b
    (P.stable_torus_range _ hb) (centralizer_of_range_le P.stable_torus_in_S _ hb) e
  intro U z hz V q a
  apply hz V q
  simpa only [Category.assoc, Grp.comp_hom_hom] using P.stableCover_mem (a ≫ R.s.hom.hom)

include ha in
theorem ambient_fixes_torus (b : WidePoints P.H) (hb : b ∈ (wideMap P.t).range)
    (v : WidePoints R.Tsc.toGrp) :
    LiftedConjugation P.ambientCover (center P.H) b (wideMap R.tsc v) (wideMap R.tsc v) :=
  (P.ambient_action ha).fixes_torus P.ambientCover_torus_centralizer
    (fun _ _ hz V q a => hz V q (a ≫ (R.tsc ≫ P.ambientCover).hom.hom))
    b (Subgroup.mem_top _) (P.ambient_torus_centralized _ hb) v

end AdelicPair
end Langlands.Stabilization.TwistedElliptic
