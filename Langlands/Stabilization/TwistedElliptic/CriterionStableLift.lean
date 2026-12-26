import Langlands.Stabilization.TwistedElliptic.CriterionCochains
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.SimplyConnected.CoverPreimageToolkit
import Langlands.GroupScheme.CentralIsogeny.TorusCentralizerReflection

/-! # Changing a stable lift by a torus point -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
  {R : TorusResolution M.i}

namespace Enlargement

variable (P : Enlargement M R)

theorem stableCover_factor :
    P.stableCover = R.πI ≫ R.dI ≫ identityComponentι M.I ≫ M.i ≫ P.j := by
  unfold stableCover ambientCover
  rw [← Category.assoc R.πG, ← Category.assoc R.lift, R.square]
  simp only [Category.assoc]

theorem stableCover_torus :
    R.s ≫ P.stableCover = R.f ≫ R.r ≫ P.incl ≫ P.t := by
  unfold stableCover ambientCover
  rw [P.incl_spec, ← Category.assoc R.r, R.r_spec]
  simp only [Category.assoc]
  rw [← Category.assoc R.f, R.f_spec, Category.assoc]

theorem stableCover_mem {U : Over (Spec (CommRingCat.of F))} (k : U ⟶ R.CI.X) :
    k ≫ P.stableCover.hom.hom ∈ (SubgroupFunctor.range P.i).carrier U := by
  rw [P.stableCover_factor]
  have h : k ≫ (R.πI ≫ R.dI ≫ identityComponentι M.I ≫ M.i).hom.hom ∈
      (SubgroupFunctor.range M.i).carrier U := by
    refine SubgroupFunctor.mem_range.mpr ⟨k ≫ (R.πI ≫ R.dI ≫ identityComponentι M.I).hom.hom, ?_⟩
    simp only [Grp.comp_hom_hom, Category.assoc]
  rw [← P.restrict] at h
  change (k ≫ (R.πI ≫ R.dI ≫ identityComponentι M.I ≫ M.i).hom.hom) ≫ P.j.hom.hom ∈
    (SubgroupFunctor.range P.i).carrier U at h
  simpa only [Grp.comp_hom_hom, Category.assoc] using h

theorem stableCover_torus_centralizer :
    (torusCentralizer (R.s ≫ P.stableCover)).comap P.stableCover = SubgroupFunctor.range R.s := by
  let d := R.dI ≫ identityComponentι M.I ≫ M.i ≫ P.j
  have : Mono R.dI.hom.hom := R.coverI.isDerivedSubgroup.isRepresentedBy.1
  have : Mono (identityComponentι M.I).hom.hom := Over.mono_of_mono_left _
  have : Mono M.i.hom.hom.left := M.closed.mono
  have : Mono P.j.hom.hom.left := P.closedJ.mono
  have : Mono M.i.hom.hom := Over.mono_of_mono_left _
  have : Mono P.j.hom.hom := Over.mono_of_mono_left _
  have : Mono d.hom.hom := by
    simp only [d, Grp.comp_hom_hom]
    infer_instance
  have hi := R.coverI.isSimplyConnectedCover
  rw [P.stableCover_factor, ← Category.assoc R.s R.πI]
  rw [SubgroupFunctor.comap_comp R.πI d]
  rw [torusCentralizer_comp_comap_of_mono, hi.isCentralIsogeny.torusCentralizer_comap R.maxSsc.1]
  exact maximalTorusCentralizer F R.CI hi.isSimplyConnected.isSemisimple.isConnectedReductive
    R.Ssc R.s R.maxSsc

/-- A lift of a stable torus point modulo the centralizer of the stable
group belongs to the stable simply connected torus, on the given test. -/
theorem mem_torus_of_stable_lift {U : Over (Spec (CommRingCat.of F))}
    {k : U ⟶ R.CI.X} {s : U ⟶ P.S.toGrp.X}
    (h : (s ≫ P.stableTorus.hom.hom) * (k ≫ P.stableCover.hom.hom)⁻¹ ∈
      (SubgroupFunctor.range P.i).centralizer.carrier U) :
    k ∈ (SubgroupFunctor.range R.s).carrier U := by
  rw [← P.stableCover_torus_centralizer]
  let C := torusCentralizer (R.s ≫ P.stableCover)
  have h₁ : (s ≫ P.stableTorus.hom.hom) * (k ≫ P.stableCover.hom.hom)⁻¹ ∈ C.carrier U := by
    intro V f a
    apply h V f
    simpa only [Category.assoc, Grp.comp_hom_hom] using
      P.stableCover_mem (a ≫ R.s.hom.hom)
  have h₂ : s ≫ P.stableTorus.hom.hom ∈ C.carrier U := by
    intro V f a
    rw [P.stableCover_torus]
    have hc : Commute ((f ≫ s) ≫ P.s.hom.hom) (a ≫ (R.f ≫ R.r ≫ P.incl).hom.hom) :=
      mul_comm _ _
    unfold Commute SemiconjBy
    have e := congrArg (fun x => x ≫ P.t.hom.hom) hc.eq
    simpa only [stableTorus, MonObj.mul_comp, Category.assoc, Grp.comp_hom_hom] using e
  change k ≫ P.stableCover.hom.hom ∈ C.carrier U
  simpa only [inv_mul_cancel_left, inv_inv] using
    (C.carrier U).inv_mem ((C.carrier U).mul_mem ((C.carrier U).inv_mem h₂) h₁)

end Enlargement

/-- Replace a conjugator `h` by `π(a)⁻¹ h` and the argument `x` by `x b`,
when the lifts of `h` commute with `b` and the error centralizes `π(a)`. -/
theorem LiftedConjugation.adjust
    {C H : GroupScheme (Spec (CommRingCat.of F))} {π : C ⟶ H} {Z : SubgroupFunctor H}
    {h : WidePoints H} {x y : WidePoints C} (hy : LiftedConjugation π Z h x y)
    (a b : WidePoints C)
    (ha : ∀ (U : Over (Spec (CommRingCat.of F))) (v : U ⟶ C.X) (z : U ⟶ H.X),
      z ∈ Z.carrier U → Commute z (v ≫ π.hom.hom))
    (hb : ∀ (U : Over (Spec (CommRingCat.of F)))
      (p : U ⟶ (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (GeomAdeles F))))
      (k : U ⟶ C.X), (p ≫ h) * (k ≫ π.hom.hom)⁻¹ ∈ Z.carrier U → Commute k (p ≫ b)) :
    LiftedConjugation π Z ((wideMap π a)⁻¹ * h) (x * b) (a⁻¹ * (y * b) * a) := by
  obtain ⟨U, p, k, hf, hs, hp, hk, he⟩ := hy
  refine ⟨U, p, (p ≫ a)⁻¹ * k, hf, hs, hp, ?_, ?_⟩
  · have hc := ha U (p ≫ a) _ hk
    rw [MonObj.comp_mul, GrpObj.comp_inv, MonObj.mul_comp, GrpObj.inv_comp,
      wideMap, affinePointsTarget_apply, ← Category.assoc, mul_inv_rev, inv_inv]
    rw [mul_assoc, ← mul_assoc (p ≫ h), ← mul_assoc, hc.inv_right.eq.symm,
      mul_assoc, inv_mul_cancel, mul_one]
    exact hk
  · rw [MonObj.comp_mul, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, he,
      MonObj.comp_mul, mul_inv_rev, inv_inv]
    have hc := hb U p k hk
    rw [mul_assoc _ (k⁻¹), hc.inv_left.eq]
    group

namespace Enlargement

variable (P : Enlargement M R)

theorem adjust_stable_conj {s : WidePoints P.S.toGrp} {x y : WidePoints R.CI}
    (hy : LiftedConjugation P.stableCover (SubgroupFunctor.range P.i).centralizer
      (wideMap P.stableTorus s) x y) (a b : WidePoints R.Ssc.toGrp) :
    LiftedConjugation P.stableCover (SubgroupFunctor.range P.i).centralizer
      ((wideMap P.stableCover (wideMap R.s a))⁻¹ * wideMap P.stableTorus s)
      (x * wideMap R.s b) ((wideMap R.s a)⁻¹ * (y * wideMap R.s b) * wideMap R.s a) := by
  apply hy.adjust
  · intro U v z hz
    simpa only [Category.id_comp] using hz U (𝟙 U) _ (P.stableCover_mem v)
  · intro U p k hk
    rw [wideMap, affinePointsTarget_apply, ← Category.assoc] at hk
    obtain ⟨l, rfl⟩ := SubgroupFunctor.mem_range.mp (P.mem_torus_of_stable_lift hk)
    have h := congrArg (fun t => t ≫ R.s.hom.hom) (mul_comm l (p ≫ b))
    simp only [MonObj.mul_comp] at h
    rw [wideMap, affinePointsTarget_apply, ← Category.assoc]
    exact h

theorem adjust_ambient_conj {h : WidePoints P.H} {x y : WidePoints R.CG}
    (hy : LiftedConjugation P.ambientCover (center P.H) h x y) (a : WidePoints R.CG) :
    LiftedConjugation P.ambientCover (center P.H) ((wideMap P.ambientCover a)⁻¹ * h) x
      (a⁻¹ * y * a) := by
  simpa only [mul_one] using hy.adjust a 1 (fun _ _ _ hz => commute_of_mem_center hz _)
    (fun _ _ _ _ => by rw [MonObj.comp_one]; exact Commute.one_right _)

end Enlargement

end Langlands.Stabilization.TwistedElliptic
