import Langlands.Stabilization.TwistedElliptic.CriterionProductCoset
import Langlands.Stabilization.TwistedElliptic.TorusResolutionExact
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent

/-! # Returning to the original group in the Langlands criterion -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.Enlargement

open GroupScheme Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
  {R : TorusResolution M.i} (P : Enlargement M R)

/-- Split an enlarged point locally along the defining central product. -/
theorem local_factors {U : Over (Spec (CommRingCat.of F))} (x : U ⟶ P.H.X) :
    ∃ (V : Over (Spec (CommRingCat.of F))) (a : V ⟶ U)
      (z : V ⟶ P.Z.toGrp.X) (g : V ⟶ L.group.X),
      Flat a.left ∧ Surjective a.left ∧ LocallyOfFinitePresentation a.left ∧
      a ≫ x = (z ≫ P.z.hom.hom) * (g ≫ P.j.hom.hom) := by
  let f := subgroupMultiplication P.z P.j
  have : Flat f.left := P.flat
  have : Surjective f.left := P.surjective
  have : LocallyOfFinitePresentation f.left := P.presentation
  let V := Over.mk (pullback.fst x.left f.left ≫ U.hom)
  let a : V ⟶ U := Over.homMk (pullback.fst x.left f.left) rfl
  let y : V ⟶ _ := Over.homMk (pullback.snd x.left f.left) (by
    rw [← Over.w f, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w x]
    rfl)
  have hy : a ≫ x = y ≫ f := Over.OverMorphism.ext pullback.condition
  refine ⟨V, a, y ≫ CartesianMonoidalCategory.fst _ _, y ≫ CartesianMonoidalCategory.snd _ _,
    ?_, ?_, ?_, ?_⟩
  · change Flat (pullback.fst _ _)
    infer_instance
  · change Surjective (pullback.fst _ _)
    infer_instance
  · change LocallyOfFinitePresentation (pullback.fst _ _)
    infer_instance
  · rw [hy, ← comp_subgroupMultiplication, CartesianMonoidalCategory.lift_comp_fst_snd]

/-- Conjugation by an enlarged point preserves the original subgroup,
including on tests on which the central product need not split. -/
theorem normal_j : (SubgroupFunctor.range P.j).IsNormal := by
  intro U x y _ hy
  obtain ⟨g, rfl⟩ := SubgroupFunctor.mem_range.mp hy
  obtain ⟨V, a, z, v, hflat, hsurj, hfp, ha⟩ := P.local_factors x
  have : Mono P.j.hom.hom := P.closedJ.mono_overHom
  apply SubgroupFunctor.mem_range_of_comp_mem_range P.j a
  refine SubgroupFunctor.mem_range.mpr ⟨v * (a ≫ g) * v⁻¹, ?_⟩
  have hz : z ≫ P.z.hom.hom ∈ (center P.H).carrier V := P.central _ ⟨z, rfl⟩
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ha,
    MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc,
    mul_inv_rev, ← mul_assoc, mul_assoc (z ≫ P.z.hom.hom),
    mul_assoc (z ≫ P.z.hom.hom), (commute_of_mem_center hz _).eq, mul_inv_cancel_right]

/-- A lift of the geometric difference in `V` determines a stable torus
correction over the geometric adeles. -/
theorem exists_torus_correction {t : WidePoints P.T.toGrp} {t' : WidePoints R.T.toGrp}
    {v₀ : Geom R.V.toGrp}
    (h : wideMap P.v t = wideMap R.v t' * diagonal R.V.toGrp v₀) :
    ∃ (a : WidePoints P.S.toGrp) (t₀ : Geom R.T.toGrp),
      GaloisH1.onPoints R.v t₀ = v₀ ∧
      t = wideMap P.s a * wideMap P.incl (t' * diagonal R.T.toGrp t₀) := by
  obtain ⟨t₀, ht₀⟩ := (R.geometricExact (AlgebraicClosure F)).1 v₀
  let y := wideMap P.incl (t' * diagonal R.T.toGrp t₀)
  have hy : wideMap P.v t = wideMap P.v y := by
    dsimp only [y]
    rw [← wideMap_comp, P.v_spec, map_mul, wideMap_diagonal]
    exact h.trans (congrArg (fun c => wideMap R.v t' * diagonal R.V.toGrp c) ht₀.symm)
  have hker : t * y⁻¹ ∈ (SubgroupFunctor.range P.s).carrier _ := by
    rw [← P.quotient.2.2.2, mem_range_kernelι_iff]
    change wideMap P.v (t * y⁻¹) = 1
    rw [map_mul, map_inv, hy, mul_inv_cancel]
  obtain ⟨a, ha⟩ := SubgroupFunctor.mem_range.mp hker
  exact ⟨a, t₀, ht₀, (eq_mul_inv_iff_mul_eq.mp (show wideMap P.s a = t * y⁻¹ from ha)).symm⟩

/-- The stable torus maps into the enlarged stable subgroup. -/
theorem stableTorus_mem (a : WidePoints P.S.toGrp) :
    wideMap P.stableTorus a ∈ (wideMap P.i).range := by
  have ha : wideMap P.s a ∈ (SubgroupFunctor.range P.s).carrier _ := ⟨a, rfl⟩
  rw [P.intersection, SubgroupFunctor.mem_comap] at ha
  rw [stableTorus, wideMap_comp]
  exact ha

variable {P} {D : TwistedInnerForm θ L} {x : WidePoints P.H}

/-- Removing the stable torus component puts the transporter in the
original group. -/
theorem Factorization.corrected_mem_range (A : P.Factorization D x)
    {a : WidePoints P.S.toGrp} {t' : WidePoints R.T.toGrp}
    (ht : A.t = wideMap P.s a * wideMap P.incl t') :
    (wideMap P.stableTorus a)⁻¹ * x ∈ (wideMap P.j).range := by
  have hX : wideMap P.ambientCover A.X ∈ (SubgroupFunctor.range P.j).carrier _ := by
    rw [ambientCover, ← Category.assoc, wideMap_comp]
    exact ⟨_, rfl⟩
  have hn := P.normal_j _ (wideMap P.stableTorus a)⁻¹ _ (Subgroup.mem_top _) hX
  rw [inv_inv] at hn
  rw [A.point_eq, ht, map_mul, ← wideMap_comp P.incl, P.incl_spec, wideMap_comp,
    ← wideMap_comp P.s, ← mul_assoc, ← mul_assoc]
  exact (wideMap P.j).range.mul_mem hn ⟨_, rfl⟩

variable (P)

/-- The image in the central product of a central geometric point
commutes with every geometric adelic point. -/
theorem commute_constantPoint {c : Geom L.group} (hc : IsCentralPoint c)
    (x : WidePoints P.H) : Commute (P.constantPoint c) x := by
  obtain ⟨V, a, z, g, hflat, hsurj, hfp, ha⟩ := P.local_factors x
  have : Epi a := Over.epi_of_epi_left _
  apply (cancel_epi a).mp
  rw [MonObj.comp_mul, MonObj.comp_mul, ha]
  have hz : z ≫ P.z.hom.hom ∈ (center P.H).carrier V := P.central _ ⟨z, rfl⟩
  refine (Commute.mul_right (commute_of_mem_center hz _).symm ?_).eq
  change Commute (a ≫ diagonal L.group c ≫ P.j.hom.hom) (g ≫ P.j.hom.hom)
  have hg : Commute (a ≫ diagonal L.group c) g := by
    rw [diagonal, Lie.affineMap_apply, ← Category.assoc]
    exact hc _ _ g
  rw [← Category.assoc]
  have he := congrArg (fun b => b ≫ P.j.hom.hom) hg.eq
  simp only [MonObj.mul_comp] at he
  exact he

/-- Project a lifted conjugation through the ambient cover. -/
theorem project_ambient_conj {h : WidePoints P.H} {a b : WidePoints R.CG}
    (hl : LiftedConjugation P.ambientCover (center P.H) h a b) :
    wideMap P.ambientCover b = h * wideMap P.ambientCover a * h⁻¹ := by
  obtain ⟨V, p, k, hflat, hsurj, hfp, hc, he⟩ := hl
  have : Epi p := Over.epi_of_epi_left _
  apply (cancel_epi p).mp
  simp only [wideMap, affinePointsTarget_apply, MonObj.comp_mul, GrpObj.comp_inv,
    ← Category.assoc, he, MonObj.mul_comp, GrpObj.inv_comp]
  have hh := (commute_of_mem_center hc
    ((k ≫ P.ambientCover.hom.hom) * ((p ≫ a) ≫ P.ambientCover.hom.hom) *
      (k ≫ P.ambientCover.hom.hom)⁻¹)).eq
  calc
    _ = (p ≫ h) * (k ≫ P.ambientCover.hom.hom)⁻¹ *
        ((k ≫ P.ambientCover.hom.hom) * ((p ≫ a) ≫ P.ambientCover.hom.hom) *
          (k ≫ P.ambientCover.hom.hom)⁻¹) *
        ((p ≫ h) * (k ≫ P.ambientCover.hom.hom)⁻¹)⁻¹ := by rw [hh, mul_inv_cancel_right]
    _ = _ := by group

end Langlands.Stabilization.TwistedElliptic.Enlargement
