import Langlands.Stabilization.TwistedElliptic.TransporterInputs
import Langlands.Stabilization.TwistedElliptic.CriterionOriginal

/-! # Central points of the auxiliary group and the enlargement -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}

/-- Commutation with the geometric stable points extends to the full
stable model on all schemes over the algebraic closure. -/
theorem StableModel.mem_centralizer_of_centerJ (M : StableModel L q)
    {b : Geom L.group} (hb : b ∈ L.centerJ q) :
    b ∈ (SubgroupFunctor.range M.i).centralizer.carrier
      ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (AlgebraicClosure F)))) := by
  let K := AlgebraicClosure F
  let I := overClosure M.I
  let H := overClosure L.group
  let i : I ⟶ H := (GroupScheme.baseChange (toAlgebraicClosure F)).map M.i
  let c := (geomEquiv L.group).symm b
  have : Smooth I.X.hom := inferInstanceAs
    (Smooth (Limits.pullback.snd M.I.X.hom (toAlgebraicClosure F)))
  have : IsReduced I.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K I.X.left I.X.hom
  have : IsAffineHom H.X.hom := L.reductiveClosure.isAffineHom
  have he : H.constantPoint c I.X * i.hom.hom = i.hom.hom * H.constantPoint c I.X := by
    apply hom_ext_rationalPoints
    intro t
    simp only [MonObj.comp_mul, constantPoint_naturality, constantPoint_self]
    have ht : t ≫ i.hom.hom ∈ (SubgroupFunctor.range (L.stableInclusion q)).carrier _ := by
      rw [← M.geometric]
      exact SubgroupFunctor.mem_range.mpr ⟨t, rfl⟩
    have hI : geomEquiv L.group (t ≫ i.hom.hom) ∈ L.I q := ⟨_, ht, rfl⟩
    apply (geomEquiv L.group).injective
    rw [map_mul, map_mul, show geomEquiv L.group c = b from MulEquiv.apply_symm_apply _ _]
    exact (QuasiSplitChart.commute_I_of_centerJ hb hI).eq
  intro U f g hg
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hg
  let V : Over (Spec (CommRingCat.of K)) := Over.mk f.left
  let W := (Over.map (toAlgebraicClosure F)).obj V
  let e : W ⟶ U := Over.homMk (𝟙 U.left) ((Category.id_comp U.hom).trans (Over.w f).symm)
  let t := (baseChangePointsEquiv (toAlgebraicClosure F) M.I V).symm (e ≫ y)
  have ht := congrArg (fun a => t ≫ a) he
  simp only [MonObj.comp_mul] at ht
  rw [H.constantPoint_naturality c t] at ht
  have hc : baseChangePointsEquiv (toAlgebraicClosure F) L.group V (H.constantPoint c V) =
      e ≫ f ≫ b := by
    conv_rhs => rw [← (geomEquiv L.group).apply_symm_apply b]
    apply Over.OverMorphism.ext
    rw [baseChangePointsEquiv_left]
    simp only [geomEquiv, Over.comp_left, constantPoint, Over.homMk_left, e,
      GaloisPointComparison.baseChangeCoeffEquiv_left]
    rfl
  have h := congrArg (baseChangePointsEquiv (toAlgebraicClosure F) L.group V) ht
  simp only [map_mul, hc, i, baseChangePointsEquiv_comp, t, MulEquiv.apply_symm_apply,
    Category.assoc] at h
  rw [← MonObj.comp_mul, ← MonObj.comp_mul] at h
  unfold Commute SemiconjBy
  apply Over.OverMorphism.ext
  apply (cancel_epi (𝟙 U.left)).mp
  exact congrArg CommaMorphism.left h

/-- A point centralizing the inverse image of a subgroup centralizes
that subgroup in the enlargement if it contains the added torus. -/
theorem Enlargement.centralizer_of_comap (P : Enlargement M R)
    (A : SubgroupFunctor P.H) (hz : SubgroupFunctor.range P.z ≤ A)
    {U : Over (Spec (CommRingCat.of F))} {x : U ⟶ L.group.X}
    (hx : x ∈ (A.comap P.j).centralizer.carrier U) :
    x ≫ P.j.hom.hom ∈ A.centralizer.carrier U := by
  intro V f y hy
  obtain ⟨W, p, z, g, hf, hs, hl, he⟩ := P.local_factors y
  have hz' : z ≫ P.z.hom.hom ∈ (SubgroupFunctor.range P.z).carrier W := ⟨z, rfl⟩
  have hg : g ∈ (A.comap P.j).carrier W := by
    have h := A.comp_mem p hy
    rw [he] at h
    exact (mul_mem_cancel_left (hz W hz')).mp h
  have hcomm : Commute (p ≫ f ≫ x ≫ P.j.hom.hom) (g ≫ P.j.hom.hom) := by
    unfold Commute SemiconjBy
    simpa only [MonObj.mul_comp, Category.assoc] using
      congrArg (fun t => t ≫ P.j.hom.hom) (hx W (p ≫ f) g hg).eq
  have h := (commute_of_mem_center (P.central W hz') _).symm.mul_right hcomm
  rw [← he] at h
  unfold Commute SemiconjBy
  apply Over.OverMorphism.ext
  rw [← cancel_epi p.left]
  have heq : p ≫ ((f ≫ x ≫ P.j.hom.hom) * y) = p ≫ (y * (f ≫ x ≫ P.j.hom.hom)) := by
    rw [MonObj.comp_mul, MonObj.comp_mul, h.eq]
  exact congrArg CommaMorphism.left heq

/-- Centrality and torus membership for the geometric factors of the
transporter cochain. -/
theorem enlargementCentre : EnlargementCentreStatement.{u} := by
  intro F _ _ L q M R P
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have h : diagonal L.group z ∈ (center L.group).carrier _ :=
      (center L.group).comp_mem _ hz
    have ht := P.centralizer_of_comap ⊤ (fun _ {_} _ => Subgroup.mem_top _)
      (x := diagonal L.group z)
      (fun V f g _ => mem_center.mp h V f g)
    exact mem_center.mpr fun V f g => ht V f g (Subgroup.mem_top _)
  · intro b hb
    apply SubgroupFunctor.mem_range.mp
    rw [R.centralizes]
    intro V f g hg
    exact M.mem_centralizer_of_centerJ hb V f g hg.1
  · intro b hb
    apply P.centralizer_of_comap _ P.contains (x := diagonal L.group b)
    rw [P.restrict]
    exact (SubgroupFunctor.range M.i).centralizer.comp_mem _ (M.mem_centralizer_of_centerJ hb)

end Langlands.Stabilization.TwistedElliptic
