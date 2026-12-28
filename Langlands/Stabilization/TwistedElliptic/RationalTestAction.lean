import Langlands.Stabilization.TwistedElliptic.RationalBasePointProof
import Langlands.Stabilization.TwistedElliptic.RationalTestMaps

/-! # Transporter tests and lifted actions on matching enlarged points -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Global TorusResolution Centralizer GaloisH1

universe u

variable {F : Type u} [Field F] [NumberField F]
    {G I : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
    {i : I ⟶ G} {T : TorusResolution i} {Q : AdelicPair T}
    {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
    {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i} {P : Enlargement M R}
    {e : Geom G → Geom L.group} {A : T.Alignment R e}
    {w : Geom L.group}

namespace TorusResolution.Alignment.TestMaps

variable (N : A.TestMaps D w)

private theorem mem_coset {K : Type*} [Group K] {S : Subgroup K} {k h w b c y z : K}
    (hk : k ∈ S) (hh : h = k * w) (hb : b = h * c * h⁻¹) (hz : z = y * h) :
    b * y⁻¹ ∈ S ↔ w * c * z⁻¹ ∈ S := by
  simp only [hb, hz, hh, mul_inv_rev, mul_assoc, mul_mem_cancel_left hk]

private theorem local_test {x : WidePoints Q.H} {y : WidePoints P.H}
    (h : N.group.Matches Q P.toAdelicPair (𝟙 _) x y) (c : AdelicCoset i) (hc : Q.Presents c x) :
    ∀ {U : Over (Spec (CommRingCat.of F))} (v : U ⟶ geomAdelicSpec F) (a : U ⟶ G.X),
    a ∈ c.sections U (v ≫ AdelicPair.scalarExtension F) ↔
      (N.group.atTest v a ≫ P.j.hom.hom) * (v ≫ y)⁻¹ ∈ (SubgroupFunctor.range P.i).carrier U := by
  intro U v a
  have hp := h.pull v
  rw [Category.comp_id] at hp
  have hs := ((TestIso.Matches.of_j N.subgroup Q P.toAdelicPair v a).mul N.subgroup hp.inv).stable
    N.subgroup
  exact (hc _ v a).trans hs

private theorem translate_test {U : Over (Spec (CommRingCat.of F))} (v : U ⟶ geomAdelicSpec F)
    (a : U ⟶ G.X) (b : U ⟶ L.group.X) (y : WidePoints P.H)
    (ha : N.group.atTest v a = (v ≫ diagonal L.group (onPoints M.i A.k * w)) * b *
      (v ≫ diagonal L.group (onPoints M.i A.k * w))⁻¹) :
    (N.group.atTest v a ≫ P.j.hom.hom) * (v ≫ y)⁻¹ ∈ (SubgroupFunctor.range P.i).carrier U ↔
      (v ≫ P.constantPoint w) * (b ≫ P.j.hom.hom) *
        (v ≫ (y * P.constantPoint (onPoints M.i A.k * w)))⁻¹ ∈
          (SubgroupFunctor.range P.i).carrier U := by
  have hk : P.constantPoint (onPoints M.i A.k) ∈ (SubgroupFunctor.range P.i).carrier _ := by
    apply (P.toAdelicPair.hasPart_j (diagonal L.group (onPoints M.i A.k))).stable_iff.mpr
    exact ⟨diagonal M.I A.k, wideMap_diagonal M.i A.k⟩
  have he : N.group.atTest v a ≫ P.j.hom.hom =
      (v ≫ P.constantPoint (onPoints M.i A.k * w)) * (b ≫ P.j.hom.hom) *
      (v ≫ P.constantPoint (onPoints M.i A.k * w))⁻¹ := by
    rw [ha, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp]
    simp only [Category.assoc]
    rfl
  exact mem_coset ((SubgroupFunctor.range P.i).comp_mem v hk)
    (h := v ≫ P.constantPoint (onPoints M.i A.k * w)) (w := v ≫ P.constantPoint w)
    (y := v ≫ y) (by rw [map_mul, MonObj.comp_mul]) he
    (MonObj.comp_mul v y (P.constantPoint (onPoints M.i A.k * w)))

private theorem corresponds {x : WidePoints Q.H} {y : WidePoints P.H}
    (h : N.group.Matches Q P.toAdelicPair (𝟙 _) x y) (c : AdelicCoset i) (hc : Q.Presents c x) :
    P.Corresponds D w c (y * P.constantPoint (onPoints M.i A.k * w)) := by
  intro U u a
  let v := (Over.map (toAlgebraicClosure F)).map u ≫
    (Lie.affineBaseTestIso F (AlgebraicClosure F) (GeomAdeles F)).hom
  exact (N.local_test h c hc v a).trans (N.translate_test v a (Enlargement.psi D a) y
    (N.translate u a))

section Pair

variable {P : AdelicPair R}

private theorem cover (Q : AdelicPair T) (P : AdelicPair R) (X : WidePoints T.CG) :
    N.group.Matches Q P (𝟙 _) (wideMap Q.ambientCover X)
      (wideMap P.ambientCover (N.covers.ambient X)) := by
  have h := TestIso.Matches.of_j N.subgroup Q P (𝟙 _) (X ≫ (T.πG ≫ T.dG).hom.hom)
  rw [N.squareG] at h
  change N.group.Matches Q P (𝟙 _) (X ≫ Q.ambientCover.hom.hom)
    (N.ambient.atTest (𝟙 _) X ≫ P.ambientCover.hom.hom)
  simpa only [AdelicPair.ambientCover, Grp.comp_hom_hom, Category.assoc] using h

private theorem ambientAct {t : WidePoints Q.T.toGrp} {t' : WidePoints P.T.toGrp}
    (h : N.group.Matches Q P (𝟙 _) (wideMap Q.t t) (wideMap P.t t')) (X : WidePoints R.CG) :
    (P.ambient_action liftedConjugation).act (wideMap P.t t') (Subgroup.mem_top _) X =
      N.covers.ambientAct Q t X := by
  obtain ⟨Y, rfl⟩ := N.covers.ambient.surjective X
  rw [Covers.ambientAct, LiftedConjugation.IsAction.push_apply]
  apply (P.ambient_action liftedConjugation).of_rel
  have ha := (Q.ambient_action liftedConjugation).spec (wideMap Q.t t) (Subgroup.mem_top _) Y
  conv at ha => arg 1; unfold AdelicPair.ambientCover; rw [← Category.assoc]
  have hl := h.lifted N.subgroup N.squareG (Z' := center P.H) (fun hm => hm.central) ha
  rw [Category.assoc] at hl
  exact hl

private theorem stableAct {s : WidePoints Q.S.toGrp} {s' : WidePoints P.S.toGrp}
    (h : N.group.Matches Q P (𝟙 _) (wideMap (Q.s ≫ Q.t) s) (wideMap (P.s ≫ P.t) s'))
    (X : WidePoints R.CI) :
    (P.stable_action liftedConjugation).act _ (P.torus_mem s') X = N.covers.stableAct Q s X := by
  obtain ⟨Y, rfl⟩ := N.covers.stable.surjective X
  rw [Covers.stableAct, LiftedConjugation.IsAction.push_apply]
  apply (P.stable_action liftedConjugation).of_rel
  have ha := (Q.stable_action liftedConjugation).spec _ (Q.torus_mem s) Y
  conv at ha =>
    arg 1
    unfold AdelicPair.stableCover AdelicPair.ambientCover
    rw [← Category.assoc T.πG, ← Category.assoc]
  have hl := h.lifted N.subgroup (N.squareG.comp N.squareI)
    (Z' := (SubgroupFunctor.range P.a).centralizer) (fun hm => hm.centralizes N.subgroup) ha
  simp only [Category.assoc] at hl
  exact hl

private theorem exists_torus (Q : AdelicPair T) (P : AdelicPair R) (t : WidePoints Q.T.toGrp) :
    ∃ t', N.group.Matches Q P (𝟙 _) (wideMap Q.t t) (wideMap P.t t') := by
  obtain ⟨y, hy⟩ := N.group.exists_match Q P N.subgroup (wideMap Q.t t)
  obtain ⟨t', rfl⟩ := SubgroupFunctor.mem_range.mp (hy.toral N.squareT ⟨t, rfl⟩)
  exact ⟨t', hy⟩

private theorem stable_torus (s : WidePoints Q.S.toGrp) (y : WidePoints P.H)
    (h : N.group.Matches Q P (𝟙 _) (wideMap (Q.s ≫ Q.t) s) y) :
    ∃ s', y = wideMap (P.s ≫ P.t) s' := by
  have hs := (Q.mem_stableTorus_iff (x := wideMap (Q.s ≫ Q.t) s)).mp ⟨s, rfl⟩
  obtain ⟨s', he⟩ := SubgroupFunctor.mem_range.mp (P.mem_stableTorus_iff.mpr
    ⟨(h.stable N.subgroup).mp hs.1, h.toral N.squareT hs.2⟩)
  exact ⟨s', he.symm⟩

private theorem quotient_eq (t : WidePoints Q.T.toGrp) (t' : WidePoints P.T.toGrp)
    (h : N.group.Matches Q P (𝟙 _) (wideMap Q.t t) (wideMap P.t t')) :
    wideMap P.v t' = atWide A.c.hom (wideMap Q.v t) := by
  rw [← N.onV]
  exact TestIso.Matches.quotient (s := t) (t := t') h N.squareT N.squareV

end Pair

/-- The same comparison works for any choices of the two enlargements. -/
def matching (Q : AdelicPair T) (P : Enlargement M R) :
    N.covers.Matching Q P D w (P.constantPoint (onPoints M.i A.k * w)) where
  rel := N.group.Matches Q P.toAdelicPair (𝟙 _)
  mul h h' := h.mul N.subgroup h'
  inv h := h.inv
  gal h σ := by
    rw [RationalGeometric.discrepancy]
    exact h.gal σ _ (N.gal σ)
  cover := N.cover Q P.toAdelicPair
  torus := N.exists_torus Q P.toAdelicPair
  stable := N.stable_torus (Q := Q) (P := P.toAdelicPair)
  quotient := N.quotient_eq (Q := Q) (P := P.toAdelicPair)
  ambientAct _ _ h := N.ambientAct h
  stableAct _ _ h := N.stableAct h
  corresponds h := N.corresponds h

end TorusResolution.Alignment.TestMaps

end Langlands.Stabilization.TwistedElliptic
