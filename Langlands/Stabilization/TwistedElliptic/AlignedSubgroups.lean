import Langlands.Stabilization.TwistedElliptic.AlignedPoints
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof

/-! # Comparing the stabilizers, tori and lifted conjugations in two enlargements -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.AdelicPair

open GroupScheme Global Adelic

universe u

variable {F : Type u} [Field F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {R : TorusResolution i}
  {P Q : AdelicPair R} {U V : Over (Spec (CommRingCat.of F))}
  {x : U ⟶ P.H.X} {y : U ⟶ Q.H.X} {g : U ⟶ G.X}

theorem z_le_t (P : AdelicPair R) : SubgroupFunctor.range P.z ≤ SubgroupFunctor.range P.t := by
  rw [← maximalTorusCentralizer F P.H P.reductive P.T P.t P.maxT]
  intro U z hz V p t
  exact P.central U hz V p (t ≫ P.t.hom.hom)

namespace HasPart

theorem mem_iff (h : P.HasPart x g) (H : SubgroupFunctor P.H)
    (hz : SubgroupFunctor.range P.z ≤ H) :
    x ∈ H.carrier U ↔ g ∈ (H.comap P.j).carrier U := by
  have he := mul_mem_cancel_left (hz U h) (y := g ≫ P.j.hom.hom)
  rw [inv_mul_cancel_right] at he
  exact he

theorem stable_iff (h : P.HasPart x g) :
    x ∈ (SubgroupFunctor.range P.a).carrier U ↔ g ∈ (SubgroupFunctor.range i).carrier U := by
  rw [h.mem_iff _ P.contains, P.restrict]

theorem toral_iff (h : P.HasPart x g) :
    x ∈ (SubgroupFunctor.range P.t).carrier U ↔ g ∈ (SubgroupFunctor.range R.t).carrier U := by
  rw [h.mem_iff _ P.z_le_t, P.restrictT]

theorem quotient {t : U ⟶ P.T.toGrp.X} {s : U ⟶ R.T.toGrp.X}
    (h : P.HasPart (t ≫ P.t.hom.hom) (s ≫ R.t.hom.hom)) :
    t ≫ P.v.hom.hom = s ≫ R.v.hom.hom := by
  have hm : t * (s ≫ P.incl.hom.hom)⁻¹ ∈ (SubgroupFunctor.range P.s).carrier U := by
    rw [P.intersection]
    change (t * (s ≫ P.incl.hom.hom)⁻¹) ≫ P.t.hom.hom ∈ (SubgroupFunctor.range P.a).carrier U
    have he : P.incl.hom.hom ≫ P.t.hom.hom = R.t.hom.hom ≫ P.j.hom.hom :=
      congrArg (fun f => f.hom.hom) P.incl_spec
    rw [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, he, ← Category.assoc]
    exact P.contains U h
  have he : P.incl.hom.hom ≫ P.v.hom.hom = R.v.hom.hom :=
    congrArg (fun f => f.hom.hom) P.v_spec
  rwa [← P.quotient.2.2.2, mem_range_kernelι_iff, MonObj.mul_comp, GrpObj.inv_comp,
    Category.assoc, he, mul_inv_eq_one] at hm

theorem commute_iff (h : P.HasPart x g) (b : U ⟶ G.X) :
    Commute x (b ≫ P.j.hom.hom) ↔ Commute g b := by
  let : Mono P.j.hom.hom := P.closedJ.mono_overHom
  have hc := commute_of_mem_center (P.central U h) (b ≫ P.j.hom.hom)
  constructor
  · intro hx
    have e := hc.inv_left.mul_left hx
    rw [mul_inv_rev, inv_inv, inv_mul_cancel_right] at e
    rw [commute_iff_eq, ← cancel_mono P.j.hom.hom, MonObj.mul_comp, MonObj.mul_comp]
    exact e
  · intro hg
    have e : Commute (g ≫ P.j.hom.hom) (b ≫ P.j.hom.hom) := by
      rw [commute_iff_eq, ← MonObj.mul_comp, ← MonObj.mul_comp, hg.eq]
    simpa only [inv_mul_cancel_right] using hc.mul_left e

end HasPart

namespace Aligned

theorem stable (h : Aligned P Q x y) (hx : x ∈ (SubgroupFunctor.range P.a).carrier U) :
    y ∈ (SubgroupFunctor.range Q.a).carrier U := by
  let : Mono Q.a.hom.hom := Q.closedA.mono_overHom
  obtain ⟨V, p, hf, hs, hl, g, hg⟩ := P.local_part x
  apply SubgroupFunctor.isFppfLocal_range Q.a _ _ p hf hs hl
  exact ((h p g).mp hg).stable_iff.mpr (hg.stable_iff.mp ((SubgroupFunctor.range P.a).comp_mem p hx))

theorem toral (h : Aligned P Q x y) (hx : x ∈ (SubgroupFunctor.range P.t).carrier U) :
    y ∈ (SubgroupFunctor.range Q.t).carrier U := by
  let : Mono Q.t.hom.hom := Q.maxT.2.1.mono_overHom
  obtain ⟨V, p, hf, hs, hl, g, hg⟩ := P.local_part x
  apply SubgroupFunctor.isFppfLocal_range Q.t _ _ p hf hs hl
  exact ((h p g).mp hg).toral_iff.mpr (hg.toral_iff.mp ((SubgroupFunctor.range P.t).comp_mem p hx))

theorem quotient {t : U ⟶ P.T.toGrp.X} {s : U ⟶ Q.T.toGrp.X}
    (h : Aligned P Q (t ≫ P.t.hom.hom) (s ≫ Q.t.hom.hom)) :
    t ≫ P.v.hom.hom = s ≫ Q.v.hom.hom := by
  obtain ⟨V, p, hf, hs, hl, g, hg⟩ := P.local_part (t ≫ P.t.hom.hom)
  have hg' := (h p g).mp hg
  rw [← Category.assoc] at hg hg'
  obtain ⟨r, hr⟩ := SubgroupFunctor.mem_range.mp (hg.toral_iff.mp ⟨_, rfl⟩)
  rw [← hr] at hg hg'
  have : Epi p := Over.epi_of_epi_left p
  apply (cancel_epi p).mp
  rw [← Category.assoc, ← Category.assoc, hg.quotient, hg'.quotient]

theorem commute_j (h : Aligned P Q x y) (b : U ⟶ G.X) (hx : Commute x (b ≫ P.j.hom.hom)) :
    Commute y (b ≫ Q.j.hom.hom) := by
  obtain ⟨V, p, hf, hs, hl, g, hg⟩ := P.local_part x
  have : Epi p := Over.epi_of_epi_left p
  have e := congrArg (p ≫ ·) hx.eq
  rw [MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc] at e
  rw [commute_iff_eq, ← cancel_epi p, MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc]
  exact (((h p g).mp hg).commute_iff _).mpr ((hg.commute_iff _).mp e)

theorem commute_of_tests (h : Aligned P Q x y) (b : U ⟶ Q.H.X)
    (hx : ∀ (V : Over (Spec (CommRingCat.of F))) (p : V ⟶ U) (g : V ⟶ G.X),
      Q.HasPart (p ≫ b) g → Commute (p ≫ x) (g ≫ P.j.hom.hom)) : Commute y b := by
  obtain ⟨V, p, hf, hs, hl, g, hg⟩ := Q.local_part b
  have : Epi p := Over.epi_of_epi_left p
  have e := (h.pull p).commute_j g (hx V p g hg)
  have hc := (commute_of_mem_center (Q.central V hg) (p ≫ y)).symm
  rw [commute_iff_eq, ← cancel_epi p, MonObj.comp_mul, MonObj.comp_mul]
  simpa only [inv_mul_cancel_right] using (hc.mul_right e).eq

theorem central (h : Aligned P Q x y) (hx : x ∈ (center P.H).carrier U) :
    y ∈ (center Q.H).carrier U := by
  intro V p b
  apply (h.pull p).commute_of_tests b
  intro W q g _
  rw [← Category.assoc]
  exact hx W (q ≫ p) _

theorem centralizes (h : Aligned P Q x y)
    (hx : x ∈ (SubgroupFunctor.range P.a).centralizer.carrier U) :
    y ∈ (SubgroupFunctor.range Q.a).centralizer.carrier U := by
  intro V p b hb
  apply (h.pull p).commute_of_tests b
  intro W q g hg
  rw [← Category.assoc]
  exact hx W (q ≫ p) _ ((P.hasPart_j g).stable_iff.mpr
    (hg.stable_iff.mp ((SubgroupFunctor.range Q.a).comp_mem q hb)))

variable [NumberField F] {b : WidePoints P.H} {b' : WidePoints Q.H}

theorem gal (h : Aligned P Q b b') (σ : Gal F) :
    Aligned P Q (action P.H σ b) (action Q.H σ b') :=
  h.pull ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (sigma σ)).op)

theorem presents (h : Aligned P Q b b') {c : AdelicCoset i} (hc : P.Presents c b) :
    Q.Presents c b' := by
  intro U p g
  have he := (of_j P Q g).mul (h.pull p).inv
  exact (hc U p g).trans ⟨he.stable, he.symm.stable⟩

theorem lifted_ambient (h : Aligned P Q b b') {X Y : WidePoints R.CG}
    (hc : LiftedConjugation P.ambientCover (center P.H) b X Y) :
    LiftedConjugation Q.ambientCover (center Q.H) b' X Y := by
  obtain ⟨U, p, k, hf, hs, hl, hz, he⟩ := hc
  refine ⟨U, p, k, hf, hs, hl, ?_, he⟩
  have hk : Aligned P Q (k ≫ P.ambientCover.hom.hom) (k ≫ Q.ambientCover.hom.hom) := by
    simp only [ambientCover, Grp.comp_hom_hom, ← Category.assoc]
    exact of_j P Q _
  exact ((h.pull p).mul hk.inv).central hz

theorem lifted_stable (h : Aligned P Q b b') {X Y : WidePoints R.CI}
    (hc : LiftedConjugation P.stableCover (SubgroupFunctor.range P.a).centralizer b X Y) :
    LiftedConjugation Q.stableCover (SubgroupFunctor.range Q.a).centralizer b' X Y := by
  obtain ⟨U, p, k, hf, hs, hl, hz, he⟩ := hc
  refine ⟨U, p, k, hf, hs, hl, ?_, he⟩
  have hk : Aligned P Q (k ≫ P.stableCover.hom.hom) (k ≫ Q.stableCover.hom.hom) := by
    simp only [stableCover, ambientCover, Grp.comp_hom_hom, ← Category.assoc]
    exact of_j P Q _
  exact ((h.pull p).mul hk.inv).centralizes hz

end Aligned
end Langlands.Stabilization.TwistedElliptic.AdelicPair
