import Langlands.Stabilization.TwistedElliptic.LiftedConjugationStatement
import Langlands.Stabilization.TwistedElliptic.GeomAdelicTorsor
import Langlands.GroupScheme.CocycleTorsor
import Langlands.GroupScheme.SL2CentralExtension.Uniqueness
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction
import Langlands.GroupScheme.Reductive.FiniteCenterBaseChange
import Langlands.GroupScheme.SubgroupFunctor.FppfProductSolvable

/-! # Descent of conjugation through a semisimple group with central kernel -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.LiftedConjugation

open GroupScheme Adelic

universe u

/-- Pull back an fppf morphism of test schemes along an arbitrary point. -/
theorem pullCover {S : Scheme.{u}} {U V W : Over S} (p : V ⟶ U) (a : W ⟶ U)
    (hf : Flat p.left) (hs : Surjective p.left) (hl : LocallyOfFinitePresentation p.left) :
    ∃ (T : Over S) (b : T ⟶ W) (c : T ⟶ V), Flat b.left ∧ Surjective b.left ∧
      LocallyOfFinitePresentation b.left ∧ b ≫ a = c ≫ p := by
  let T := Over.mk (pullback.fst a.left p.left ≫ W.hom)
  let b : T ⟶ W := Over.homMk (pullback.fst a.left p.left) rfl
  let c : T ⟶ V := Over.homMk (pullback.snd a.left p.left) (by
    rw [← Over.w p, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w a]
    rfl)
  refine ⟨T, b, c, ?_, ?_, ?_, Over.OverMorphism.ext pullback.condition⟩
  · change Flat (pullback.fst a.left p.left)
    infer_instance
  · change Surjective (pullback.fst a.left p.left)
    infer_instance
  · change LocallyOfFinitePresentation (pullback.fst a.left p.left)
    infer_instance

variable {F : Type u} [Field F] {C H : GroupScheme (Spec (CommRingCat.of F))}
  {U V : Over (Spec (CommRingCat.of F))} {ρ : C ⟶ H} {Z : SubgroupFunctor H}

/-- Conditions making conjugation independent of lifts of a point modulo `Z`. -/
structure Descent (ρ : C ⟶ H) (Z : SubgroupFunctor H) : Prop where
  semisimple : IsSemisimple C
  kernel : ∀ {U} (x : U ⟶ C.X), x ≫ ρ.hom.hom = 1 → x ∈ (center C).carrier U
  commute : ∀ {U} {z : U ⟶ H.X}, z ∈ Z.carrier U →
    ∀ x : U ⟶ C.X, Commute z (x ≫ ρ.hom.hom)

namespace Descent

variable (D : Descent ρ Z)

include D

private theorem projected {b : U ⟶ H.X} {k : U ⟶ C.X}
    (hk : b * (k ≫ ρ.hom.hom)⁻¹ ∈ Z.carrier U) (x : U ⟶ C.X) :
    (k * x * k⁻¹) ≫ ρ.hom.hom = b * (x ≫ ρ.hom.hom) * b⁻¹ := by
  have h := D.commute hk (k * x * k⁻¹)
  let z := b * (k ≫ ρ.hom.hom)⁻¹
  calc
    _ = z * ((k * x * k⁻¹) ≫ ρ.hom.hom) * z⁻¹ := by rw [h.eq, mul_inv_cancel_right]
    _ = _ := by
      simp only [z, MonObj.mul_comp, GrpObj.inv_comp]
      group

/-- The two conjugations coincide after projection. Their difference is therefore
central, so they agree on commutators, and fppf perfectness gives equality. -/
theorem independent {b : U ⟶ H.X} {k l : U ⟶ C.X}
    (hk : b * (k ≫ ρ.hom.hom)⁻¹ ∈ Z.carrier U)
    (hl : b * (l ≫ ρ.hom.hom)⁻¹ ∈ Z.carrier U) (x : U ⟶ C.X) :
    k * x * k⁻¹ = l * x * l⁻¹ := by
  have h := D.semisimple
  have hx : RelativeDerived.LocallyCommutator x := by
    refine relativeSemisimpleFppfPerfect _ _ h.isConnectedReductive.isReductive ?_ U x
    intro s
    exact ⟨h.isConnectedReductive.baseChange_fieldPoint (GroupScheme.geometricPoint _ s),
      h.hasFiniteCenter.baseChange (GroupScheme.geometricPoint _ s)⟩
  obtain ⟨𝒰, h𝒰⟩ := hx
  apply RelativeDerived.fppfCover_hom_ext 𝒰
  intro j
  let W : Over (Spec (CommRingCat.of F)) := Over.mk (𝒰.f j ≫ U.hom)
  let p : W ⟶ U := Over.homMk (𝒰.f j) rfl
  have hk' : (p ≫ b) * ((p ≫ k) ≫ ρ.hom.hom)⁻¹ ∈ Z.carrier W := by
    simpa only [MonObj.comp_mul, GrpObj.comp_inv, Category.assoc] using Z.comp_mem p hk
  have hl' : (p ≫ b) * ((p ≫ l) ≫ ρ.hom.hom)⁻¹ ∈ Z.carrier W := by
    simpa only [MonObj.comp_mul, GrpObj.comp_inv, Category.assoc] using Z.comp_mem p hl
  let f := (MulAut.conj (p ≫ k)).toMonoidHom
  let g := (MulAut.conj (p ≫ l)).toMonoidHom
  have hc (y : W ⟶ C.X) : f y * (g y)⁻¹ ∈ Subgroup.center (W ⟶ C.X) := by
    have he : f y ≫ ρ.hom.hom = g y ≫ ρ.hom.hom :=
      (D.projected hk' y).trans (D.projected hl' y).symm
    have hz := D.kernel (f y * (g y)⁻¹)
      (by rw [MonObj.mul_comp, GrpObj.inv_comp, he, mul_inv_cancel])
    exact Subgroup.mem_center_iff.mpr (fun z => (commute_of_mem_center hz z).eq.symm)
  have he := SL2CentralExtension.eq_on_commutator_of_centralDifference f g hc (p ≫ x) (h𝒰 j)
  change p ≫ (k * x * k⁻¹) = p ≫ (l * x * l⁻¹)
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, MonObj.comp_mul, MonObj.comp_mul,
    GrpObj.comp_inv]
  exact he

omit D in
private theorem pull_mem {b : U ⟶ H.X} {k : U ⟶ C.X}
    (hk : b * (k ≫ ρ.hom.hom)⁻¹ ∈ Z.carrier U) (p : V ⟶ U) :
    (p ≫ b) * ((p ≫ k) ≫ ρ.hom.hom)⁻¹ ∈ Z.carrier V := by
  simpa only [MonObj.comp_mul, GrpObj.comp_inv, Category.assoc] using Z.comp_mem p hk

variable [NumberField F] {h : WidePoints H} {x y : WidePoints C}

/-- Every local lift on any test scheme computes the same output. -/
theorem test (hy : LiftedConjugation ρ Z h x y) (p : U ⟶ geomAdelicSpec F) (k : U ⟶ C.X)
    (hk : (p ≫ h) * (k ≫ ρ.hom.hom)⁻¹ ∈ Z.carrier U) :
    p ≫ y = k * (p ≫ x) * k⁻¹ := by
  obtain ⟨V, q, l, hf, hs, hl, hm, he⟩ := hy
  obtain ⟨W, a, b, hf', hs', hl', hab⟩ := pullCover q p hf hs hl
  have : Epi a := Over.epi_of_epi_left _
  apply (cancel_epi a).mp
  have hm' := pull_mem hm b
  rw [← Category.assoc b q, ← hab, Category.assoc] at hm'
  rw [← Category.assoc a p, hab, Category.assoc, he, MonObj.comp_mul, MonObj.comp_mul,
    GrpObj.comp_inv, ← Category.assoc b q, ← hab, Category.assoc, MonObj.comp_mul,
    MonObj.comp_mul, GrpObj.comp_inv]
  exact D.independent hm' (pull_mem hk a) _

theorem existsUnique (hh : SubgroupFunctor.FppfLocallyInProduct Z (SubgroupFunctor.range ρ) h)
    (x : WidePoints C) : ∃! y, LiftedConjugation ρ Z h x y := by
  obtain ⟨U, p, hf, hs, hl, z, w, hz, ⟨k, hk⟩, he⟩ := hh
  change U ⟶ C.X at k
  change k ≫ ρ.hom.hom = w at hk
  have hm : (p ≫ h) * (k ≫ ρ.hom.hom)⁻¹ ∈ Z.carrier U := by
    rwa [he, hk, mul_inv_cancel_right]
  obtain ⟨y, hy⟩ := CocycleTorsor.exists_desc p (k * (p ≫ x) * k⁻¹) (by
    intro W a b hab
    have ha := pull_mem hm a
    rw [← Category.assoc a p, hab, Category.assoc] at ha
    simp only [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, hab]
    exact D.independent ha (pull_mem hm b) _)
  refine ⟨y, ⟨U, p, k, hf, hs, hl, hm, hy⟩, fun y' hy' => ?_⟩
  have : Epi p := Over.epi_of_epi_left _
  exact (cancel_epi p).mp ((D.test hy' p k hm).trans hy.symm)

omit [NumberField F] in
private theorem mul_mem {b b' : U ⟶ H.X} {k l : U ⟶ C.X}
    (hk : b * (k ≫ ρ.hom.hom)⁻¹ ∈ Z.carrier U)
    (hl : b' * (l ≫ ρ.hom.hom)⁻¹ ∈ Z.carrier U) :
    b * b' * ((k * l) ≫ ρ.hom.hom)⁻¹ ∈ Z.carrier U := by
  have h := (D.commute hl k).inv_right
  rw [MonObj.mul_comp, mul_inv_rev, ← mul_assoc, mul_assoc b b', mul_assoc b,
    h.eq, ← mul_assoc]
  exact (Z.carrier U).mul_mem hk hl

/-- An fppf-local product decomposition on `K` gives all the lifted action laws. -/
theorem isAction (K : Subgroup (WidePoints H))
    (hlift : ∀ h ∈ K, SubgroupFunctor.FppfLocallyInProduct Z (SubgroupFunctor.range ρ) h) :
    IsAction ρ Z K := by
  refine ⟨fun h hh => D.existsUnique (hlift h hh), ?_, ?_, ?_, ?_⟩
  · intro h _ x x' y y' hy hy'
    obtain ⟨U, p, k, hf, hs, hl, hk, he⟩ := hy
    refine ⟨U, p, k, hf, hs, hl, hk, ?_⟩
    rw [MonObj.comp_mul, he, D.test hy' p k hk, MonObj.comp_mul]
    group
  · intro h _ h' _ x y y' hy hy'
    obtain ⟨U, p, k, hf, hs, hl, hk, he⟩ := hy'
    obtain ⟨V, q, l, hf', hs', hl', hm, he'⟩ := hy
    obtain ⟨W, a, b, hab, hf'', hs'', hl''⟩ :=
      SubgroupFunctor.exists_fppf_refinement p q hf hs hl hf' hs' hl'
    refine ⟨W, a ≫ p, (a ≫ k) * (b ≫ l), hf'', hs'', hl'', ?_, ?_⟩
    · rw [MonObj.comp_mul]
      apply D.mul_mem
      · rw [Category.assoc]
        exact pull_mem hk a
      · rw [hab, Category.assoc]
        exact pull_mem hm b
    · rw [Category.assoc a p y', he, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
        ← Category.assoc a p, hab, Category.assoc b q y, he', MonObj.comp_mul,
        MonObj.comp_mul, GrpObj.comp_inv, Category.assoc b q x]
      group
  · intro X x
    refine ⟨geomAdelicSpec F, 𝟙 _, X, ?_, ?_, ?_, ?_, ?_⟩
    · infer_instance
    · infer_instance
    · infer_instance
    · change (𝟙 _ ≫ X ≫ ρ.hom.hom) * (X ≫ ρ.hom.hom)⁻¹ ∈ _
      rw [Category.id_comp, mul_inv_cancel]
      exact (Z.carrier _).one_mem
    · rw [Category.id_comp, Category.id_comp]
  · intro σ h _ x y hy
    obtain ⟨U, p, k, hf, hs, hl, hk, he⟩ := hy
    let s : geomAdelicSpec F ⟶ geomAdelicSpec F :=
      (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (Adelic.sigma σ)).op
    obtain ⟨W, a, b, hf', hs', hl', hab⟩ := pullCover p s hf hs hl
    refine ⟨W, a, b ≫ k, hf', hs', hl', ?_, ?_⟩
    · change (a ≫ s ≫ h) * ((b ≫ k) ≫ ρ.hom.hom)⁻¹ ∈ Z.carrier W
      rw [← Category.assoc a s, hab, Category.assoc]
      exact pull_mem hk b
    · change a ≫ s ≫ y = (b ≫ k) * (a ≫ s ≫ x) * (b ≫ k)⁻¹
      rw [← Category.assoc a s, ← Category.assoc a s, hab, Category.assoc, he,
        Category.assoc b p x, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv]

end Descent
end Langlands.Stabilization.TwistedElliptic.LiftedConjugation
