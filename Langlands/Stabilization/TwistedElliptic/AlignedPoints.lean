import Langlands.Stabilization.TwistedElliptic.AdelicFactors
import Langlands.Stabilization.TwistedElliptic.GeomAdelicTorsor
import Langlands.GroupScheme.SubgroupFunctor.FppfProductLaws
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Comparison of two central enlargements on test schemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.AdelicPair

open GroupScheme Global Adelic

universe u

variable {F : Type u} [Field F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {R : TorusResolution i}
  (P Q : AdelicPair R) {U V W : Over (Spec (CommRingCat.of F))}

/-- The point `x` differs from `j(g)` by a point of the auxiliary central torus. -/
def HasPart (x : U ⟶ P.H.X) (g : U ⟶ G.X) : Prop :=
  x * (g ≫ P.j.hom.hom)⁻¹ ∈ (SubgroupFunctor.range P.z).carrier U

/-- Points in two enlargements have the same image modulo the auxiliary tori, tested
by comparing them with points of the original group after every base change. -/
def Aligned (x : U ⟶ P.H.X) (y : U ⟶ Q.H.X) : Prop :=
  ∀ ⦃V : Over (Spec (CommRingCat.of F))⦄ (p : V ⟶ U) (g : V ⟶ G.X),
    P.HasPart (p ≫ x) g ↔ Q.HasPart (p ≫ y) g

theorem local_part (x : U ⟶ P.H.X) :
    ∃ (V : Over (Spec (CommRingCat.of F))) (p : V ⟶ U),
      Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left ∧
      ∃ g : V ⟶ G.X, P.HasPart (p ≫ x) g := by
  obtain ⟨V, p, hf, hs, hl, z, g, hz, he⟩ := P.local_product U x
  refine ⟨V, p, hf, hs, hl, g, ?_⟩
  unfold HasPart
  rwa [he, mul_inv_cancel_right]

theorem hasPart_j (g : U ⟶ G.X) : P.HasPart (g ≫ P.j.hom.hom) g := by
  unfold HasPart
  rw [mul_inv_cancel]
  exact one_mem _

variable {P Q} {x x' : U ⟶ P.H.X} {y y' : U ⟶ Q.H.X} {g g' : U ⟶ G.X}

namespace HasPart

theorem pull (h : P.HasPart x g) (p : V ⟶ U) : P.HasPart (p ≫ x) (p ≫ g) := by
  have he := (SubgroupFunctor.range P.z).comp_mem p h
  rwa [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc] at he

theorem descend (p : V ⟶ U) (hf : Flat p.left) (hs : Surjective p.left)
    (hl : LocallyOfFinitePresentation p.left) (h : P.HasPart (p ≫ x) (p ≫ g)) : P.HasPart x g := by
  let : Mono P.z.hom.hom := P.closedZ.mono_overHom
  apply SubgroupFunctor.isFppfLocal_range P.z _ _ p hf hs hl
  rwa [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc]

theorem mul (h : P.HasPart x g) (h' : P.HasPart x' g') : P.HasPart (x * x') (g * g') := by
  have e := (commute_of_mem_center (P.central U h') (g ≫ P.j.hom.hom)⁻¹).eq
  unfold HasPart
  rw [MonObj.mul_comp, mul_inv_rev, mul_assoc, ← mul_assoc x', e, ← mul_assoc]
  exact mul_mem h h'

theorem inv (h : P.HasPart x g) : P.HasPart x⁻¹ g⁻¹ := by
  have e := (commute_of_mem_center (P.central U (inv_mem h)) (g ≫ P.j.hom.hom)).eq
  rw [mul_inv_rev, inv_inv, mul_assoc, mul_left_cancel_iff] at e
  unfold HasPart
  rw [GrpObj.inv_comp, inv_inv, e]
  simpa only [mul_inv_rev, inv_inv] using inv_mem h

theorem iff_of_part (h : P.HasPart x g) :
    P.HasPart x g' ↔ g * g'⁻¹ ∈ (center G ⊓ SubgroupFunctor.range i).carrier U := by
  rw [← P.overlap]
  change _ ↔ (g * g'⁻¹) ≫ P.j.hom.hom ∈ (SubgroupFunctor.range P.z).carrier U
  rw [MonObj.mul_comp, GrpObj.inv_comp, ← mul_mem_cancel_left h, mul_assoc,
    inv_mul_cancel_left]
  rfl

end HasPart

namespace Aligned

theorem symm (h : Aligned P Q x y) : Aligned Q P y x := fun _ p g => (h p g).symm

theorem pull (h : Aligned P Q x y) (p : V ⟶ U) : Aligned P Q (p ≫ x) (p ≫ y) := by
  intro W q g
  simpa only [Category.assoc] using h (q ≫ p) g

theorem part (h : Aligned P Q x y) (hx : P.HasPart x g) : Q.HasPart y g := by
  simpa only [Category.id_comp] using (h (𝟙 U) g).mp (by simpa only [Category.id_comp] using hx)

theorem of_part (hx : P.HasPart x g) (hy : Q.HasPart y g) : Aligned P Q x y := by
  intro V p g'
  exact (hx.pull p).iff_of_part.trans (hy.pull p).iff_of_part.symm

theorem of_j (P Q : AdelicPair R) (g : U ⟶ G.X) :
    Aligned P Q (g ≫ P.j.hom.hom) (g ≫ Q.j.hom.hom) :=
  of_part (P.hasPart_j g) (Q.hasPart_j g)

private theorem descend_part (p : V ⟶ U) (hf : Flat p.left) (hs : Surjective p.left)
    (hl : LocallyOfFinitePresentation p.left) (h : Aligned P Q (p ≫ x) (p ≫ y))
    (q : W ⟶ U) (g : W ⟶ G.X) (hx : P.HasPart (q ≫ x) g) : Q.HasPart (q ≫ y) g := by
  let D : Over (Spec (CommRingCat.of F)) := Over.mk (pullback.fst q.left p.left ≫ W.hom)
  let a : D ⟶ W := Over.homMk (pullback.fst q.left p.left) rfl
  let b : D ⟶ V := Over.homMk (pullback.snd q.left p.left) (by
    change pullback.snd q.left p.left ≫ V.hom = pullback.fst q.left p.left ≫ W.hom
    rw [← Over.w p, ← Over.w q, ← Category.assoc, ← Category.assoc, pullback.condition])
  have e : a ≫ q = b ≫ p := Over.OverMorphism.ext pullback.condition
  have ha : Flat a.left := by change Flat (pullback.fst q.left p.left); infer_instance
  have sa : Surjective a.left := by change Surjective (pullback.fst q.left p.left); infer_instance
  have la : LocallyOfFinitePresentation a.left := by
    change LocallyOfFinitePresentation (pullback.fst q.left p.left)
    infer_instance
  apply HasPart.descend a ha sa la
  rw [← Category.assoc, e, Category.assoc]
  apply (h b _).mp
  rw [← Category.assoc, ← e, Category.assoc]
  exact hx.pull a

theorem descend (p : V ⟶ U) (hf : Flat p.left) (hs : Surjective p.left)
    (hl : LocallyOfFinitePresentation p.left) (h : Aligned P Q (p ≫ x) (p ≫ y)) :
    Aligned P Q x y := fun _ q g =>
  ⟨descend_part p hf hs hl h q g, descend_part p hf hs hl h.symm q g⟩

theorem mul (h : Aligned P Q x y) (h' : Aligned P Q x' y') : Aligned P Q (x * x') (y * y') := by
  obtain ⟨V, p, hf, hs, hl, g, hx⟩ := P.local_part x
  obtain ⟨W, q, hf', hs', hl', g', hx'⟩ := P.local_part (p ≫ x')
  apply descend p hf hs hl
  rw [MonObj.comp_mul, MonObj.comp_mul]
  apply descend q hf' hs' hl'
  rw [MonObj.comp_mul, MonObj.comp_mul]
  exact of_part ((hx.pull q).mul hx') ((((h p g).mp hx).pull q).mul (((h'.pull p) q g').mp hx'))

theorem inv (h : Aligned P Q x y) : Aligned P Q x⁻¹ y⁻¹ := by
  obtain ⟨V, p, hf, hs, hl, g, hx⟩ := P.local_part x
  apply descend p hf hs hl
  rw [GrpObj.comp_inv, GrpObj.comp_inv]
  exact of_part hx.inv ((h p g).mp hx).inv

theorem diff (h : Aligned P Q x y) (h' : Aligned P Q x y') :
    y' * y⁻¹ ∈ (SubgroupFunctor.range Q.z).carrier U := by
  have h1 := h'.mul h.inv
  rw [mul_inv_cancel] at h1
  have hp := h1.part (g := 1) (by unfold HasPart; simp)
  simpa only [HasPart, MonObj.one_comp, inv_one, mul_one] using hp

theorem of_diff (h : Aligned P Q x y) (hz : y' * y⁻¹ ∈ (SubgroupFunctor.range Q.z).carrier U) :
    Aligned P Q x y' := by
  have h1 : Aligned P Q (1 : U ⟶ P.H.X) (y' * y⁻¹) := by
    apply of_part (g := 1) (by unfold HasPart; simp)
    simpa only [HasPart, MonObj.one_comp, inv_one, mul_one] using hz
  simpa only [one_mul, inv_mul_cancel_right] using h1.mul h

end Aligned

variable [NumberField F]

/-- The coset of the second central torus specified by a point of the first enlargement. -/
def comparisonCoset (P Q : AdelicPair R) (x : WidePoints P.H) : GeomAdelicCoset Q.z where
  sections _ u := {y | Aligned P Q (u ≫ x) y}
  localSection := by
    obtain ⟨V, p, hf, hs, hl, g, hx⟩ := P.local_part x
    exact ⟨V, p, hf, hs, hl, _, Aligned.of_part hx (Q.hasPart_j g)⟩
  pull u a y h := by
    rw [Category.assoc]
    exact Aligned.pull h a
  descend u a y hf hs hl h := by
    apply Aligned.descend a hf hs hl
    rw [← Category.assoc]
    exact h
  coset u x y h := ⟨Aligned.diff h, Aligned.of_diff h⟩

theorem exists_aligned (P Q : AdelicPair R) (ht : GeomAdelicTorsorStatement.{u})
    (x : WidePoints P.H) : ∃ y : WidePoints Q.H, Aligned P Q x y := by
  obtain ⟨y, hy⟩ := ht Q.torus.isConnectedReductive_of_fieldSplitting Q.closedZ
    (P.comparisonCoset Q x)
  change Aligned P Q (𝟙 _ ≫ x) y at hy
  rw [Category.id_comp] at hy
  exact ⟨y, hy⟩

end Langlands.Stabilization.TwistedElliptic.AdelicPair
