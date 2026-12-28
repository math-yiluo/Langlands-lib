import Langlands.Stabilization.TwistedElliptic.AlignedSubgroups
import Langlands.Stabilization.TwistedElliptic.GeometricAdeleTorusCoset

/-! # Matching points of central enlargements over the geometric adeles -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Global

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G H I J : GroupScheme (Spec (CommRingCat.of F))}
  {U V W : Over (Spec (CommRingCat.of F))}

/-- A natural isomorphism on test schemes over the geometric adeles. -/
structure TestIso (G H : GroupScheme (Spec (CommRingCat.of F))) where
  atTest : ∀ {U : Over (Spec (CommRingCat.of F))}, (U ⟶ geomAdelicSpec F) → (U ⟶ G.X) ≃* (U ⟶ H.X)
  natural : ∀ {U V} (u : U ⟶ geomAdelicSpec F) (p : V ⟶ U) (g : U ⟶ G.X),
    p ≫ atTest u g = atTest (p ≫ u) (p ≫ g)

namespace TestIso

variable (e : TestIso G H) {u : U ⟶ geomAdelicSpec F}

/-- The induced map on geometric adelic points. -/
abbrev wide : WidePoints G ≃* WidePoints H := e.atTest (𝟙 _)

theorem pull_wide (p : U ⟶ geomAdelicSpec F) (x : WidePoints G) :
    p ≫ e.wide x = e.atTest p (p ≫ x) := by rw [wide, e.natural, Category.comp_id]

/-- Equality of the two subgroup functors under this isomorphism. -/
def Identifies (i : I ⟶ G) (j : J ⟶ H) : Prop :=
  ∀ ⦃U : Over (Spec (CommRingCat.of F))⦄ (u : U ⟶ geomAdelicSpec F) (g : U ⟶ G.X),
    g ∈ (SubgroupFunctor.range i).carrier U ↔ e.atTest u g ∈ (SubgroupFunctor.range j).carrier U

theorem center_map {g : U ⟶ G.X} (hg : g ∈ (center G).carrier U) :
    e.atTest u g ∈ (center H).carrier U := by
  intro V p y
  obtain ⟨x, rfl⟩ := (e.atTest (p ≫ u)).surjective y
  rw [e.natural]
  exact (hg V p x).map (e.atTest (p ≫ u))

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {i : I ⟶ G} {j : J ⟶ H} {T : TorusResolution i} {R : TorusResolution j}
  (Q : AdelicPair T) (P : AdelicPair R)

/-- Every local part of `x` in `G` corresponds to a part of `y` in `H`. -/
def Matches (u : U ⟶ geomAdelicSpec F) (x : U ⟶ Q.H.X) (y : U ⟶ P.H.X) : Prop :=
  ∀ ⦃V : Over (Spec (CommRingCat.of F))⦄ (p : V ⟶ U) (g : V ⟶ G.X),
    Q.HasPart (p ≫ x) g → P.HasPart (p ≫ y) (e.atTest (p ≫ u) g)

namespace Matches

variable {e Q P} {x x' : U ⟶ Q.H.X} {y y' : U ⟶ P.H.X} {g : U ⟶ G.X}
  (hi : e.Identifies i j)

theorem pull (h : e.Matches Q P u x y) (p : V ⟶ U) :
    e.Matches Q P (p ≫ u) (p ≫ x) (p ≫ y) := by
  intro W q b
  simpa only [Category.assoc] using h (q ≫ p) b

theorem part (h : e.Matches Q P u x y) (hx : Q.HasPart x g) :
    P.HasPart y (e.atTest u g) := by
  simpa only [Category.id_comp] using h (𝟙 U) g (by simpa only [Category.id_comp] using hx)

include hi in
theorem of_part (hx : Q.HasPart x g) (hy : P.HasPart y (e.atTest u g)) :
    e.Matches Q P u x y := by
  intro V p g' hx'
  have hy' := hy.pull p
  rw [e.natural] at hy'
  apply hy'.iff_of_part.mpr
  rw [← map_inv, ← map_mul]
  have hh := (hx.pull p).iff_of_part.mp hx'
  exact ⟨e.center_map hh.1, (hi _ _).mp hh.2⟩

include hi in
theorem of_j (Q : AdelicPair T) (P : AdelicPair R) (u : U ⟶ geomAdelicSpec F) (g : U ⟶ G.X) :
    e.Matches Q P u (g ≫ Q.j.hom.hom) (e.atTest u g ≫ P.j.hom.hom) :=
  of_part hi (Q.hasPart_j g) (P.hasPart_j _)

theorem descend (p : V ⟶ U) (hf : Flat p.left) (hs : Surjective p.left)
    (hl : LocallyOfFinitePresentation p.left) (h : e.Matches Q P (p ≫ u) (p ≫ x) (p ≫ y)) :
    e.Matches Q P u x y := by
  intro W q g hx
  let D : Over (Spec (CommRingCat.of F)) := Over.mk (pullback.fst q.left p.left ≫ W.hom)
  let a : D ⟶ W := Over.homMk (pullback.fst q.left p.left) rfl
  let b : D ⟶ V := Over.homMk (pullback.snd q.left p.left) (by
    change pullback.snd q.left p.left ≫ V.hom = pullback.fst q.left p.left ≫ W.hom
    rw [← Over.w p, ← Over.w q, ← Category.assoc, ← Category.assoc, pullback.condition])
  have he : a ≫ q = b ≫ p := Over.OverMorphism.ext pullback.condition
  have ha : Flat a.left := by change Flat (pullback.fst q.left p.left); infer_instance
  have sa : Surjective a.left := by change Surjective (pullback.fst q.left p.left); infer_instance
  have la : LocallyOfFinitePresentation a.left := by
    change LocallyOfFinitePresentation (pullback.fst q.left p.left)
    infer_instance
  apply AdelicPair.HasPart.descend a ha sa la
  rw [e.natural, ← Category.assoc, ← Category.assoc a q, he, Category.assoc, Category.assoc]
  apply h b
  rw [← Category.assoc, ← he, Category.assoc]
  exact hx.pull a

include hi in
theorem mul (h : e.Matches Q P u x y) (h' : e.Matches Q P u x' y') :
    e.Matches Q P u (x * x') (y * y') := by
  obtain ⟨V, p, hf, hs, hl, g, hx⟩ := Q.local_part x
  obtain ⟨W, q, hf', hs', hl', g', hx'⟩ := Q.local_part (p ≫ x')
  apply descend p hf hs hl
  rw [MonObj.comp_mul, MonObj.comp_mul]
  apply descend q hf' hs' hl'
  rw [MonObj.comp_mul, MonObj.comp_mul]
  apply of_part hi ((hx.pull q).mul hx')
  rw [map_mul, ← e.natural]
  exact ((h p g hx).pull q).mul ((h'.pull p) q g' hx')

theorem inv (h : e.Matches Q P u x y) : e.Matches Q P u x⁻¹ y⁻¹ := by
  intro V p g hx
  rw [GrpObj.comp_inv] at hx
  have hy := h p g⁻¹ (by simpa only [inv_inv] using hx.inv)
  rw [GrpObj.comp_inv]
  simpa only [map_inv, inv_inv] using hy.inv

include hi in
theorem diff (h : e.Matches Q P u x y) (h' : e.Matches Q P u x y') :
    y' * y⁻¹ ∈ (SubgroupFunctor.range P.z).carrier U := by
  have h1 := h'.mul hi h.inv
  rw [mul_inv_cancel] at h1
  have hp := h1.part (g := 1) (by unfold AdelicPair.HasPart; simp)
  simpa only [map_one, AdelicPair.HasPart, MonObj.one_comp, inv_one, mul_one] using hp

theorem of_diff (h : e.Matches Q P u x y) (hz : y' * y⁻¹ ∈ (SubgroupFunctor.range P.z).carrier U) :
    e.Matches Q P u x y' := by
  intro V p g hg
  have ha := mul_mem ((SubgroupFunctor.range P.z).comp_mem p hz) (h p g hg)
  rw [MonObj.comp_mul, GrpObj.comp_inv, ← mul_assoc, inv_mul_cancel_right] at ha
  exact ha

end Matches

/-- The target central torus coset specified by the source point. -/
def matchingCoset (hi : e.Identifies i j) (x : WidePoints Q.H) : GeomAdelicCoset P.z where
  sections _ u := {y | e.Matches Q P u (u ≫ x) y}
  localSection := by
    obtain ⟨V, p, hf, hs, hl, g, hx⟩ := Q.local_part x
    exact ⟨V, p, hf, hs, hl, _, Matches.of_part hi hx (P.hasPart_j _)⟩
  pull u a y h := by
    rw [Category.assoc]
    exact Matches.pull h a
  descend u a y hf hs hl h := by
    apply Matches.descend a hf hs hl
    rw [← Category.assoc]
    exact h
  coset u x y h := ⟨Matches.diff hi h, Matches.of_diff h⟩

theorem exists_match (hi : e.Identifies i j) (x : WidePoints Q.H) :
    ∃ y : WidePoints P.H, e.Matches Q P (𝟙 _) x y := by
  obtain ⟨y, hy⟩ := GeomAdelicCoset.nonempty_of_isTorus P.torus P.closedZ (e.matchingCoset Q P hi x)
  change e.Matches Q P (𝟙 _) (𝟙 _ ≫ x) y at hy
  rw [Category.id_comp] at hy
  exact ⟨y, hy⟩

end TestIso

end Langlands.Stabilization.TwistedElliptic
