import Langlands.Stabilization.TwistedElliptic.AdelicCosetEndpointProof
import Langlands.Stabilization.TwistedElliptic.GeomAdelicDescent
import Langlands.GroupScheme.HomogeneousQuotientProof

/-! # Adelic points computed with a scheme quotient -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

namespace AdelicPair

variable {S : Scheme.{u}}

/-- The base change of an fppf cover, with both projections over the base. -/
theorem pull_cover {U V W : Over S} (u : U ⟶ W) (v : V ⟶ W)
    (hf : Flat v.left) (hs : Surjective v.left) (hp : LocallyOfFinitePresentation v.left) :
    ∃ (Z : Over S) (a : Z ⟶ U) (b : Z ⟶ V), Flat a.left ∧ Surjective a.left ∧
      LocallyOfFinitePresentation a.left ∧ a ≫ u = b ≫ v := by
  let Z : Over S := Over.mk (pullback.fst u.left v.left ≫ U.hom)
  let a : Z ⟶ U := Over.homMk (pullback.fst u.left v.left) rfl
  have hw : pullback.snd u.left v.left ≫ V.hom = pullback.fst u.left v.left ≫ U.hom := by
    rw [← Over.w v, ← Over.w u, ← Category.assoc, ← Category.assoc, pullback.condition]
  let b : Z ⟶ V := Over.homMk (pullback.snd u.left v.left) hw
  exact ⟨Z, a, b, inferInstanceAs (Flat (pullback.fst u.left v.left)),
    inferInstanceAs (Surjective (pullback.fst u.left v.left)),
    inferInstanceAs (LocallyOfFinitePresentation (pullback.fst u.left v.left)),
    Over.OverMorphism.ext (by simpa [a,b] using pullback.condition (f := u.left) (g := v.left))⟩

/-- An fppf locally surjective presentation by a group, with specified left coset fibres. -/
structure Presentation {I G : GroupScheme S} (i : I ⟶ G) {Q : Over S} (r : G.X ⟶ Q) : Prop where
  fiber : ∀ (U : Over S) (x y : U ⟶ G.X), x ≫ r = y ≫ r ↔
    x * y⁻¹ ∈ (SubgroupFunctor.range i).carrier U
  cover : ∀ (U : Over S) (d : U ⟶ Q), ∃ (V : Over S) (a : V ⟶ U) (x : V ⟶ G.X),
    Flat a.left ∧ Surjective a.left ∧ LocallyOfFinitePresentation a.left ∧ x ≫ r = a ≫ d

variable {F : Type u} [Field F] [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))}
  {i : I ⟶ G} {Q : Over (Spec (CommRingCat.of F))} {r : G.X ⟶ Q}

/-- A representative over `u` maps to the pullback of `d`. -/
def HasValue (r : G.X ⟶ Q) (c : AdelicCoset i) (d : adelicSpec F ⟶ Q) : Prop :=
  ∀ (U : Over (Spec (CommRingCat.of F))) (u : U ⟶ adelicSpec F) (x : U ⟶ G.X),
    x ∈ c.sections U u ↔ x ≫ r = u ≫ d

namespace Presentation

variable (hr : Presentation i r)
include hr

/-- The point of the quotient obtained by descent from local representatives. -/
theorem exists_value (c : AdelicCoset i) : ∃ d, HasValue r c d := by
  obtain ⟨V, v, hf, hs, hp, y, hy⟩ := c.localSection
  have hc : ∀ {Z : Scheme.{u}} (a b : Z ⟶ V.left), a ≫ v.left = b ≫ v.left →
      a ≫ (y ≫ r).left = b ≫ (y ≫ r).left := by
    intro Z a b hab
    let W : Over (Spec (CommRingCat.of F)) := Over.mk (a ≫ V.hom)
    let a' : W ⟶ V := Over.homMk a rfl
    have hw : b ≫ V.hom = a ≫ V.hom := by
      rw [← Over.w v, ← Category.assoc, ← hab, Category.assoc]
    let b' : W ⟶ V := Over.homMk b hw
    have e : a' ≫ v = b' ≫ v := Over.OverMorphism.ext (by simpa [a',b'] using hab)
    have ha := c.pull v a' y hy
    rw [e] at ha
    have h := (hr.fiber W (a' ≫ y) (b' ≫ y)).mpr
      ((c.coset _ _ _ (c.pull v b' y hy)).mp ha)
    rw [Category.assoc, Category.assoc] at h
    exact congrArg CommaMorphism.left h
  obtain ⟨d, hd⟩ := over_desc v (y ≫ r) hc
  refine ⟨d, fun U u x => ?_⟩
  obtain ⟨Z, a, b, hf', hs', hp', e⟩ := pull_cover u v hf hs hp
  have hb := c.pull v b y hy
  rw [← e] at hb
  have iff : a ≫ x ∈ c.sections Z (a ≫ u) ↔ a ≫ x ≫ r = a ≫ u ≫ d := by
    rw [c.coset _ _ _ hb, ← hr.fiber, Category.assoc, Category.assoc,
      ← hd, ← Category.assoc b, ← e, Category.assoc]
  exact ⟨fun hx => AdelicCoset.cancel_left_epi a (iff.mp (c.pull u a x hx)),
    fun hx => c.descend u a x hf' hs' hp' (iff.mpr (by rw [hx]))⟩

/-- Fibres of a point of the quotient form an adelic coset. -/
theorem exists_coset (d : adelicSpec F ⟶ Q) : ∃ c : AdelicCoset i, HasValue r c d := by
  refine ⟨{ sections := fun _ u => {x | x ≫ r = u ≫ d}
            localSection := ?_
            pull := ?_
            descend := ?_
            coset := ?_ }, fun _ _ _ => Iff.rfl⟩
  · obtain ⟨V, a, x, hf, hs, hp, e⟩ := hr.cover _ d
    exact ⟨V, a, hf, hs, hp, x, e⟩
  · intro U V u a x hx
    change x ≫ r = u ≫ d at hx
    exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) hx).trans (Category.assoc _ _ _).symm)
  · intro U V u a x hf hs hp hx
    apply AdelicCoset.cancel_left_epi a
    rw [← Category.assoc, ← Category.assoc a u]
    exact hx
  · intro U u x y hx
    change x ≫ r = u ≫ d at hx
    change y ≫ r = u ≫ d ↔ _
    rw [← hx, hr.fiber]

/-- A geometric point admits a representative under the connected torsor hypothesis. -/
theorem exists_representative (ht : GeomAdelicTorsorStatement.{u})
    (hI : IsConnectedReductive I) (hi : IsClosedSubgroup i)
    (d : geomAdelicSpec F ⟶ Q) : ∃ x : WidePoints G, x ≫ r = d := by
  let c : GeomAdelicCoset i := {
    sections := fun _ u => {x | x ≫ r = u ≫ d}
    localSection := by
      obtain ⟨V, a, x, hf, hs, hp, e⟩ := hr.cover _ d
      exact ⟨V, a, hf, hs, hp, x, e⟩
    pull := by
      intro U V u a x hx
      change x ≫ r = u ≫ d at hx
      exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) hx).trans (Category.assoc _ _ _).symm)
    descend := by
      intro U V u a x hf hs hp hx
      apply AdelicCoset.cancel_left_epi a
      rw [← Category.assoc, ← Category.assoc a u]
      exact hx
    coset := by
      intro U u x y hx
      change x ≫ r = u ≫ d at hx
      change y ≫ r = u ≫ d ↔ _
      rw [← hx, hr.fiber] }
  obtain ⟨x, hx⟩ := ht hI hi c
  change x ≫ r = 𝟙 _ ≫ d at hx
  exact ⟨x, hx.trans (Category.id_comp d)⟩

end Presentation

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {R : TorusResolution i} (P : AdelicPair R)
  {q : P.H.X ⟶ Q}

omit [NumberField F] in
/-- Inverting the source of the scheme quotient gives the left coset presentation. -/
theorem exists_presentation (P : AdelicPair R) :
    ∃ (Y : Over (Spec (CommRingCat.of F))) (p : P.H.X ⟶ Y), Presentation P.a p := by
  have := P.reductive.smooth
  have := P.reductive.isAffineHom
  obtain ⟨Y, p, _, _, _, hsm, hs, _, hp⟩ :=
    smoothSubgroupQuotientExistence F P.H P.A P.a P.closedA P.connected.smooth
  refine ⟨Y, (𝟙 P.H.X)⁻¹ ≫ p, ?_, ?_⟩
  · intro U x y
    rw [← Category.assoc, ← Category.assoc y, GrpObj.comp_inv, GrpObj.comp_inv,
      Category.comp_id, Category.comp_id, hp, inv_inv]
  · intro U d
    obtain ⟨V, a, x, hf, hs', hl, e⟩ := pull_cover d p inferInstance hs inferInstance
    refine ⟨V, a, x⁻¹, hf, hs', hl, ?_⟩
    rw [← Category.assoc, GrpObj.comp_inv, Category.comp_id, inv_inv, e]

omit [NumberField F] in
/-- The same scheme presents the original quotient, since the central factor is
contained in the new stabilizer and the restricted stabilizer is the original one. -/
theorem restrict_presentation (hq : Presentation P.a q) :
    Presentation i (P.j.hom.hom ≫ q) := by
  constructor
  · intro U x y
    rw [← Category.assoc, ← Category.assoc y, hq.fiber, ← P.restrict]
    change _ ↔ (x * y⁻¹) ≫ P.j.hom.hom ∈ (SubgroupFunctor.range P.a).carrier U
    rw [MonObj.mul_comp, GrpObj.inv_comp]
  · intro U d
    obtain ⟨V, a, x, hf, hs, hl, hx⟩ := hq.cover U d
    obtain ⟨W, b, w, hf', hs', hl', hw⟩ := pull_cover x (subgroupMultiplication P.z P.j)
      P.flat P.surjective P.presentation
    let g := w ≫ snd P.Z.toGrp.X G.X
    have he : (b ≫ x) ≫ q = (g ≫ P.j.hom.hom) ≫ q := by
      rw [hq.fiber, hw, subgroupMultiplication, MonObj.comp_mul, ← Category.assoc,
        ← Category.assoc w (snd _ _)]
      change (_ * (g ≫ P.j.hom.hom)) * (g ≫ P.j.hom.hom)⁻¹ ∈ _
      rw [mul_inv_cancel_right]
      exact P.contains W (SubgroupFunctor.mem_range.mpr ⟨w ≫ fst _ _, rfl⟩)
    refine ⟨W, b ≫ a, g, ?_, ?_, ?_, ?_⟩
    · rw [Over.comp_left]; infer_instance
    · rw [Over.comp_left]; infer_instance
    · rw [Over.comp_left]; infer_instance
    · rw [← Category.assoc, ← he, Category.assoc, hx, Category.assoc]

/-- The formula for presentation on all geometric test schemes is equivalent to a
single equality of geometric quotient points. -/
theorem presents_iff_value (hq : Presentation P.a q) {c : AdelicCoset i}
    {d : adelicSpec F ⟶ Q} (hd : HasValue (P.j.hom.hom ≫ q) c d) (x : WidePoints P.H) :
    P.Presents c x ↔ scalarExtension F ≫ d = x ≫ q := by
  constructor
  · intro h
    obtain ⟨V, v, hf, hs, hl, y, hy⟩ := c.localSection
    obtain ⟨W, a, b, hf', hs', hl', e⟩ := pull_cover (scalarExtension F) v hf hs hl
    have hb := c.pull v b y hy
    rw [← e] at hb
    have hx := (hq.fiber W _ _).mpr ((h W a _).mp hb)
    rw [Category.assoc (b ≫ y), (hd W _ _).mp hb, Category.assoc, Category.assoc a x] at hx
    exact AdelicCoset.cancel_left_epi a hx
  · intro h U u g
    rw [hd, ← hq.fiber, Category.assoc g, Category.assoc u, Category.assoc u, h]

end AdelicPair

end Langlands.Stabilization.TwistedElliptic
