import Langlands.Stabilization.TwistedElliptic.AdelicAbelianization

/-! # Right translation of adelic cosets -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}

namespace AdelicCoset

/-- The sets of local representatives of the right translate. -/
def translateSections (c : AdelicCoset i) (g : AdelicGroupPoints F G)
    (U : Over (Spec (CommRingCat.of F))) (u : U ⟶ adelicSpec F) : Set (U ⟶ G.X) :=
  {y | y * (u ≫ g)⁻¹ ∈ c.sections U u}

theorem mem_translateSections {c : AdelicCoset i} {g : AdelicGroupPoints F G}
    {U : Over (Spec (CommRingCat.of F))} {u : U ⟶ adelicSpec F} {y : U ⟶ G.X} :
    y ∈ translateSections c g U u ↔ y * (u ≫ g)⁻¹ ∈ c.sections U u :=
  Iff.rfl

theorem translate_localSection (c : AdelicCoset i) (g : AdelicGroupPoints F G) :
    ∃ (U : Over (Spec (CommRingCat.of F))) (u : U ⟶ adelicSpec F),
      Flat u.left ∧ Surjective u.left ∧ LocallyOfFinitePresentation u.left ∧
      (translateSections c g U u).Nonempty := by
  obtain ⟨U, u, h1, h2, h3, x, hx⟩ := c.localSection
  refine ⟨U, u, h1, h2, h3, x * (u ≫ g), ?_⟩
  rw [mem_translateSections, mul_inv_cancel_right]
  exact hx

theorem translate_pull (c : AdelicCoset i) (g : AdelicGroupPoints F G)
    {U V : Over (Spec (CommRingCat.of F))} (u : U ⟶ adelicSpec F) (a : V ⟶ U) (x : U ⟶ G.X)
    (hx : x ∈ translateSections c g U u) : a ≫ x ∈ translateSections c g V (a ≫ u) := by
  rw [mem_translateSections] at hx ⊢
  have h := c.pull u a _ hx
  rwa [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc] at h

theorem translate_descend (c : AdelicCoset i) (g : AdelicGroupPoints F G)
    {U V : Over (Spec (CommRingCat.of F))} (u : U ⟶ adelicSpec F) (a : V ⟶ U) (x : U ⟶ G.X)
    (h1 : Flat a.left) (h2 : Surjective a.left) (h3 : LocallyOfFinitePresentation a.left)
    (hx : a ≫ x ∈ translateSections c g V (a ≫ u)) : x ∈ translateSections c g U u := by
  rw [mem_translateSections] at hx ⊢
  apply c.descend u a _ h1 h2 h3
  rwa [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc]

theorem translate_coset (c : AdelicCoset i) (g : AdelicGroupPoints F G)
    {U : Over (Spec (CommRingCat.of F))} (u : U ⟶ adelicSpec F) (x y : U ⟶ G.X)
    (hx : x ∈ translateSections c g U u) :
    (y ∈ translateSections c g U u ↔ y * x⁻¹ ∈ (SubgroupFunctor.range i).carrier U) := by
  rw [mem_translateSections] at hx ⊢
  rw [c.coset u _ _ hx]
  have h : y * (u ≫ g)⁻¹ * (x * (u ≫ g)⁻¹)⁻¹ = y * x⁻¹ := by group
  rw [h]

/-- The right translate of an adelic coset by an adelic point: `y` represents it on `U`
when `y g⁻¹` represents the original coset there. -/
def translate (c : AdelicCoset i) (g : AdelicGroupPoints F G) : AdelicCoset i where
  sections := translateSections c g
  localSection := translate_localSection c g
  pull := translate_pull c g
  descend := translate_descend c g
  coset := translate_coset c g

theorem mem_translate {c : AdelicCoset i} {g : AdelicGroupPoints F G}
    {U : Over (Spec (CommRingCat.of F))} {u : U ⟶ adelicSpec F} {y : U ⟶ G.X} :
    y ∈ (c.translate g).sections U u ↔ y * (u ≫ g)⁻¹ ∈ c.sections U u :=
  mem_translateSections

theorem isTranslate_translate (c : AdelicCoset i) (g : AdelicGroupPoints F G) :
    IsTranslate c g (c.translate g) := by
  intro U u x
  rw [mem_translate, mul_inv_cancel_right]

theorem eq_translate_of_isTranslate {c c' : AdelicCoset i} {g : AdelicGroupPoints F G}
    (h : IsTranslate c g c') : c' = c.translate g := by
  apply AdelicCoset.ext
  funext U u
  ext y
  rw [mem_translate, h U u (y * (u ≫ g)⁻¹), inv_mul_cancel_right]

/-- Right translation of adelic cosets exists and is unique. -/
theorem existsUnique_isTranslate (c : AdelicCoset i) (g : AdelicGroupPoints F G) :
    ∃! c', IsTranslate c g c' :=
  ⟨c.translate g, c.isTranslate_translate g, fun _ h => eq_translate_of_isTranslate h⟩

end AdelicCoset

/-- Extending an adelic point to the geometric adeles is precomposition with
`Spec (F̄ ⊗ 𝔸) → Spec 𝔸`. -/
theorem extend_eq_comp (g : AdelicGroupPoints F G) :
    extend G g = AdelicPair.scalarExtension F ≫ g :=
  rfl

theorem wideMap_apply {H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H)
    (y : WidePoints G) : wideMap f y = y ≫ f.hom.hom :=
  rfl

/-- Applying a group scheme map commutes with the Galois action on geometric adelic points. -/
theorem wideMap_action {H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H) (σ : Gal F)
    (y : WidePoints G) : wideMap f (action G σ y) = action H σ (wideMap f y) :=
  Category.assoc ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (sigma σ)).op) y f.hom.hom

namespace AdelicPair

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {R : TorusResolution i}

/-- If `x` presents `c` in the connected model, then `x · j(g)` presents the right translate
of `c` by `g`. -/
theorem presents_translate (P : AdelicPair R) {c c' : AdelicCoset i}
    {g : AdelicGroupPoints F G} {x : WidePoints P.H} (hx : P.Presents c x)
    (h : c.IsTranslate g c') : P.Presents c' (x * wideMap P.j (extend G g)) := by
  rw [AdelicCoset.eq_translate_of_isTranslate h]
  intro U u y
  rw [AdelicCoset.mem_translate, hx U u]
  have key : ((y * ((u ≫ scalarExtension F) ≫ g)⁻¹) ≫ P.j.hom.hom) * (u ≫ x)⁻¹ =
      (y ≫ P.j.hom.hom) * (u ≫ (x * wideMap P.j (extend G g)))⁻¹ := by
    simp only [MonObj.mul_comp, GrpObj.inv_comp, MonObj.comp_mul, Category.assoc,
      wideMap_apply, mul_inv_rev, mul_assoc]
    rw [extend_eq_comp, Category.assoc]
  rw [key]

/-- Right translation by an adelic point preserves the descent condition. -/
theorem invariant_translate (P : AdelicPair R) {x : WidePoints P.H} (hx : P.Invariant x)
    (g : AdelicGroupPoints F G) : P.Invariant (x * wideMap P.j (extend G g)) := by
  intro σ
  have h : action P.H σ (wideMap P.j (extend G g)) = wideMap P.j (extend G g) := by
    rw [← wideMap_action, action_extend]
  rw [map_mul, h, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  exact hx σ

end AdelicPair

end Langlands.Stabilization.TwistedElliptic
