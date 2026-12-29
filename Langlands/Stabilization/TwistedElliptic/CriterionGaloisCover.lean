import Langlands.GroupScheme.GaloisCocycle

/-! # Crossed cocycles on the pullback of a finite Galois cover -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Adelic.GaloisCover

open GroupScheme GroupScheme.GaloisCocycle

set_option backward.isDefEq.respectTransparency false

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  {T : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k))

/-- The Galois action on the pulled back cover, in scheme coordinates. -/
abbrev translate (σ : L ≃ₐ[k] L) := (Over.pullback b).map (arrow k L σ)

local notation "U" => Functor.obj (Over.pullback b) (GaloisCocycle.cover k L)
local notation "p" => Descent.fieldMap k L
local notation "projL" => pullback.fst p b

variable {Z W : Over T} (a d : Z ⟶ (Over.pullback b).obj (GaloisCocycle.cover k L))

private def pair : Z.left ⟶ pullback p p :=
  pullback.lift (a.left ≫ projL) (d.left ≫ projL) (by
    rw [Category.assoc, Category.assoc, pullback.condition]
    change a.left ≫ (U).hom ≫ b = d.left ≫ (U).hom ≫ b
    rw [← Category.assoc, ← Category.assoc, Over.w, Over.w])

private theorem translate_first (σ : L ≃ₐ[k] L) :
    (translate b σ).left ≫ projL = projL ≫ (arrow k L σ).left := by
  exact pullback.lift_fst _ _ _

variable [FiniteDimensional k L] [IsGalois k L]

local notation "I" => Fin (Module.finrank k L)
local notation "π" => Descent.finiteGaloisComponent k L
local notation "gal" => Descent.galoisIndexEquiv k L

private abbrev piece (i : I) := pullback (pair b a d) (π i)

private abbrev incl (i : I) : piece b a d i ⟶ Z.left := pullback.fst _ _

private theorem partition : IsIso (Sigma.desc (incl b a d)) :=
  FinitaryPreExtensive.isIso_sigmaDesc_fst π (pair b a d)
    (Descent.finiteGaloisComponent_isIso_desc k L)

private theorem translated (i : I) :
    incl b a d i ≫ d.left = incl b a d i ≫ a.left ≫ (translate b (gal i)).left := by
  let t := incl b a d i
  let r := pullback.snd (pair b a d) (π i)
  have he : t ≫ pair b a d = r ≫ π i := pullback.condition
  have ha : t ≫ a.left ≫ projL = r := by
    have hh := congrArg (fun f => f ≫ Descent.fst p) he
    simpa only [Category.assoc, pair, Descent.fst, pullback.lift_fst,
      Descent.finiteGaloisComponent_fst, Category.comp_id] using hh
  apply pullback.hom_ext
  · change (t ≫ d.left) ≫ projL = (t ≫ a.left ≫ (translate b (gal i)).left) ≫ projL
    rw [Category.assoc, Category.assoc, Category.assoc, translate_first, ← Category.assoc a.left,
      ← Category.assoc t (a.left ≫ projL), ha]
    have hh := congrArg (fun f => f ≫ Descent.snd p) he
    simpa only [Category.assoc, pair, Descent.snd, pullback.lift_snd,
      Descent.finiteGaloisComponent_snd] using! hh
  · change (_ ≫ d.left) ≫ (U).hom = (_ ≫ a.left ≫ (translate b (gal i)).left) ≫ (U).hom
    simp only [Category.assoc, Over.w]

private theorem pair_of_translated (i : I) (t : W ⟶ Z)
    (ht : t ≫ d = (t ≫ a) ≫ translate b (gal i)) :
    t.left ≫ pair b a d = (t.left ≫ a.left ≫ projL) ≫ π i := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, Descent.finiteGaloisComponent_fst, Category.comp_id]
    simp [pair]
  · rw [Category.assoc, Category.assoc, Descent.finiteGaloisComponent_snd]
    change t.left ≫ (pair b a d ≫ pullback.snd p p) =
      (t.left ≫ a.left ≫ projL) ≫ (arrow k L (gal i)).left
    have h := congrArg (fun f => f.left) ht
    simp only [Over.comp_left] at h
    rw [pair, pullback.lift_snd, ← Category.assoc, h, Category.assoc, translate_first]
    simp only [Category.assoc]

private theorem hom_ext {Y : Over T} (f g : Z ⟶ Y)
    (h : ∀ {W : Over T} (t : W ⟶ Z) (σ : L ≃ₐ[k] L),
      t ≫ d = (t ≫ a) ≫ translate b σ → t ≫ f = t ≫ g) : f = g := by
  have := partition b a d
  apply Over.OverMorphism.ext
  apply (cancel_epi (Sigma.desc (incl b a d))).mp
  apply Sigma.hom_ext
  intro i
  rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc]
  let t : Over.mk (incl b a d i ≫ Z.hom) ⟶ Z := Over.homMk (incl b a d i)
  have ht : t ≫ d = (t ≫ a) ≫ translate b (gal i) := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left, Over.comp_left, Category.assoc]
    exact translated b a d i
  exact congrArg (fun m => m.left) (h t _ ht)

variable {G : GroupScheme T}
    (m : (L ≃ₐ[k] L) → ((Over.pullback b).obj (GaloisCocycle.cover k L) ⟶ G.X))

private def compare : Z ⟶ G.X := by
  have := partition b a d
  refine Over.homMk (inv (Sigma.desc (incl b a d)) ≫
    Sigma.desc (fun i => incl b a d i ≫ a.left ≫ (m (gal i)).left)) ?_
  apply (cancel_epi (Sigma.desc (incl b a d))).mp
  rw [Category.assoc, IsIso.hom_inv_id_assoc]
  apply Sigma.hom_ext
  intro i
  rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc]
  simp only [Category.assoc, Over.w]

private theorem compare_incl (i : I) :
    incl b a d i ≫ (compare b a d m).left =
      incl b a d i ≫ a.left ≫ (m (gal i)).left := by
  have := partition b a d
  have hi : incl b a d i ≫ inv (Sigma.desc (incl b a d)) = Sigma.ι (piece b a d) i := by
    apply (cancel_mono (Sigma.desc (incl b a d))).mp
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Sigma.ι_comp_desc]
  change incl b a d i ≫ inv (Sigma.desc (incl b a d)) ≫ Sigma.desc _ = _
  rw [← Category.assoc, hi, Sigma.ι_comp_desc]

private theorem compare_of_translated (t : W ⟶ Z) (σ : L ≃ₐ[k] L)
    (ht : t ≫ d = (t ≫ a) ≫ translate b σ) :
    t ≫ compare b a d m = (t ≫ a) ≫ m σ := by
  obtain ⟨i, rfl⟩ := (gal).surjective σ
  let r := pullback.lift t.left (t.left ≫ a.left ≫ projL) (pair_of_translated b a d i t ht)
  have hr : r ≫ incl b a d i = t.left := pullback.lift_fst _ _ _
  apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.comp_left, Over.comp_left, Category.assoc, ← hr, Category.assoc,
    compare_incl, Category.assoc]

private theorem compare_comp (t : W ⟶ Z) :
    compare b (t ≫ a) (t ≫ d) m = t ≫ compare b a d m := by
  apply hom_ext b (t ≫ a) (t ≫ d)
  intro Y r σ h
  rw [compare_of_translated _ _ _ _ r σ h, ← Category.assoc r t]
  have h' : (r ≫ t) ≫ d = ((r ≫ t) ≫ a) ≫ translate b σ := by
    simpa only [Category.assoc] using h
  rw [← Category.assoc r t, compare_of_translated _ _ _ _ (r ≫ t) σ h']

private theorem compare_translate (σ : L ≃ₐ[k] L) :
    compare b a (a ≫ translate b σ) m = a ≫ m σ := by
  simpa only [Category.id_comp] using compare_of_translated b a (a ≫ translate b σ) m
    (𝟙 _) σ (by simp)

variable (hm : ∀ σ τ, m (σ * τ) = m σ * (translate b σ ≫ m τ))

/-- On the pullback of a finite Galois cover, crossed coefficients give a
cocycle with values in any group scheme on the new base. -/
def ofValues (hm : ∀ σ τ, m (σ * τ) = m σ * (translate b σ ≫ m τ)) : Cocycle G U where
  toFun x y := compare b x y m
  naturality t x y := compare_comp b x y m t
  cocycle x y z := by
    apply hom_ext b x y
    intro Y t σ hσ
    simp only [MonObj.comp_mul, ← compare_comp]
    apply hom_ext b (t ≫ y) (t ≫ z)
    intro W s τ hτ
    simp only [MonObj.comp_mul, ← compare_comp]
    have hσ' : s ≫ t ≫ y = (s ≫ t ≫ x) ≫ translate b σ := by
      rw [hσ, Category.assoc s (t ≫ x)]
    have hστ : s ≫ t ≫ z = (s ≫ t ≫ x) ≫ translate b (σ * τ) := by
      rw [hτ, hσ', Category.assoc]
      simp only [translate, arrow_mul, Functor.map_comp, Category.assoc]
    rw [show compare b (s ≫ t ≫ y) (s ≫ t ≫ z) m =
      (s ≫ t ≫ y) ≫ m τ by rw [hτ, compare_translate], hστ, compare_translate, hσ', compare_translate,
      hm, MonObj.comp_mul, Category.assoc (s ≫ t ≫ x)]

/-- Evaluation on a translated pair recovers the given coefficient. -/
theorem ofValues_apply (σ : L ≃ₐ[k] L) :
    (ofValues b m hm).toFun a (a ≫ translate b σ) = a ≫ m σ :=
  compare_translate b a m σ

end Langlands.Stabilization.TwistedElliptic.Adelic.GaloisCover
