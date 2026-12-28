import Langlands.Stabilization.TwistedElliptic.ObstructionClass
import Langlands.Stabilization.TwistedElliptic.TransporterClassAlgebra
import Langlands.Stabilization.TwistedElliptic.TransporterInputs

/-! # The class of a transporter: the geometric frame

Flat descent along covers of the geometric adelic spectrum, and lifted
conjugation in the sense of `LiftedConjugation`. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

namespace TransporterConcrete

open GroupScheme Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]

/-- The spectrum of the geometric adeles, as a test scheme over the ground field. -/
abbrev base (F : Type u) [Field F] [NumberField F] : Over (Spec (CommRingCat.of F)) :=
  (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (GeomAdeles F)))

/-- A flat surjective morphism locally of finite presentation onto `base F`. -/
structure Cover (F : Type u) [Field F] [NumberField F] where
  U : Over (Spec (CommRingCat.of F))
  p : U ⟶ base F
  flat : Flat p.left
  surjective : Surjective p.left
  presentation : LocallyOfFinitePresentation p.left

namespace Cover

variable (c d : Cover F)

/-- Covers are epimorphisms. -/
theorem cancel {X : Over (Spec (CommRingCat.of F))} {a b : base F ⟶ X}
    (h : c.p ≫ a = c.p ≫ b) : a = b := by
  have := c.flat
  have := c.surjective
  have := Flat.epi_of_flat_of_surjective c.p.left
  apply Over.OverMorphism.ext
  rw [← cancel_epi c.p.left]
  simpa only [Over.comp_left] using congrArg CommaMorphism.left h

/-- Morphisms out of a cover that agree on the two projections descend. -/
theorem descend {X : Over (Spec (CommRingCat.of F))} (e : c.U ⟶ X)
    (he : ∀ (W : Over (Spec (CommRingCat.of F))) (g₁ g₂ : W ⟶ c.U),
      g₁ ≫ c.p = g₂ ≫ c.p → g₁ ≫ e = g₂ ≫ e) :
    ∃ b : base F ⟶ X, c.p ≫ b = e := by
  have := c.flat
  have := c.surjective
  have := c.presentation
  have key : ∀ {W : Scheme} (g₁ g₂ : W ⟶ c.U.left), g₁ ≫ c.p.left = g₂ ≫ c.p.left →
      g₁ ≫ e.left = g₂ ≫ e.left := by
    intro W g₁ g₂ hg
    let W' : Over (Spec (CommRingCat.of F)) := Over.mk (g₁ ≫ c.U.hom)
    let g₁' : W' ⟶ c.U := Over.homMk g₁ rfl
    let g₂' : W' ⟶ c.U := Over.homMk g₂ (by
      change g₂ ≫ c.U.hom = g₁ ≫ c.U.hom
      rw [← Over.w c.p, reassoc_of% hg])
    have h := he W' g₁' g₂' (Over.OverMorphism.ext (by simpa [g₁', g₂'] using hg))
    simpa [g₁', g₂'] using congrArg CommaMorphism.left h
  have := Flat.epi_of_flat_of_surjective c.p.left
  refine ⟨Over.homMk (EffectiveEpi.desc c.p.left e.left key) ?_, ?_⟩
  · rw [← cancel_epi c.p.left, EffectiveEpi.fac_assoc, Over.w e, Over.w c.p]
  · apply Over.OverMorphism.ext
    simp [EffectiveEpi.fac]

/-- The identity cover. -/
def refl : Cover F where
  U := base F
  p := 𝟙 _
  flat := by rw [Over.id_left]; infer_instance
  surjective := by rw [Over.id_left]; infer_instance
  presentation := by rw [Over.id_left]; infer_instance

/-- The fibre product of the cover with a morphism to `base F`. -/
def pull {X : Over (Spec (CommRingCat.of F))} (g : X ⟶ base F) :
    Over (Spec (CommRingCat.of F)) :=
  Over.mk (pullback.snd c.p.left g.left ≫ X.hom)

/-- The first projection of the fibre product. -/
def pullFst {X : Over (Spec (CommRingCat.of F))} (g : X ⟶ base F) : c.pull g ⟶ c.U :=
  Over.homMk (pullback.fst c.p.left g.left) (by
    change pullback.fst c.p.left g.left ≫ c.U.hom = pullback.snd c.p.left g.left ≫ X.hom
    rw [← Over.w c.p, pullback.condition_assoc, Over.w g])

/-- The second projection of the fibre product. -/
def pullSnd {X : Over (Spec (CommRingCat.of F))} (g : X ⟶ base F) : c.pull g ⟶ X :=
  Over.homMk (pullback.snd c.p.left g.left) rfl

theorem pull_condition {X : Over (Spec (CommRingCat.of F))} (g : X ⟶ base F) :
    c.pullFst g ≫ c.p = c.pullSnd g ≫ g := by
  apply Over.OverMorphism.ext
  simp only [Over.comp_left]
  exact pullback.condition

theorem pullSnd_flat {X : Over (Spec (CommRingCat.of F))} (g : X ⟶ base F) :
    Flat (c.pullSnd g).left := by
  have := c.flat
  change Flat (pullback.snd c.p.left g.left)
  infer_instance

theorem pullSnd_surjective {X : Over (Spec (CommRingCat.of F))} (g : X ⟶ base F) :
    Surjective (c.pullSnd g).left := by
  have := c.surjective
  change Surjective (pullback.snd c.p.left g.left)
  infer_instance

theorem pullSnd_presentation {X : Over (Spec (CommRingCat.of F))} (g : X ⟶ base F) :
    LocallyOfFinitePresentation (c.pullSnd g).left := by
  have := c.presentation
  change LocallyOfFinitePresentation (pullback.snd c.p.left g.left)
  infer_instance

/-- The pullback of a cover along an endomorphism of `base F`. -/
def along (g : base F ⟶ base F) : Cover F where
  U := c.pull g
  p := c.pullSnd g
  flat := c.pullSnd_flat g
  surjective := c.pullSnd_surjective g
  presentation := c.pullSnd_presentation g

/-- A common refinement of two covers. -/
def inter : Cover F where
  U := c.pull d.p
  p := c.pullSnd d.p ≫ d.p
  flat := by
    have := c.pullSnd_flat d.p
    have := d.flat
    rw [Over.comp_left]
    infer_instance
  surjective := by
    have := c.pullSnd_surjective d.p
    have := d.surjective
    rw [Over.comp_left]
    infer_instance
  presentation := by
    have := c.pullSnd_presentation d.p
    have := d.presentation
    rw [Over.comp_left]
    infer_instance

theorem inter_fst : c.pullFst d.p ≫ c.p = (c.inter d).p := c.pull_condition d.p

theorem inter_snd : c.pullSnd d.p ≫ d.p = (c.inter d).p := rfl

end Cover

/-! ### Lifted conjugation on covers -/

section Lifted

variable {C H : GroupScheme (Spec (CommRingCat.of F))} (π : C ⟶ H) (Z : SubgroupFunctor H)

/-- A witness of `LiftedConjugation π Z h a b` on a chosen cover with chosen lift `k`. -/
def Witness (h : WidePoints H) (a b : WidePoints C) (c : Cover F) (k : c.U ⟶ C.X) : Prop :=
  (c.p ≫ h) * (k ≫ π.hom.hom)⁻¹ ∈ Z.carrier c.U ∧ c.p ≫ b = k * (c.p ≫ a) * k⁻¹

theorem lifted_iff {h : WidePoints H} {a b : WidePoints C} :
    LiftedConjugation π Z h a b ↔ ∃ (c : Cover F) (k : c.U ⟶ C.X), Witness π Z h a b c k := by
  constructor
  · rintro ⟨U, p, k, h1, h2, h3, h4, h5⟩
    exact ⟨⟨U, p, h1, h2, h3⟩, k, h4, h5⟩
  · rintro ⟨c, k, h4, h5⟩
    exact ⟨c.U, c.p, k, c.flat, c.surjective, c.presentation, h4, h5⟩

/-- Points of the kernel of `π` modulo `Z` are central. -/
def KernelCentral : Prop :=
  ∀ (W : Over (Spec (CommRingCat.of F))) (g : W ⟶ C.X),
    g ≫ π.hom.hom ∈ Z.carrier W → g ∈ (center C).carrier W

variable {π Z}

omit [NumberField F] in
theorem lift_pull {W W' : Over (Spec (CommRingCat.of F))} {x : W ⟶ H.X} {k : W ⟶ C.X}
    (hk : x * (k ≫ π.hom.hom)⁻¹ ∈ Z.carrier W) (q : W' ⟶ W) :
    (q ≫ x) * ((q ≫ k) ≫ π.hom.hom)⁻¹ ∈ Z.carrier W' := by
  have h := Z.comp_mem q hk
  rwa [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc] at h

omit [NumberField F] in
theorem conj_pull {W W' : Over (Spec (CommRingCat.of F))} {x y k : W ⟶ C.X}
    (h : x = k * y * k⁻¹) (q : W' ⟶ W) :
    q ≫ x = (q ≫ k) * (q ≫ y) * (q ≫ k)⁻¹ := by
  rw [h, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv]

omit [NumberField F] in
/-- Two lifts of the same point differ by a central point. -/
theorem lift_conj (hZ : KernelCentral π Z) {W : Over (Spec (CommRingCat.of F))} {x : W ⟶ H.X}
    {k k' : W ⟶ C.X} (hk : x * (k ≫ π.hom.hom)⁻¹ ∈ Z.carrier W)
    (hk' : x * (k' ≫ π.hom.hom)⁻¹ ∈ Z.carrier W) (y : W ⟶ C.X) :
    k * y * k⁻¹ = k' * y * k'⁻¹ := by
  have hmem : (k * k'⁻¹) ≫ π.hom.hom ∈ Z.carrier W := by
    have e : (k * k'⁻¹) ≫ π.hom.hom =
        (x * (k ≫ π.hom.hom)⁻¹)⁻¹ * (x * (k' ≫ π.hom.hom)⁻¹) := by
      rw [MonObj.mul_comp, GrpObj.inv_comp]
      group
    rw [e]
    exact (Z.carrier W).mul_mem ((Z.carrier W).inv_mem hk) hk'
  have hc := hZ W _ hmem W (𝟙 W) (k' * y * k'⁻¹)
  rw [Category.id_comp] at hc
  calc k * y * k⁻¹ = (k * k'⁻¹) * (k' * y * k'⁻¹) * (k * k'⁻¹)⁻¹ := by group
    _ = (k' * y * k'⁻¹) * (k * k'⁻¹) * (k * k'⁻¹)⁻¹ := by rw [hc.eq]
    _ = k' * y * k'⁻¹ := by group

theorem witness_pull {c : Cover F} {k : c.U ⟶ C.X} {h : WidePoints H} {a b : WidePoints C}
    (hw : Witness π Z h a b c k) {W : Over (Spec (CommRingCat.of F))} (q : W ⟶ c.U)
    (p' : W ⟶ base F) (hq : q ≫ c.p = p') :
    (p' ≫ h) * ((q ≫ k) ≫ π.hom.hom)⁻¹ ∈ Z.carrier W ∧
      p' ≫ b = (q ≫ k) * (p' ≫ a) * (q ≫ k)⁻¹ := by
  subst hq
  exact ⟨by simpa only [Category.assoc] using lift_pull hw.1 q,
    by simpa only [Category.assoc] using conj_pull hw.2 q⟩

variable (π Z)

theorem lifted_unique (hZ : KernelCentral π Z) {h : WidePoints H} {a b b' : WidePoints C}
    (h₁ : LiftedConjugation π Z h a b) (h₂ : LiftedConjugation π Z h a b') : b = b' := by
  obtain ⟨c, k, hk, hb⟩ := (lifted_iff π Z).1 h₁
  obtain ⟨c', k', hk', hb'⟩ := (lifted_iff π Z).1 h₂
  apply (c.inter c').cancel
  obtain ⟨l1, e1⟩ := witness_pull (Z := Z) (W := (c.inter c').U) ⟨hk, hb⟩ (c.pullFst c'.p) _ (c.inter_fst c')
  obtain ⟨l2, e2⟩ := witness_pull (Z := Z) (W := (c.inter c').U) ⟨hk', hb'⟩ (c.pullSnd c'.p) _ (c.inter_snd c')
  exact e1.trans ((lift_conj hZ l1 l2 _).trans e2.symm)

theorem lifted_mul (hZ : KernelCentral π Z) {h : WidePoints H} {a b a' b' : WidePoints C}
    (h₁ : LiftedConjugation π Z h a b) (h₂ : LiftedConjugation π Z h a' b') :
    LiftedConjugation π Z h (a * a') (b * b') := by
  obtain ⟨c, k, hk, hb⟩ := (lifted_iff π Z).1 h₁
  obtain ⟨c', k', hk', hb'⟩ := (lifted_iff π Z).1 h₂
  obtain ⟨l1, e1⟩ := witness_pull (Z := Z) (W := (c.inter c').U) ⟨hk, hb⟩ (c.pullFst c'.p) _ (c.inter_fst c')
  obtain ⟨l2, e2⟩ := witness_pull (Z := Z) (W := (c.inter c').U) ⟨hk', hb'⟩ (c.pullSnd c'.p) _ (c.inter_snd c')
  refine (lifted_iff π Z).2 ⟨c.inter c', _, l1, ?_⟩
  set p := (c.inter c').p
  set K₁ : (c.inter c').U ⟶ C.X := c.pullFst c'.p ≫ k
  set K₂ : (c.inter c').U ⟶ C.X := c.pullSnd c'.p ≫ k'
  calc p ≫ (b * b') = (p ≫ b) * (p ≫ b') := MonObj.comp_mul _ _ _
    _ = (K₁ * (p ≫ a) * K₁⁻¹) * (K₂ * (p ≫ a') * K₂⁻¹) := by rw [e1, e2]
    _ = (K₁ * (p ≫ a) * K₁⁻¹) * (K₁ * (p ≫ a') * K₁⁻¹) := by rw [lift_conj hZ l2 l1]
    _ = K₁ * ((p ≫ a) * (p ≫ a')) * K₁⁻¹ := by group
    _ = K₁ * (p ≫ (a * a')) * K₁⁻¹ := by rw [MonObj.comp_mul]

theorem lifted_comp {h h' : WidePoints H} {a b e : WidePoints C}
    (hN : ∀ (W : Over (Spec (CommRingCat.of F))) (q : W ⟶ base F) (m : W ⟶ H.X),
      m ∈ Z.carrier W → (q ≫ h') * m * (q ≫ h')⁻¹ ∈ Z.carrier W)
    (h₁ : LiftedConjugation π Z h a b) (h₂ : LiftedConjugation π Z h' b e) :
    LiftedConjugation π Z (h' * h) a e := by
  obtain ⟨c, k, hk, hb⟩ := (lifted_iff π Z).1 h₁
  obtain ⟨c', k', hk', hb'⟩ := (lifted_iff π Z).1 h₂
  obtain ⟨l1, e1⟩ := witness_pull (Z := Z) (W := (c.inter c').U) ⟨hk, hb⟩ (c.pullFst c'.p) _ (c.inter_fst c')
  obtain ⟨l2, e2⟩ := witness_pull (Z := Z) (W := (c.inter c').U) ⟨hk', hb'⟩ (c.pullSnd c'.p) _ (c.inter_snd c')
  set p := (c.inter c').p
  set K₁ : (c.inter c').U ⟶ C.X := c.pullFst c'.p ≫ k
  set K₂ : (c.inter c').U ⟶ C.X := c.pullSnd c'.p ≫ k'
  refine (lifted_iff π Z).2 ⟨c.inter c', K₂ * K₁, ?_, ?_⟩
  · have hmem := (Z.carrier _).mul_mem (hN _ p _ l1) l2
    have e : (p ≫ (h' * h)) * ((K₂ * K₁) ≫ π.hom.hom)⁻¹ =
        (p ≫ h') * ((p ≫ h) * (K₁ ≫ π.hom.hom)⁻¹) * (p ≫ h')⁻¹ *
          ((p ≫ h') * (K₂ ≫ π.hom.hom)⁻¹) := by
      rw [MonObj.comp_mul, MonObj.mul_comp]
      group
    rw [e]
    exact hmem
  · calc p ≫ e = K₂ * (p ≫ b) * K₂⁻¹ := e2
      _ = K₂ * (K₁ * (p ≫ a) * K₁⁻¹) * K₂⁻¹ := by rw [e1]
      _ = (K₂ * K₁) * (p ≫ a) * (K₂ * K₁)⁻¹ := by group

theorem lifted_inner (e a : WidePoints C) :
    LiftedConjugation π Z (wideMap π e) a (e * a * e⁻¹) := by
  refine (lifted_iff π Z).2 ⟨Cover.refl, e, ?_, ?_⟩
  · change (𝟙 _ ≫ (e ≫ π.hom.hom)) * (e ≫ π.hom.hom)⁻¹ ∈ Z.carrier _
    rw [Category.id_comp, mul_inv_cancel]
    exact (Z.carrier _).one_mem
  · change 𝟙 _ ≫ (e * a * e⁻¹) = e * (𝟙 _ ≫ a) * e⁻¹
    simp only [Category.id_comp]

theorem lifted_neutral {m h : WidePoints H} {a b : WidePoints C} (hm : m ∈ Z.carrier (base F))
    (h₁ : LiftedConjugation π Z h a b) : LiftedConjugation π Z (m * h) a b := by
  obtain ⟨c, k, hk, hb⟩ := (lifted_iff π Z).1 h₁
  refine (lifted_iff π Z).2 ⟨c, k, ?_, hb⟩
  rw [MonObj.comp_mul, mul_assoc]
  exact (Z.carrier _).mul_mem (Z.comp_mem c.p hm) hk

/-- The Galois action on the geometric adelic spectrum. -/
def rho (σ : Gal F) : base F ⟶ base F :=
  (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (sigma σ)).op

theorem action_eq_rho (G : GroupScheme (Spec (CommRingCat.of F))) (σ : Gal F)
    (x : WidePoints G) : action G σ x = rho σ ≫ x := rfl

theorem lifted_act (σ : Gal F) {h : WidePoints H} {a b : WidePoints C}
    (h₁ : LiftedConjugation π Z h a b) :
    LiftedConjugation π Z (action H σ h) (action C σ a) (action C σ b) := by
  obtain ⟨c, k, hk, hb⟩ := (lifted_iff π Z).1 h₁
  obtain ⟨l, e⟩ := witness_pull (Z := Z) ⟨hk, hb⟩ (c.pullFst (rho σ))
    (c.pullSnd (rho σ) ≫ rho σ) (c.pull_condition (rho σ))
  refine (lifted_iff π Z).2 ⟨c.along (rho σ), c.pullFst (rho σ) ≫ k, ?_, ?_⟩
  · change (c.pullSnd (rho σ) ≫ (rho σ ≫ h)) * ((c.pullFst (rho σ) ≫ k) ≫ π.hom.hom)⁻¹ ∈
      Z.carrier (c.pull (rho σ))
    simpa only [Category.assoc] using l
  · change c.pullSnd (rho σ) ≫ (rho σ ≫ b) = (c.pullFst (rho σ) ≫ k) *
      (c.pullSnd (rho σ) ≫ (rho σ ≫ a)) * (c.pullFst (rho σ) ≫ k)⁻¹
    simpa only [Category.assoc] using e

theorem lifted_image {h : WidePoints H} {a b : WidePoints C}
    (hcomm : ∀ (W : Over (Spec (CommRingCat.of F))) (m : W ⟶ H.X) (y : W ⟶ C.X),
      m ∈ Z.carrier W → Commute m (y ≫ π.hom.hom))
    (h₁ : LiftedConjugation π Z h a b) : wideMap π b = h * wideMap π a * h⁻¹ := by
  obtain ⟨c, k, hk, hb⟩ := (lifted_iff π Z).1 h₁
  apply c.cancel
  change c.p ≫ (b ≫ π.hom.hom) = c.p ≫ (h * (a ≫ π.hom.hom) * h⁻¹)
  set m := (c.p ≫ h) * (k ≫ π.hom.hom)⁻¹
  have hh : c.p ≫ h = m * (k ≫ π.hom.hom) := by simp [m]
  calc c.p ≫ (b ≫ π.hom.hom) = (c.p ≫ b) ≫ π.hom.hom := (Category.assoc _ _ _).symm
    _ = (k * (c.p ≫ a) * k⁻¹) ≫ π.hom.hom := by rw [hb]
    _ = m * ((k * (c.p ≫ a) * k⁻¹) ≫ π.hom.hom) * m⁻¹ := by
      rw [(hcomm _ _ _ hk).eq, mul_inv_cancel_right]
    _ = (m * (k ≫ π.hom.hom)) * ((c.p ≫ a) ≫ π.hom.hom) * (m * (k ≫ π.hom.hom))⁻¹ := by
      rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp]
      group
    _ = (c.p ≫ h) * (c.p ≫ (a ≫ π.hom.hom)) * (c.p ≫ h)⁻¹ := by
      rw [← hh, Category.assoc]
    _ = c.p ≫ (h * (a ≫ π.hom.hom) * h⁻¹) := by
      rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv]

/-- A lift after a cover gives a lifted conjugation of every point, by descent. -/
theorem lifted_exists (hZ : KernelCentral π Z) {h : WidePoints H} (c : Cover F)
    (k : c.U ⟶ C.X) (hk : (c.p ≫ h) * (k ≫ π.hom.hom)⁻¹ ∈ Z.carrier c.U) (a : WidePoints C) :
    ∃ b, LiftedConjugation π Z h a b := by
  obtain ⟨b, hb⟩ := c.descend (k * (c.p ≫ a) * k⁻¹) (by
    intro W g₁ g₂ hg
    have hg' : g₁ ≫ c.p ≫ h = g₂ ≫ c.p ≫ h := by
      rw [← Category.assoc, hg, Category.assoc]
    have l1 := lift_pull hk g₁
    have l2 := lift_pull hk g₂
    rw [← hg'] at l2
    calc g₁ ≫ (k * (c.p ≫ a) * k⁻¹) = (g₁ ≫ k) * ((g₁ ≫ c.p) ≫ a) * (g₁ ≫ k)⁻¹ := by
          simp only [MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]
      _ = (g₂ ≫ k) * ((g₁ ≫ c.p) ≫ a) * (g₂ ≫ k)⁻¹ := lift_conj hZ l1 l2 _
      _ = (g₂ ≫ k) * ((g₂ ≫ c.p) ≫ a) * (g₂ ≫ k)⁻¹ := by rw [hg]
      _ = g₂ ≫ (k * (c.p ≫ a) * k⁻¹) := by
          simp only [MonObj.comp_mul, GrpObj.comp_inv, Category.assoc])
  exact ⟨b, (lifted_iff π Z).2 ⟨c, k, hk, hb⟩⟩

end Lifted

/-! ### Points, maps and subgroup functors -/

section Helpers

variable {G H K : GroupScheme (Spec (CommRingCat.of F))}

theorem wideMap_apply (f : G ⟶ H) (x : WidePoints G) : wideMap f x = x ≫ f.hom.hom := rfl

theorem wideMap_action (f : G ⟶ H) (σ : Gal F) (x : WidePoints G) :
    wideMap f (action G σ x) = action H σ (wideMap f x) := Category.assoc (rho σ) x f.hom.hom

theorem wideMap_comp (f : G ⟶ H) (g : H ⟶ K) (x : WidePoints G) :
    wideMap (f ≫ g) x = wideMap g (wideMap f x) := by
  change x ≫ (f ≫ g).hom.hom = (x ≫ f.hom.hom) ≫ g.hom.hom
  rw [Grp.comp_hom_hom, Category.assoc]

theorem wideMap_injective {f : G ⟶ H} (hf : IsClosedSubgroup f) :
    Function.Injective (wideMap f) := by
  have := hf.mono_overHom
  intro x y h
  exact (cancel_mono f.hom.hom).1 h

theorem wideMap_diagonal (f : G ⟶ H) (g : Geom G) :
    wideMap f (diagonal G g) =
      diagonal H (G.affinePointsTarget f (CommAlgCat.of F (AlgebraicClosure F)) g) :=
  Category.assoc ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom
    (Algebra.TensorProduct.includeLeft : AlgebraicClosure F →ₐ[F] GeomAdeles F)).op) g f.hom.hom

omit [NumberField F] in
theorem affinePointsTarget_smul (f : G ⟶ H) (σ : Gal F) (g : Geom G) :
    G.affinePointsTarget f (CommAlgCat.of F (AlgebraicClosure F)) (σ • g) =
      σ • G.affinePointsTarget f (CommAlgCat.of F (AlgebraicClosure F)) g :=
  Category.assoc ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom σ.toAlgHom).op) g f.hom.hom

variable {U W : Over (Spec (CommRingCat.of F))}

omit [NumberField F] in
theorem center_commute {g : U ⟶ G.X} (hg : g ∈ (center G).carrier U) (h : U ⟶ G.X) :
    Commute g h := by
  simpa only [Category.id_comp] using hg U (𝟙 U) h

omit [NumberField F] in
theorem center_mem_centralizer (Fs : SubgroupFunctor G) {g : U ⟶ G.X}
    (hg : g ∈ (center G).carrier U) : g ∈ Fs.centralizer.carrier U :=
  fun V a x _ => hg V a x

omit [NumberField F] in
theorem mem_normalizer_of_mem (Fs : SubgroupFunctor G) {g : U ⟶ G.X}
    (hg : g ∈ Fs.carrier U) : g ∈ Fs.normalizer.carrier U := by
  intro V a x hx
  have ha := Fs.comp_mem a hg
  exact ⟨(Fs.carrier V).mul_mem ((Fs.carrier V).mul_mem ha hx) ((Fs.carrier V).inv_mem ha),
    (Fs.carrier V).mul_mem ((Fs.carrier V).mul_mem ((Fs.carrier V).inv_mem ha) hx) ha⟩

omit [NumberField F] in
theorem centralizer_le_normalizer (Fs : SubgroupFunctor G) {g : U ⟶ G.X}
    (hg : g ∈ Fs.centralizer.carrier U) : g ∈ Fs.normalizer.carrier U := by
  intro V a x hx
  have e := (hg V a x hx).eq
  constructor
  · rw [e, mul_inv_cancel_right]
    exact hx
  · rw [mul_assoc, ← e, inv_mul_cancel_left]
    exact hx

omit [NumberField F] in
theorem normalizer_conj_centralizer (Fs : SubgroupFunctor G) {h : U ⟶ G.X}
    (hh : h ∈ Fs.normalizer.carrier U) (q : W ⟶ U) {m : W ⟶ G.X}
    (hm : m ∈ Fs.centralizer.carrier W) :
    (q ≫ h) * m * (q ≫ h)⁻¹ ∈ Fs.centralizer.carrier W := by
  intro V a x hx
  have hx' := (hh V (a ≫ q) x hx).2
  have e := (hm V a _ hx').eq
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc]
  set g := (a ≫ q) ≫ h
  show g * (a ≫ m) * g⁻¹ * x = x * (g * (a ≫ m) * g⁻¹)
  calc g * (a ≫ m) * g⁻¹ * x = g * ((a ≫ m) * (g⁻¹ * x * g)) * g⁻¹ := by group
    _ = g * ((g⁻¹ * x * g) * (a ≫ m)) * g⁻¹ := by rw [e]
    _ = x * (g * (a ≫ m) * g⁻¹) := by group

end Helpers

/-! ### The enlargement and its geometric inputs -/

section Concrete

theorem toral_pull {C H : GroupScheme (Spec (CommRingCat.of F))} {π : C ⟶ H}
    {Z : SubgroupFunctor H} {c : Cover F} {k : c.U ⟶ C.X} {h : WidePoints H}
    (hk : (c.p ≫ h) * (k ≫ π.hom.hom)⁻¹ ∈ Z.carrier c.U) {W : Over (Spec (CommRingCat.of F))}
    (q : W ⟶ c.U) (p' : W ⟶ base F) (hq : q ≫ c.p = p') :
    (p' ≫ h) * ((q ≫ k) ≫ π.hom.hom)⁻¹ ∈ Z.carrier W := by
  subst hq
  simpa only [Category.assoc] using lift_pull hk q

omit [NumberField F] in
theorem toral_conj {A : CommGroupScheme (Spec (CommRingCat.of F))}
    {C : GroupScheme (Spec (CommRingCat.of F))} (φ : A.toGrp ⟶ C)
    {W : Over (Spec (CommRingCat.of F))} (k e : W ⟶ A.toGrp.X) :
    (k ≫ φ.hom.hom) * (e ≫ φ.hom.hom) * (k ≫ φ.hom.hom)⁻¹ = e ≫ φ.hom.hom := by
  rw [← MonObj.mul_comp, ← GrpObj.inv_comp, ← MonObj.mul_comp, mul_comm k e, mul_inv_cancel_right]

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}

theorem stableCover_mem (P : Enlargement M R) {W : Over (Spec (CommRingCat.of F))}
    (y : W ⟶ R.CI.X) :
    y ≫ P.stableCover.hom.hom ∈ (SubgroupFunctor.range P.i).carrier W := by
  have h1 : y ≫ (R.πI ≫ R.dI ≫ identityComponentι M.I ≫ M.i).hom.hom ∈
      (SubgroupFunctor.range M.i).carrier W := by
    refine SubgroupFunctor.mem_range.2 ⟨y ≫ (R.πI ≫ R.dI ≫ identityComponentι M.I).hom.hom, ?_⟩
    simp only [Grp.comp_hom_hom, Category.assoc]
  rw [← P.restrict] at h1
  have e : P.stableCover = (R.πI ≫ R.dI ≫ identityComponentι M.I ≫ M.i) ≫ P.j := by
    rw [← R.square]
    simp only [Enlargement.stableCover, Enlargement.ambientCover, Category.assoc]
  rw [e, Grp.comp_hom_hom, ← Category.assoc]
  exact h1

theorem stableTorus_mem (P : Enlargement M R) {W : Over (Spec (CommRingCat.of F))}
    (y : W ⟶ P.S.toGrp.X) :
    y ≫ P.stableTorus.hom.hom ∈ (SubgroupFunctor.range P.i).carrier W := by
  have h : y ≫ P.s.hom.hom ∈ (SubgroupFunctor.range P.s).carrier W := ⟨y, rfl⟩
  rw [P.intersection] at h
  rw [Enlargement.stableTorus, Grp.comp_hom_hom, ← Category.assoc]
  exact h

theorem stableTorus_eq (P : Enlargement M R) (s : WidePoints P.S.toGrp) :
    wideMap P.stableTorus s = wideMap P.t (wideMap P.s s) :=
  wideMap_comp _ _ _

/-- Central geometric points lie in the maximal torus `R.T`. -/
theorem central_mem_torus (R : TorusResolution M.i) {z : Geom L.group} (hz : IsCentralPoint z) :
    ∃ z' : Geom R.T.toGrp,
      GroupScheme.affinePointsTarget R.T.toGrp R.t (CommAlgCat.of F (AlgebraicClosure F)) z' = z := by
  have h : z ∈ (SubgroupFunctor.range R.t).carrier _ := by
    rw [R.centralizes]
    exact center_mem_centralizer _ hz
  obtain ⟨z', hz'⟩ := h
  exact ⟨z', hz'⟩

theorem torus_point (P : Enlargement M R) {b : Geom L.group} {b' : Geom R.T.toGrp}
    (hb : GroupScheme.affinePointsTarget R.T.toGrp R.t (CommAlgCat.of F (AlgebraicClosure F)) b' = b) :
    ∃ β : WidePoints P.T.toGrp, wideMap P.t β = P.constantPoint b ∧
      wideMap P.v β ∈ (diagonal R.V.toGrp).range := by
  refine ⟨diagonal _ (GroupScheme.affinePointsTarget R.T.toGrp P.incl _ b'), ?_, ?_⟩
  · rw [wideMap_diagonal]
    show _ = wideMap P.j (diagonal _ b)
    rw [wideMap_diagonal, ← hb]
    congr 1
    show (b' ≫ P.incl.hom.hom) ≫ P.t.hom.hom = (b' ≫ R.t.hom.hom) ≫ P.j.hom.hom
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, P.incl_spec]
  · rw [wideMap_diagonal]
    exact ⟨_, rfl⟩

theorem geometric_lift (R : TorusResolution M.i) (c : Geom R.CG)
    (hc : IsCentralPoint
      (R.CG.affinePointsTarget (R.πG ≫ R.dG) (CommAlgCat.of F (AlgebraicClosure F)) c)) :
    ∃ e ∈ (diagonal R.Tsc.toGrp).range, diagonal R.CG c = wideMap R.tsc e := by
  obtain ⟨z', hz'⟩ := central_mem_torus R hc
  have h : c ∈ ((SubgroupFunctor.range R.t).comap (R.πG ≫ R.dG)).carrier _ := ⟨z', hz'⟩
  rw [← R.preimage] at h
  obtain ⟨e, he⟩ := SubgroupFunctor.mem_range.1 h
  refine ⟨diagonal R.Tsc.toGrp e, ⟨e, rfl⟩, ?_⟩
  rw [wideMap_diagonal]
  exact congrArg _ he.symm

theorem ambient_preimage (P : Enlargement M R) (g : WidePoints R.CG)
    (hg : wideMap P.ambientCover g ∈ (wideMap P.t).range) : g ∈ (wideMap R.tsc).range := by
  obtain ⟨τ, hτ⟩ := hg
  have h1 : g ≫ (R.πG ≫ R.dG).hom.hom ∈
      ((SubgroupFunctor.range P.t).comap P.j).carrier (base F) := by
    rw [SubgroupFunctor.mem_comap]
    refine ⟨τ, ?_⟩
    change wideMap P.t τ = _
    rw [hτ]
    simp only [wideMap_apply, Enlargement.ambientCover, Grp.comp_hom_hom, Category.assoc]
  rw [P.restrictT] at h1
  have h2 : g ∈ ((SubgroupFunctor.range R.t).comap (R.πG ≫ R.dG)).carrier (base F) := h1
  rw [← R.preimage] at h2
  obtain ⟨e, he⟩ := h2
  exact ⟨e, he⟩

theorem v_stable (P : Enlargement M R) (s : WidePoints P.S.toGrp) :
    wideMap P.v (wideMap P.s s) = 1 := by
  have h : s ≫ P.s.hom.hom ∈ (SubgroupFunctor.range P.s).carrier (base F) := ⟨s, rfl⟩
  rw [← P.quotient.2.2.2, mem_range_kernelι_iff] at h
  exact h

/-- The geometric inputs of the transporter computation: lifts along the simply
connected covers, local constancy of the Galois action, and factorizations of points. -/
structure Inputs (P : Enlargement M R) : Prop where
  stable_kernel : KernelCentral P.stableCover (SubgroupFunctor.range P.i).centralizer
  ambient_kernel : KernelCentral P.ambientCover (center P.H)
  ambient_centralizes : ∀ (W : Over (Spec (CommRingCat.of F))) (g : W ⟶ R.CG.X),
    g ≫ P.ambientCover.hom.hom ∈ (SubgroupFunctor.range P.i).centralizer.carrier W →
      g ∈ (SubgroupFunctor.range R.lift).centralizer.carrier W
  stable_toral : ∀ s : WidePoints P.S.toGrp, ∃ (c : Cover F) (k : c.U ⟶ R.Ssc.toGrp.X),
    (c.p ≫ wideMap P.stableTorus s) * ((k ≫ R.s.hom.hom) ≫ P.stableCover.hom.hom)⁻¹ ∈
      (SubgroupFunctor.range P.i).centralizer.carrier c.U
  ambient_toral : ∀ τ : WidePoints P.T.toGrp, ∃ (c : Cover F) (k : c.U ⟶ R.Tsc.toGrp.X),
    (c.p ≫ wideMap P.t τ) * ((k ≫ R.tsc.hom.hom) ≫ P.ambientCover.hom.hom)⁻¹ ∈
      (center P.H).carrier c.U
  stable_preimage : ∀ g : WidePoints R.CI,
    wideMap P.stableCover g ∈ (wideMap P.t).range → g ∈ (wideMap R.s).range
  center_enlarged : ∀ z : Geom L.group, IsCentralPoint z →
    P.constantPoint z ∈ (center P.H).carrier (base F)
  centerJ_torus : ∀ b ∈ L.centerJ q, ∃ b' : Geom R.T.toGrp,
    GroupScheme.affinePointsTarget R.T.toGrp R.t (CommAlgCat.of F (AlgebraicClosure F)) b' = b
  centerJ_centralizes : ∀ b ∈ L.centerJ q,
    P.constantPoint b ∈ (SubgroupFunctor.range P.i).centralizer.carrier (base F)
  stable_lc : ∀ c : WidePoints R.CI, IsLocallyConstant fun σ : Gal F => action R.CI σ c
  ambient_lc : ∀ c : WidePoints R.CG, IsLocallyConstant fun σ : Gal F => action R.CG σ c
  geometric_factor : ∀ g : Geom L.group, ∃ (U : Geom R.CG) (z : Geom L.group),
    IsCentralPoint z ∧
      g = R.CG.affinePointsTarget (R.πG ≫ R.dG) (CommAlgCat.of F (AlgebraicClosure F)) U * z
  ambient_factor : ∀ x : WidePoints P.H, ∃ (X : WidePoints R.CG) (t : WidePoints P.T.toGrp),
    x = wideMap P.ambientCover X * wideMap P.t t
  stable_factor : ∀ c : WidePoints P.I, ∃ (k : WidePoints R.CI) (s : WidePoints P.S.toGrp),
    wideMap P.i c = wideMap P.stableCover k * wideMap P.stableTorus s

namespace Inputs

variable {P : Enlargement M R} (hin : Inputs P)
include hin

theorem stable_exists (s : WidePoints P.S.toGrp) (a : WidePoints R.CI) :
    ∃ b, LiftedConjugation P.stableCover (SubgroupFunctor.range P.i).centralizer
      (wideMap P.t (wideMap P.s s)) a b := by
  obtain ⟨c, k, hk⟩ := hin.stable_toral s
  rw [stableTorus_eq] at hk
  exact lifted_exists _ _ hin.stable_kernel c _ hk a

theorem stable_torus (s : WidePoints P.S.toGrp) (e : WidePoints R.Ssc.toGrp) :
    LiftedConjugation P.stableCover (SubgroupFunctor.range P.i).centralizer
      (wideMap P.t (wideMap P.s s)) (wideMap R.s e) (wideMap R.s e) := by
  obtain ⟨c, k, hk⟩ := hin.stable_toral s
  rw [stableTorus_eq] at hk
  refine (lifted_iff _ _).2 ⟨c, k ≫ R.s.hom.hom, hk, ?_⟩
  change c.p ≫ (e ≫ R.s.hom.hom) =
    (k ≫ R.s.hom.hom) * (c.p ≫ (e ≫ R.s.hom.hom)) * (k ≫ R.s.hom.hom)⁻¹
  rw [← Category.assoc, toral_conj]

theorem ambient_exists (τ : WidePoints P.T.toGrp) (a : WidePoints R.CG) :
    ∃ b, LiftedConjugation P.ambientCover (center P.H) (wideMap P.t τ) a b := by
  obtain ⟨c, k, hk⟩ := hin.ambient_toral τ
  exact lifted_exists _ _ hin.ambient_kernel c _ hk a

theorem ambient_torus (τ : WidePoints P.T.toGrp) (e : WidePoints R.Tsc.toGrp) :
    LiftedConjugation P.ambientCover (center P.H) (wideMap P.t τ)
      (wideMap R.tsc e) (wideMap R.tsc e) := by
  obtain ⟨c, k, hk⟩ := hin.ambient_toral τ
  refine (lifted_iff _ _).2 ⟨c, k ≫ R.tsc.hom.hom, hk, ?_⟩
  change c.p ≫ (e ≫ R.tsc.hom.hom) =
    (k ≫ R.tsc.hom.hom) * (c.p ≫ (e ≫ R.tsc.hom.hom)) * (k ≫ R.tsc.hom.hom)⁻¹
  rw [← Category.assoc, toral_conj]

theorem ambient_stable {s : WidePoints P.S.toGrp} {a b : WidePoints R.CI}
    (h : LiftedConjugation P.stableCover (SubgroupFunctor.range P.i).centralizer
      (wideMap P.t (wideMap P.s s)) a b) :
    LiftedConjugation P.ambientCover (center P.H) (wideMap P.t (wideMap P.s s))
      (wideMap R.lift a) (wideMap R.lift b) := by
  obtain ⟨c, k, hk, hb⟩ := (lifted_iff _ _).1 h
  obtain ⟨c', k', hk'⟩ := hin.ambient_toral (wideMap P.s s)
  obtain ⟨l1, e1⟩ := witness_pull (Z := (SubgroupFunctor.range P.i).centralizer)
    (W := (c.inter c').U) ⟨hk, hb⟩ (c.pullFst c'.p) _ (c.inter_fst c')
  have l2 := toral_pull hk' (c.pullSnd c'.p) _ (c.inter_snd c')
  set p := (c.inter c').p
  set K₁ : (c.inter c').U ⟶ R.CG.X := c.pullSnd c'.p ≫ k' ≫ R.tsc.hom.hom
  set K₂ : (c.inter c').U ⟶ R.CI.X := c.pullFst c'.p ≫ k
  set h₀ := wideMap P.t (wideMap P.s s)
  have hsc : P.stableCover.hom.hom = R.lift.hom.hom ≫ P.ambientCover.hom.hom := by
    simp only [Enlargement.stableCover, Grp.comp_hom_hom]
  have hg : K₁ * (K₂ ≫ R.lift.hom.hom)⁻¹ ∈
      (SubgroupFunctor.range R.lift).centralizer.carrier (c.inter c').U := by
    apply hin.ambient_centralizes
    have e : (K₁ * (K₂ ≫ R.lift.hom.hom)⁻¹) ≫ P.ambientCover.hom.hom =
        ((p ≫ h₀) * (K₁ ≫ P.ambientCover.hom.hom)⁻¹)⁻¹ *
          ((p ≫ h₀) * (K₂ ≫ P.stableCover.hom.hom)⁻¹) := by
      rw [MonObj.mul_comp, GrpObj.inv_comp, hsc, ← Category.assoc K₂]
      group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (center_mem_centralizer _ l2)) l1
  refine (lifted_iff _ _).2 ⟨c.inter c', K₁, l2, ?_⟩
  have hK : K₁ = (K₁ * (K₂ ≫ R.lift.hom.hom)⁻¹) * (K₂ ≫ R.lift.hom.hom) := by
    rw [inv_mul_cancel_right]
  set g := K₁ * (K₂ ≫ R.lift.hom.hom)⁻¹
  have hy : (K₂ * (p ≫ a) * K₂⁻¹) ≫ R.lift.hom.hom ∈
      (SubgroupFunctor.range R.lift).carrier (c.inter c').U :=
    SubgroupFunctor.mem_range.2 ⟨_, rfl⟩
  have hc := hg _ (𝟙 _) _ hy
  rw [Category.id_comp] at hc
  change p ≫ (b ≫ R.lift.hom.hom) = K₁ * (p ≫ (a ≫ R.lift.hom.hom)) * K₁⁻¹
  calc p ≫ (b ≫ R.lift.hom.hom) = (p ≫ b) ≫ R.lift.hom.hom := (Category.assoc _ _ _).symm
    _ = (K₂ * (p ≫ a) * K₂⁻¹) ≫ R.lift.hom.hom := by rw [e1]
    _ = g * ((K₂ * (p ≫ a) * K₂⁻¹) ≫ R.lift.hom.hom) * g⁻¹ := by
        rw [hc.eq, mul_inv_cancel_right]
    _ = K₁ * (p ≫ (a ≫ R.lift.hom.hom)) * K₁⁻¹ := by
        rw [hK]
        simp only [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc]
        group

theorem ambient_centerJ {b : Geom L.group} (hb : b ∈ L.centerJ q) (a : WidePoints R.CI) :
    LiftedConjugation P.ambientCover (center P.H) (P.constantPoint b)
      (wideMap R.lift a) (wideMap R.lift a) := by
  obtain ⟨b', hb'⟩ := hin.centerJ_torus b hb
  obtain ⟨β, hβ, -⟩ := torus_point P hb'
  obtain ⟨c, k, hk⟩ := hin.ambient_toral β
  rw [hβ] at hk
  refine (lifted_iff _ _).2 ⟨c, k ≫ R.tsc.hom.hom, hk, ?_⟩
  have hmem : (k ≫ R.tsc.hom.hom) ≫ P.ambientCover.hom.hom ∈
      (SubgroupFunctor.range P.i).centralizer.carrier c.U := by
    have e : (k ≫ R.tsc.hom.hom) ≫ P.ambientCover.hom.hom =
        ((c.p ≫ P.constantPoint b) * ((k ≫ R.tsc.hom.hom) ≫ P.ambientCover.hom.hom)⁻¹)⁻¹ *
          (c.p ≫ P.constantPoint b) := by group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (center_mem_centralizer _ hk))
      ((SubgroupFunctor.range P.i).centralizer.comp_mem c.p (hin.centerJ_centralizes b hb))
  have hc := hin.ambient_centralizes _ _ hmem c.U (𝟙 _) (c.p ≫ wideMap R.lift a)
    (SubgroupFunctor.mem_range.2 ⟨c.p ≫ a, Category.assoc _ _ _⟩)
  rw [Category.id_comp] at hc
  rw [hc.eq, mul_inv_cancel_right]

end Inputs

theorem centerJ_act (hq : L.SemiSpecial q) (σ : Gal F) {b : Geom L.group}
    (hb : b ∈ L.centerJ q) : σ • b ∈ L.centerJ q := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hb
  refine Subgroup.mem_inf.2 ⟨(hq.2.1 σ b).2 h1, ?_⟩
  rw [Subgroup.mem_centralizer_iff]
  intro t ht
  have ht' : σ⁻¹ • t ∈ L.J q := (hq.2.1 σ (σ⁻¹ • t)).1 (by rwa [smul_inv_smul])
  have e := Subgroup.mem_centralizer_iff.1 h2 _ ht'
  calc t * σ • b = σ • (σ⁻¹ • t * b) := by rw [smul_mul', smul_inv_smul]
    _ = σ • (b * σ⁻¹ • t) := by rw [e]
    _ = σ • b * t := by rw [smul_mul', smul_inv_smul]

theorem proj_diagonal (A : CommGroupScheme (Spec (CommRingCat.of F))) (e : WidePoints A.toGrp)
    (he : e ∈ (diagonal A.toGrp).range) : proj A e = 1 :=
  (QuotientGroup.eq_one_iff e).2 he

theorem proj_diagonal_C (R : TorusResolution M.i) (e : WidePoints R.V.toGrp)
    (he : e ∈ (diagonal R.V.toGrp).range) : (proj R.V e : R.tori.classes.C) = 1 :=
  proj_diagonal R.V e he

theorem stableTorus_normalizer (P : Enlargement M R) (s : WidePoints P.S.toGrp) :
    wideMap P.t (wideMap P.s s) ∈ (SubgroupFunctor.range P.i).normalizer.carrier (base F) := by
  rw [← stableTorus_eq]
  exact mem_normalizer_of_mem _ (stableTorus_mem P s)

set_option maxHeartbeats 1000000 in
/-- The concrete frame: geometric adelic points with the Galois action and the
lifted conjugations of `ObstructionClass`. -/
def frame {P : Enlargement M R} (hin : Inputs P) (hq : L.SemiSpecial q)
    (D : TwistedInnerForm θ L) : TransporterAlgebra.Frame (Gal F) where
  H := WidePoints P.H
  CI := WidePoints R.CI
  CG := WidePoints R.CG
  G0 := Geom L.group
  CG0 := Geom R.CG
  S := WidePoints P.S.toGrp
  T := WidePoints P.T.toGrp
  Ssc := WidePoints R.Ssc.toGrp
  Tsc := WidePoints R.Tsc.toGrp
  V := WidePoints R.V.toGrp
  aH := action P.H
  aCI := action R.CI
  aCG := action R.CG
  aG0 := MulDistribMulAction.toMonoidEnd (Gal F) (Geom L.group)
  aCG0 := MulDistribMulAction.toMonoidEnd (Gal F) (Geom R.CG)
  aT := action P.T.toGrp
  aSsc := action R.Ssc.toGrp
  aTsc := action R.Tsc.toGrp
  aV := action R.V.toGrp
  «ι» := wideMap P.stableCover
  π := wideMap P.ambientCover
  lift := wideMap R.lift
  sS := wideMap R.s
  tT := wideMap R.tsc
  f := wideMap R.f
  sT := wideMap P.s
  tH := wideMap P.t
  rr := wideMap (R.r ≫ P.incl)
  v := wideMap P.v
  cP := P.constantPoint
  π0 := R.CG.affinePointsTarget (R.πG ≫ R.dG) (CommAlgCat.of F (AlgebraicClosure F))
  dCG := diagonal R.CG
  ι_act := wideMap_action _
  π_act := wideMap_action _
  lift_act := wideMap_action _
  sS_act := wideMap_action _
  tT_act := wideMap_action _
  f_act := wideMap_action _
  tH_act := wideMap_action _
  rr_act := wideMap_action _
  v_act := wideMap_action _
  cP_act σ g := by
    change wideMap P.j (diagonal L.group (σ • g)) = action P.H σ (wideMap P.j (diagonal L.group g))
    rw [← wideMap_action, action_diagonal]
    rfl
  π0_act σ g := affinePointsTarget_smul _ σ g
  dCG_act σ g := (action_diagonal R.CG σ g).symm
  π_lift c := (wideMap_comp R.lift P.ambientCover c).symm
  tT_f e := by
    rw [← wideMap_comp, ← wideMap_comp, R.f_spec]
  tH_rr e := by
    rw [← wideMap_comp, ← wideMap_comp]
    congr 2
    rw [Category.assoc, P.incl_spec, ← Category.assoc, R.r_spec]
    simp only [Enlargement.ambientCover, Category.assoc]
  π_dCG g := by
    change wideMap P.ambientCover (diagonal R.CG g) =
      wideMap P.j (diagonal L.group (R.CG.affinePointsTarget (R.πG ≫ R.dG) _ g))
    rw [wideMap_diagonal, wideMap_diagonal]
    congr 1
  v_sT := v_stable P
  sS_inj := wideMap_injective R.maxSsc.2.1
  tT_inj := wideMap_injective R.maxTsc.2.1
  tH_inj := wideMap_injective P.maxT.2.1
  stable_preimage := hin.stable_preimage
  ambient_preimage := ambient_preimage P
  ZG := (center L.group).carrier
    ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (AlgebraicClosure F))))
  ZJ := L.centerJ q
  ZS := (SubgroupFunctor.range P.i).centralizer.carrier (base F)
  NS := (SubgroupFunctor.range P.i).normalizer.carrier (base F)
  ZA := (center P.H).carrier (base F)
  GTsc := (diagonal R.Tsc.toGrp).range
  GV := (diagonal R.V.toGrp).range
  ZG_central z hz := Subgroup.mem_center_iff.2 fun g => (center_commute hz g).eq.symm
  ZG_act σ z hz :=
    (center L.group).comp_mem ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom σ.toAlgHom).op) hz
  ZJ_act σ b hb := centerJ_act hq σ hb
  ZA_central z hz := Subgroup.mem_center_iff.2 fun g => (center_commute hz g).eq.symm
  ZA_le_ZS z hz := center_mem_centralizer _ hz
  ZS_le_NS z hz := centralizer_le_normalizer _ hz
  ι_NS c := mem_normalizer_of_mem _ (stableCover_mem P c)
  sT_NS s := stableTorus_normalizer P s
  ZG_cP z hz := hin.center_enlarged z hz
  ZG_torus z hz := by
    obtain ⟨z', hz'⟩ := central_mem_torus R hz
    exact torus_point P hz'
  ZJ_cP b hb := hin.centerJ_centralizes b hb
  ZJ_torus b hb := by
    obtain ⟨b', hb'⟩ := hin.centerJ_torus b hb
    exact torus_point P hb'
  ZG_lift c hc := geometric_lift R c hc
  LS := LiftedConjugation P.stableCover (SubgroupFunctor.range P.i).centralizer
  LS_unique h₁ h₂ := lifted_unique _ _ hin.stable_kernel h₁ h₂
  LS_exists := hin.stable_exists
  LS_mul h₁ h₂ := lifted_mul _ _ hin.stable_kernel h₁ h₂
  LS_comp hh h₁ h₂ := lifted_comp _ _ (fun _ q _ hm => normalizer_conj_centralizer _ hh q hm) h₁ h₂
  LS_inner := lifted_inner _ _
  LS_neutral hm h := lifted_neutral _ _ hm h
  LS_act σ := lifted_act _ _ σ
  LS_torus := hin.stable_torus
  LS_image h := lifted_image _ _ (fun W m y hm => by
    simpa only [Category.id_comp] using hm W (𝟙 W) _ (stableCover_mem P y)) h
  LA := LiftedConjugation P.ambientCover (center P.H)
  LA_unique h₁ h₂ := lifted_unique _ _ hin.ambient_kernel h₁ h₂
  LA_exists := hin.ambient_exists
  LA_mul h₁ h₂ := lifted_mul _ _ hin.ambient_kernel h₁ h₂
  LA_comp {h h' a b c} h₁ h₂ := lifted_comp _ _ (fun _ q m hm => by
    rw [← (center_commute hm (q ≫ h')).eq, mul_inv_cancel_right]
    exact hm) h₁ h₂
  LA_inner := lifted_inner _ _
  LA_neutral hm h := lifted_neutral _ _ hm h
  LA_act σ := lifted_act _ _ σ
  LA_torus := hin.ambient_torus
  LA_image h := lifted_image _ _ (fun _ _ _ hm => center_commute hm _) h
  LA_stable h := hin.ambient_stable h
  LA_ZJ b hb c := hin.ambient_centerJ hb c
  aCI_lc := hin.stable_lc
  aCG_lc := hin.ambient_lc
  u := D.u
  u_defect σ τ := D.defect_central σ τ
  Dc := R.tori.classes
  pA := proj R.Ssc
  pB := proj R.Tsc
  pC := proj R.V
  pA_act _ _ := rfl
  pB_act _ _ := rfl
  pC_act _ _ := rfl
  pB_f _ := rfl
  pC_g e := by
    change proj R.V (wideMap P.v (wideMap (R.r ≫ P.incl) e)) = proj R.V (wideMap (R.r ≫ R.v) e)
    rw [← wideMap_comp, Category.assoc, P.v_spec]
  pB_G e he := proj_diagonal R.Tsc e he
  pC_G e he := proj_diagonal_C R e he

section Factorizations

variable {P : Enlargement M R} (hin : Inputs P) (hq : L.SemiSpecial q)
  {D : TwistedInnerForm θ L} {x : WidePoints P.H}

/-- A factorization of a transporter, read in the concrete frame. -/
def toFact (A : P.Factorization D x) : (frame hin hq D).Fact x where
  U := A.U
  z := A.z
  U_cont := A.U_cont
  z_cont := A.z_cont
  central := A.central
  twist_eq := A.twist_eq
  X := A.X
  t := A.t
  point_eq := A.point_eq
  b := A.b
  k := A.k
  s := A.s
  b_cont := A.b_cont
  k_cont := A.k_cont
  s_cont := A.s_cont
  centerJ := A.centerJ
  discrepancy_eq σ := by
    have h := A.discrepancy_eq σ
    rw [stableTorus_eq] at h
    exact h

theorem stable_iff (A : P.Factorization D x) (d : Gal F × Gal F → WidePoints R.Ssc.toGrp) :
    (toFact hin hq A).StableEquation d ↔ A.StableEquation d := by
  change (∀ σ τ : Gal F, ∃ y : WidePoints R.CI,
    LiftedConjugation P.stableCover (SubgroupFunctor.range P.i).centralizer
      (wideMap P.t (wideMap P.s (A.s σ))) (action R.CI σ (A.k τ)) y ∧
    A.k σ * y * wideMap R.s (d (σ, τ)) = A.k (σ * τ)) ↔ _
  simp only [Enlargement.Factorization.StableEquation, stableTorus_eq]

theorem ambient_iff (A : P.Factorization D x) (w : Gal F → WidePoints R.Tsc.toGrp) :
    (toFact hin hq A).AmbientEquation w ↔ A.AmbientEquation w := by
  change (∀ σ : Gal F, ∃ y v : WidePoints R.CG,
    LiftedConjugation P.ambientCover (center P.H) (wideMap P.t A.t) (diagonal R.CG (A.U σ)) y ∧
    LiftedConjugation P.ambientCover (center P.H)
      (P.constantPoint (A.b σ) * wideMap P.t (wideMap P.s (A.s σ)) *
        (P.constantPoint (A.z σ))⁻¹) (action R.CG σ A.X) v ∧
    A.X * y = wideMap R.lift (A.k σ) * v * wideMap R.tsc (w σ)) ↔ _
  simp only [Enlargement.Factorization.AmbientEquation, Enlargement.Factorization.residual,
    stableTorus_eq]

theorem represents_iff (A : P.Factorization D x) (e : R.ClassH0) :
    (toFact hin hq A).Represents e ↔ A.Represents e := by
  constructor
  · rintro ⟨d, w, hd, hw, hs, ha, h, rfl⟩
    exact ⟨d, w, hd, hw, (stable_iff hin hq A d).1 hs, (ambient_iff hin hq A w).1 ha, h, rfl⟩
  · rintro ⟨d, w, hd, hw, hs, ha, h, rfl⟩
    exact ⟨d, w, hd, hw, (stable_iff hin hq A d).2 hs, (ambient_iff hin hq A w).2 ha, h, rfl⟩

omit hq in
include hin in
theorem factorization_nonempty {δ : Lie.AffinePoints G 𝔸[F]}
    (hx : P.IsTransporter D δ x) : Nonempty (P.Factorization D x) := by
  obtain ⟨-, b, c, hb, hc, hbJ, hdisc⟩ := hx
  choose U z hz hU using hin.geometric_factor
  obtain ⟨X, t, hxt⟩ := hin.ambient_factor x
  choose k s hks using hin.stable_factor
  exact ⟨{
    U := fun σ => U (D.u σ)
    z := fun σ => z (D.u σ)
    U_cont := D.u_cont.comp U
    z_cont := D.u_cont.comp z
    central := fun σ => hz (D.u σ)
    twist_eq := fun σ => hU (D.u σ)
    X := X
    t := t
    point_eq := hxt
    b := b
    k := fun σ => k (c σ)
    s := fun σ => s (c σ)
    b_cont := hb
    k_cont := hc.comp k
    s_cont := hc.comp s
    centerJ := hbJ
    discrepancy_eq := fun σ => by
      rw [hdisc σ, hks (c σ), ← mul_assoc]
      rfl }⟩

end Factorizations

/-- The transporter class statement for an enlargement satisfying the geometric inputs. -/
theorem transporter_class_of_inputs {P : Enlargement M R} (hin : Inputs P)
    (D : TwistedInnerForm θ L) (δ : Lie.AffinePoints G 𝔸[F])
    (x : WidePoints P.H) (hq : D.IsSpecialPoint q) (hx : P.IsTransporter D δ x) :
    Nonempty (P.Factorization D x) ∧
    ∃ c : R.ClassH0, ∀ A : P.Factorization D x,
      (∀ e : R.ClassH0, A.Represents e ↔ e = c) ∧
      ∀ (d : Gal F × Gal F → WidePoints R.Ssc.toGrp) (w : Gal F → WidePoints R.Tsc.toGrp),
        A.StableEquation d → A.AmbientEquation w →
        IsLocallyConstant d ∧ IsLocallyConstant w ∧ R.tori.classes.IsCycle (A.triple d w) := by
  have hS : L.SemiSpecial q := by
    obtain ⟨A, hA, hsp⟩ := hq
    exact hA ▸ hsp.1
  refine ⟨factorization_nonempty hin hx, ?_⟩
  obtain ⟨c, hc⟩ := (frame hin hS D).transporter_class x
  refine ⟨c, fun A => ?_⟩
  obtain ⟨h1, h2⟩ := hc (toFact hin hS A)
  refine ⟨fun e => (represents_iff hin hS A e).symm.trans (h1 e), fun d w hd hw => ?_⟩
  exact h2 d w ((stable_iff hin hS A d).2 hd) ((ambient_iff hin hS A w).2 hw)

/-- The statements of `TransporterInputs` give the geometric inputs of every enlargement. -/
theorem Inputs.of_statements
    (hK : EnlargementCoverKernelStatement.{u}) (hT : EnlargementToralLiftStatement.{u})
    (hP : EnlargementStablePreimageStatement.{u}) (hC : EnlargementCentreStatement.{u})
    (hG : CoverGaloisContinuityStatement.{u}) (hF : GeometricCoverFactorizationStatement.{u})
    (hA : EnlargementAdelicFactorizationStatement.{u}) (P : Enlargement M R) : Inputs P where
  stable_kernel W g := (hK P W).1 g
  ambient_kernel W g := (hK P W).2.1 g
  ambient_centralizes W g := (hK P W).2.2 g
  stable_toral s := by
    obtain ⟨U, p, k, h1, h2, h3, h4⟩ := (hT P).1 s
    exact ⟨⟨U, p, h1, h2, h3⟩, k, h4⟩
  ambient_toral τ := by
    obtain ⟨U, p, k, h1, h2, h3, h4⟩ := (hT P).2 τ
    exact ⟨⟨U, p, h1, h2, h3⟩, k, h4⟩
  stable_preimage := hP P
  center_enlarged := (hC P).1
  centerJ_torus := (hC P).2.1
  centerJ_centralizes := (hC P).2.2
  stable_lc := (hG R).1
  ambient_lc := (hG R).2
  geometric_factor := hF R
  ambient_factor := (hA P).1
  stable_factor := (hA P).2

end Concrete

/-- `TransporterClassStatement` follows from the seven statements of `TransporterInputs`. -/
theorem transporterClassStatement_of_statements
    (hK : EnlargementCoverKernelStatement.{u}) (hT : EnlargementToralLiftStatement.{u})
    (hP : EnlargementStablePreimageStatement.{u}) (hC : EnlargementCentreStatement.{u})
    (hG : CoverGaloisContinuityStatement.{u}) (hF : GeometricCoverFactorizationStatement.{u})
    (hA : EnlargementAdelicFactorizationStatement.{u}) : TransporterClassStatement.{u} :=
  fun {_} _ _ {_} {_} {_} D {_} {_} {_} P δ x hq hx =>
    transporter_class_of_inputs (Inputs.of_statements hK hT hP hC hG hF hA P) D δ x hq hx

end TransporterConcrete

end Langlands.Stabilization.TwistedElliptic
