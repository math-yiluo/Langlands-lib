import Langlands.Stabilization.TwistedElliptic.ToralSection
import Langlands.Stabilization.TwistedElliptic.AbsoluteClass

/-! # Crossed lifts from characters on adelic classes of the full torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField Multiplicative Filter
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open ClassFieldTheory.Global TorusDual WeilChain WeilTower
open _root_.Langlands.Global
open private extends_iff from Langlands.Stabilization.TwistedElliptic.MarkedChains
open private continuous_coordinates from Langlands.Stabilization.TwistedElliptic.WeilCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}

namespace TorusDual

variable {W : Type*} [Group W] [TopologicalSpace W]
  (p : W →* Gal(AlgebraicClosure F/F)) (T : EndoscopicTorus L)
  (z : cycles p (T.R.r ≫ T.R.v))

local notation "f₀" => T.R.r ≫ T.R.v

/-- A crossed homomorphism agreeing on cycles of trivial vertex can be
corrected by a coboundary to lift the given Weil coordinate exactly. -/
theorem weilLift_of_bars (hp : Continuous p) (a : W → Points T.R.T)
    (ha : ∀ w v, a (w*v) = a w * action T.R.T (p w) (a v))
    (hc : ∀ x, Continuous fun w => a w x)
    (he : ∀ y : ChainCycles p f₀, y.val.2 = 1 →
      evaluate z.val.1 z.val.2 y.val = evaluate (fun w => pull T.image (a w)) 1 y.val) :
    Nonempty (WeilLift p T z) := by
  let d := (differential₁ p f₀).prod (MonoidHom.snd _ _)
  let e := evaluate z.val.1 z.val.2 / evaluate (fun w => pull T.image (a w)) 1
  have hk : ∀ y : d.ker, e y.val = 1 := by
    intro y
    have hy : (differential₁ p f₀ y.val, y.val.2) = (1,1) := y.property
    exact div_eq_one.mpr (he ⟨y.val,congrArg Prod.fst hy⟩ (congrArg Prod.snd hy))
  obtain ⟨t,ht⟩ := (extends_iff d e).mpr hk
  obtain ⟨b,hb⟩ := pull_surjective T.image T.closedImage (t.comp (MonoidHom.inl _ _))
  let u := ((weilComplex p T.image).boundary b).1
  have hu := boundary_mem p T.image hp T.R.maxT.1 b
  refine ⟨fun w => u w * a w, ?_, fun x => (hu.1 x).mul (hc x), ?_⟩
  · intro w
    apply MonoidHom.ext
    intro x
    have h := DFunLike.congr_fun ht (bar w x)
    change t (differential₁ p f₀ (bar w x),1) =
      evaluate z.val.1 z.val.2 (bar w x) / evaluate (fun v => pull T.image (a v)) 1 (bar w x) at h
    rw [differential₁_bar, evaluate_bar, evaluate_bar] at h
    rw [map_mul, MonoidHom.mul_apply]
    rw [← eq_div_iff_mul_eq']
    change (b (push T.image x))⁻¹ * b (rightAction p T.R.T w (push T.image x)) = _
    rw [rightAction_push]
    change (pull T.image b x)⁻¹ * pull T.image b (rightAction p T.R.V w x) = _
    rw [hb, ← map_inv, ← map_mul]
    exact h
  · intro w v
    have h : u (w*v) = u w * action T.R.T (p w) (u v) := hu.2.1 w v
    rw [h, ha, map_mul]
    exact mul_mul_mul_comm (u w) (action T.R.T (p w) (u v)) (a w)
      (action T.R.T (p w) (a v))

end TorusDual

namespace TorusClass.AtLevel

attribute [local instance] relativeIdeleClassAction FiniteGaloisLayer.galoisTopology levelFintype

variable (E : Level F) {h₀ : FundamentalClass.Restriction arithmeticClasses}
  (S : WeilMapSystem arithmeticClasses F (AlgebraicClosure F) h₀)
  (T : EndoscopicTorus L) (χ : T.R.K)
  (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T.R.T).toGrp)

local notation "cE" => ClassExtension.representative (arithmeticClasses F E)
local notation "q" => ContinuousMonoidHom.toMonoidHom (S.toLevel E)
local notation "f₀" => T.R.r ≫ T.R.v

/-- An extension of the character on the fixed classes of the image torus.
Only its values on norms of the full torus must be continuous. -/
structure BarCharacter where
  φ : TorusAdeleQuotient F T.R.T →* ℂˣ
  agrees : ∀ x : T.R.tori.classes.fixedLast, φ (coeffMap T.image x.val) =
    Circle.toUnits (χ (T.R.tori.classes.fixedEdge x))
  regular : ∀ x, Continuous fun a => φ (normValue E ht cE x a)

namespace BarCharacter

variable {E T χ ht} (D : BarCharacter E T χ ht)

/-- The value on one transferred bar. -/
def cochain (w : S.WeilGroup) : Points T.R.T := D.φ.comp (barAt E ht cE q w)

theorem crossed (w v : S.WeilGroup) : D.cochain S (w*v) =
    D.cochain S w * action T.R.T (S.toGalois w) (D.cochain S v) := by
  apply MonoidHom.ext
  intro x
  change D.φ (barAt E ht cE q (w*v) x) = D.φ (barAt E ht cE q w x) *
    D.φ (barAt E ht cE q v (rightAction S.toGalois.toMonoidHom T.R.T w x))
  rw [barAt_mul E ht cE S.toGalois.toMonoidHom q (level_compatible E S), map_mul]

theorem continuous (x : Lattice T.R.T) : Continuous fun w => D.cochain S w x := by
  apply continuous_coordinates S.toGalois.toMonoidHom (D.cochain S)
    (fun w v y => DFunLike.congr_fun (D.crossed S w v) y)
  intro y
  have hl : Continuous (fun w : S.WeilGroup => (S.toLevel E w).left) :=
    (NormalizedTwoCocycle.Extension.continuous_left cE).comp (S.toLevel E).continuous
  apply ((D.regular y).comp hl).continuousAt.congr
  filter_upwards [(S.isOpen_fieldSubgroup E.1).mem_nhds (S.fieldSubgroup E.1).one_mem] with w hw
  let t : S.fieldSubgroup E.1 := ⟨w,hw⟩
  change D.φ (normValue E ht cE y (fieldClass S E t)) =
    D.φ (barValue E ht cE (S.toLevel E w) (finiteLattice E ht y))
  rw [← inclusion_fieldClass S E t]
  rfl

private theorem push_eval
    (hv : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T.R.V).toGrp) :
    evaluate (fun w => pull T.image (D.cochain S w)) (1 : Points T.R.Tsc) =
    (D.φ.comp (coeffMap T.image)).comp (evaluate (barAt E hv cE q) 1) := by
  apply WeilChain.ext
  · intro w x
    rw [evaluate_bar, MonoidHom.comp_apply, evaluate_bar]
    exact congrArg D.φ (barAt_push T.image E hv ht cE q w x)
  · intro y
    rw [evaluate_vertex, MonoidHom.comp_apply, evaluate_vertex]
    exact (map_one (D.φ.comp (coeffMap T.image))).symm

include D in
theorem lift (p : S.WeilGroup →* Gal F) (hp : p = S.toGalois.toMonoidHom)
    (h : T.Elliptic)
    (hr : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T.R.Tsc).toGrp)
    (hv : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T.R.V).toGrp)
    (z : cycles p f₀) (hz : classOf p f₀ z = characterClass S E p hp T h hr hv χ) :
    Nonempty (WeilLift p T z) := by
  subst p
  let p := S.toGalois.toMonoidHom
  refine weilLift_of_bars p T z S.toGalois.continuous (D.cochain S) (D.crossed S) (D.continuous S) ?_
  intro y hy
  let x : T.R.tori.classes.fixedLast := ⟨evaluate (barAt E hv cE q) 1 y.val, fun σ => by
    have e := transfer_action f₀ E hr hv cE p q (level_compatible E S) y σ
    rw [hy, map_one, map_one, one_mul] at e
    exact e⟩
  have he : transfer E cE p q (level_compatible E S) T h hr hv y = T.R.tori.classes.fixedEdge x := by
    apply congrArg T.R.tori.classes.classOf
    refine Subtype.ext (Prod.ext rfl (Prod.ext (funext fun σ => ?_) rfl))
    change tateAt E hr cE σ y.val.2 = 1
    rw [hy,map_one]
  rw [← pairing_classOf p f₀ z y, hz, pairing_characterClass,
    MonoidHom.comp_apply, D.push_eval S hv]
  exact (congrArg (Circle.toUnits.comp χ.toMonoidHom) he).trans (D.agrees x).symm

end BarCharacter
end TorusClass.AtLevel
end Langlands.Stabilization.TwistedElliptic
