import Langlands.Stabilization.TwistedElliptic.FullLift

/-! # Central factors over a splitting field -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Multiplicative
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Elliptic Elliptic.AdelicLocalization Elliptic.GlobalTateNakayama
open ClassFieldTheory.Global TorusDual WeilTower TorusClass
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

attribute [local instance] relativeIdeleClassAction FiniteGaloisLayer.galoisTopology levelFintype

variable {F : Type} [Field F] [NumberField F] (E : Level F)
  {L : QuasiSplitChart F} (T : EndoscopicTorus L)
  (ht : SplitsAt T.R.T E) (hv : SplitsAt T.R.V E)

namespace TorusClass.AtLevel

variable {U V : CommGroupScheme (Spec (CommRingCat.of F))} (f : U.toGrp ⟶ V.toGrp)
  (hu : SplitsAt U E) (hs : SplitsAt V E) (c : RelativeIdeleCocycle F E)

theorem normValue_map (x : Lattice U) (a : IdeleClasses E) :
    coeffMap f (normValue E hu c x a) = normValue E hs c (push f x) a := by
  have he := barValue_map f E hu hs c (c.inclusion a) (finiteLattice E hu x).toAdd
  rw [← finite_push f E hu hs] at he
  exact he

local instance affineT : IsAffine T.R.T.X.left :=
  SplittingAssembly.isAffine_of_isTorus _ T.R.maxT.1

/-- Norm edges coming from the ambient torus lie in the actual adelic image. -/
theorem normEdge_ambient (x : Lattice T.R.T) (a : Ideles E) :
    normEdge E c T hv (push T.R.v x) (QuotientGroup.mk a) =
      T.R.ambientToClasses (T.R.ambientEdge (normPoint E (finiteLattice E ht x).toAdd a)) := by
  apply congrArg T.R.tori.classes.classOf
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change normValue E hv c (push T.R.v x) (QuotientGroup.mk a) =
    coeffMap T.R.v (Adelic.proj T.R.T (Adelic.extend T.R.T.toGrp
      (normPoint E (finiteLattice E ht x).toAdd a)))
  rw [← normValue_adelic E ht c x a, normValue_map]

end TorusClass.AtLevel

namespace TorusDual.FullLift

open TorusClass.AtLevel

variable {h₀ : FundamentalClass.Restriction arithmeticClasses}
  (S : WeilMapSystem arithmeticClasses F (AlgebraicClosure F) h₀)
  (h : T.Elliptic) (hr : SplitsAt T.R.Tsc E) (χ : T.R.K)

local notation "π₀" => S.toGalois.toMonoidHom
local notation "cE" => ClassExtension.representative (arithmeticClasses F E)
local notation "f₀" => T.R.r ≫ T.R.v
local notation "pr" => MonoidHom.comp (resE F E) S.toGalois.toMonoidHom

variable {z : cycles S.toGalois.toMonoidHom (T.R.r ≫ T.R.v)} (M : FullLift S.toGalois.toMonoidHom T z)
  (hz : classOf S.toGalois.toMonoidHom (T.R.r ≫ T.R.v) z = characterClass S E S.toGalois.toMonoidHom rfl T h hr hv χ)

local instance affineAmbient : IsAffine T.R.T.X.left :=
  SplittingAssembly.isAffine_of_isTorus _ T.R.maxT.1

include hz in
theorem factor_field (w : S.fieldSubgroup E.1) (a : Ideles E)
    (ha : fieldClass S E w = QuotientGroup.mk a) (x : Lattice T.R.T) :
    M.factor w.val x = (Circle.toUnits (χ (T.R.ambientToClasses
      (T.R.ambientEdge (normPoint E (finiteLattice E ht x).toAdd a)))))⁻¹ := by
  have he := pairing_fieldBar S E hv f₀ z (push T.R.v x) w
  rw [hz, pairing_characterClass, MonoidHom.comp_apply, transfer_fieldBar, ha,
    normEdge_ambient E T ht hv cE] at he
  have hj : action T.R.T (π₀ w.val) M.d x = M.d x :=
    congrArg M.d (rightAction_kernel E ht π₀ w.val (fixes_layer S E w) x)
  change M.d x * (action T.R.T (π₀ w.val) M.d x)⁻¹ * (z.val.1 w.val (push T.R.v x))⁻¹ = _
  rw [hj, mul_inv_cancel, one_mul, ← he]
  rfl

include hz in
theorem factor_field_eq_one_iff :
    (∀ w : S.fieldSubgroup E.1, M.factor w.val = 1) ↔
      ∀ (x : Lattice T.R.T) (a : Ideles E), χ (T.R.ambientToClasses
        (T.R.ambientEdge (normPoint E (finiteLattice E ht x).toAdd a))) = 1 := by
  constructor
  · intro hw x a
    obtain ⟨w,ha⟩ := fieldClass_surjective S E (QuotientGroup.mk a)
    have he := factor_field E T ht hv S h hr χ M hz w a ha x
    rw [hw,MonoidHom.one_apply] at he
    exact Subtype.ext (congrArg Units.val (inv_eq_one.mp he.symm))
  · intro hχ w
    obtain ⟨a,ha⟩ := QuotientGroup.mk_surjective (fieldClass S E w)
    refine MonoidHom.ext fun x => ?_
    rw [factor_field E T ht hv S h hr χ M hz w a ha.symm x, hχ, map_one, inv_one]
    rfl

include hz ht in
theorem factor_field_one (hχ : χ ∈ T.R.K₁) (w : S.fieldSubgroup E.1) : M.factor w.val = 1 :=
  (factor_field_eq_one_iff E T ht hv S h hr χ M hz).mpr (fun _ _ => hχ _) w

private theorem onto_layer : Function.Surjective pr := by
  intro g
  obtain ⟨w,hw⟩ := Langlands.Stabilization.Local.WeilAbelianization.level_surjective S E ((cE).sectionMap g)
  refine ⟨w,?_⟩
  change resE F E (π₀ w) = g
  rw [← level_compatible E S w]
  exact congrArg (fun a : (cE).Extension => a.right) hw

include hz ht in
private theorem factor_congr (hχ : χ ∈ T.R.K₁) (w v : S.WeilGroup) (he : pr w = pr v) :
    M.factor w = M.factor v := by
  have hk : v⁻¹ * w ∈ S.fieldSubgroup E.1 := by
    rw [S.mem_fieldSubgroup_layer_iff, ← S.restrictNormalHom_toGalois]
    change pr (v⁻¹ * w) = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]
  have h1 : M.factor (v⁻¹ * w) = 1 := factor_field_one E T ht hv S h hr χ M hz hχ ⟨_,hk⟩
  have e := M.factor_cocycle v (v⁻¹ * w)
  rw [mul_inv_cancel_left, h1, map_one] at e
  exact e.trans (mul_one (M.factor v))

include hz ht in
/-- The central cocycle of a character trivial on the ambient adelic image
factors uniquely through the finite Galois group of the splitting level. -/
theorem existsUnique_factor (hχ : χ ∈ T.R.K₁) :
    ∃! b : Gal(E/F) → Points T.R.T, ∀ w, b (pr w) = M.factor w := by
  obtain ⟨s,hs⟩ := (onto_layer E S).hasRightInverse
  refine ⟨fun g => M.factor (s g), fun w => factor_congr E T ht hv S h hr χ M hz hχ _ _ (hs _), ?_⟩
  intro b hb
  funext g
  exact (congrArg b (hs g)).symm.trans (hb (s g))

/-- The central factor descended through the finite Galois projection. -/
def finiteFactor (hχ : χ ∈ T.R.K₁) : Gal(E/F) → Points T.R.T :=
  (existsUnique_factor E T ht hv S h hr χ M hz hχ).choose

theorem finiteFactor_apply (hχ : χ ∈ T.R.K₁) (w : S.WeilGroup) :
    finiteFactor E T ht hv S h hr χ M hz hχ (pr w) = M.factor w :=
  (existsUnique_factor E T ht hv S h hr χ M hz hχ).choose_spec.1 w

theorem finiteFactor_central (hχ : χ ∈ T.R.K₁) (g : Gal(E/F)) :
    pull T.R.r (finiteFactor E T ht hv S h hr χ M hz hχ g) = 1 := by
  obtain ⟨w,rfl⟩ := onto_layer E S g
  rw [finiteFactor_apply, M.central]

theorem finiteFactor_cocycle (hχ : χ ∈ T.R.K₁) (g k : Gal(E/F)) (σ : Gal F)
    (hσ : resE F E σ = g) :
    finiteFactor E T ht hv S h hr χ M hz hχ (g*k) =
      finiteFactor E T ht hv S h hr χ M hz hχ g *
        action T.R.T σ (finiteFactor E T ht hv S h hr χ M hz hχ k) := by
  obtain ⟨w,rfl⟩ := onto_layer E S g
  obtain ⟨v,rfl⟩ := onto_layer E S k
  rw [← map_mul, finiteFactor_apply, finiteFactor_apply, finiteFactor_apply, M.factor_cocycle]
  apply congrArg (M.factor w * ·)
  refine MonoidHom.ext fun x => congrArg (M.factor v) ?_
  change rightAction π₀ T.R.T w x = rightAction (MonoidHom.id (Gal F)) T.R.T σ x
  apply (finiteLattice E ht).injective
  apply toAdd.injective
  rw [finite_action, finite_action, MonoidHom.id_apply, hσ]
  rfl

end TorusDual.FullLift
end Langlands.Stabilization.TwistedElliptic
