import Langlands.Stabilization.TwistedElliptic.TorusClassTwoPairing
import Langlands.Stabilization.TwistedElliptic.ClassCochainBounds
import Langlands.Stabilization.TwistedElliptic.PairTateTwo

/-! # Degree-two torus classes from invariant cocharacters -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField groupCohomology
open scoped MonoidalCategory TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.ClassTwo

open GroupScheme TorusPointsTensorGalois ClassFieldTheory.Global Global
  Adelic Adelic.ClassBounds CoeffComplex Endoscopy

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type u} [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (L : Level F)

local instance numberField : NumberField L := NumberField.of_module_finite F L
local instance finiteGroup : Fintype (L ≃ₐ[F] L) := Fintype.ofFinite _
attribute [local instance] relativeIdeleClassAction

abbrev Complex := degreeTwo (classAction T)
abbrev Second := Additive (Complex T).H0
abbrev Inv := (action T L).invariants
abbrev C := relativeIdeleClassRepresentation F L
abbrev D := latticeRepresentation F L T
abbrev V := C L ⊗ D T L

/-- A choice of representative for the normalized fundamental class. -/
def fundamental : RelativeIdeleCocycle F L :=
  (RelativeIdeleCocycle.cohomologyClass_surjective (fundamentalClasses F L)).choose

theorem fundamental_spec : (fundamental L).cohomologyClass = fundamentalClasses F L :=
  (RelativeIdeleCocycle.cohomologyClass_surjective (fundamentalClasses F L)).choose_spec

abbrev coc : cocycles₂ (C L) := NormalizedTwoCocycle.toCocycle₂ (fundamental L)

theorem isTate : Tate.IsTateClass (C L) (H2π _ (coc L)) :=
  isTateClass_toCocycle₂ L.toIntermediateField (fundamental L) (fundamental_spec L)

omit [NumberField F] in
theorem res_lc : IsLocallyConstant (res L) :=
  isLocallyConstant_restrictNormal L.toIntermediateField

variable (hs : IsSplitTorus (scalarExt T L).toGrp)

abbrev ev (hs : IsSplitTorus (scalarExt T L).toGrp) : V T L →+ Additive (Classes T) :=
  tensorValue T L hs

theorem equivariance (σ : Gal F) (z : V T L) :
    ev T L hs ((V T L).ρ (res L σ) z) =
      Additive.ofMul (classAction T σ (ev T L hs z).toMul) :=
  tensorValue_rho T L hs _ σ (fun a => (AlgEquiv.restrictNormal_commutes σ L a).symm) z

theorem ev_inj (hT : IsTorus T.toGrp) : Function.Injective (ev T L hs) := by
  have : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  exact tensorValue_injective T L.toIntermediateField hs

/-- The fundamental tensor at an invariant vector. -/
def tensor (x : Inv T L) (p : (L ≃ₐ[F] L) × (L ≃ₐ[F] L)) : V T L :=
  coc L p ⊗ₜ[ULift.{u} ℤ] (x.val : D T L)

theorem tensor_act (x : Inv T L) (g : L ≃ₐ[F] L) (a : C L) :
    (V T L).ρ g (a ⊗ₜ[ULift.{u} ℤ] (x.val : D T L)) =
      (C L).ρ g a ⊗ₜ[ULift.{u} ℤ] (x.val : D T L) := by
  have h : (D T L).ρ g x.val = x.val := x.property g
  exact (TensorProduct.map_tmul ((C L).ρ g) ((D T L).ρ g) a (x.val : D T L)).trans
    (congrArg (fun y : D T L => (C L).ρ g a ⊗ₜ[ULift.{u} ℤ] y) h)

def cycle (hs : IsSplitTorus (scalarExt T L).toGrp) (x : Inv T L) : (Complex T).cycles := by
  refine ⟨(fun p => (ev T L hs (tensor T L x (res L p.1, res L p.2))).toMul, 1, 1),
    ?_, IsLocallyConstant.one, ?_, fun _ _ => rfl, fun _ => rfl⟩
  · have h := res_lc L
    exact ((h.comp_continuous (continuous_fst (Y := Gal F))).prodMk
      (h.comp_continuous (continuous_snd (X := Gal F)))).comp
        fun p => (ev T L hs (tensor T L x p)).toMul
  · intro σ τ υ
    apply Additive.ofMul.injective
    have ha := ((mem_cocycles₂_iff _).mp (coc L).property (res L σ) (res L τ) (res L υ)).symm
    simp only [Complex, degreeTwo, tensor, map_mul, ofMul_mul]
    rw [← equivariance, tensor_act, ofMul_toMul, ofMul_toMul, ofMul_toMul,
      ← map_add, ← map_add, ← TensorProduct.add_tmul, ← TensorProduct.add_tmul]
    exact congrArg (fun a : C L => ev T L hs (a ⊗ₜ[ULift.{u} ℤ] (x.val : D T L))) ha

/-- Evaluation followed by inflation on cochains. -/
def point (hs : IsSplitTorus (scalarExt T L).toGrp) : Inv T L →+ Second T :=
  AddMonoidHom.mk' (fun x => Additive.ofMul ((Complex T).classOf (cycle T L hs x))) (by
    intro x y
    rw [← ofMul_mul, ← map_mul]
    apply congrArg (fun z => Additive.ofMul ((Complex T).classOf z))
    apply Subtype.ext
    refine Prod.ext (funext fun p => ?_) (Subsingleton.elim _ _)
    change (ev T L hs (tensor T L (x + y) _)).toMul =
      (ev T L hs (tensor T L x _)).toMul * (ev T L hs (tensor T L y _)).toMul
    simp only [tensor, Submodule.coe_add, TensorProduct.tmul_add, map_add, toMul_add])

theorem class_eq (x y : (Complex T).cycles) (b : (L ≃ₐ[F] L) → V T L)
    (hb : ∀ σ τ : Gal F, ev T L hs ((V T L).ρ (res L σ) (b (res L τ)) -
      b (res L σ * res L τ) + b (res L σ)) =
      Additive.ofMul (x.val.1 (σ,τ)) - Additive.ofMul (y.val.1 (σ,τ))) :
    (Complex T).classOf x = (Complex T).classOf y := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  refine ⟨(⟨fun σ => (ev T L hs (b (res L σ))).toMul,
    (res_lc L).comp fun g => (ev T L hs (b g)).toMul⟩, 1), Prod.ext ?_ (Subsingleton.elim _ _)⟩
  funext p
  change classAction T p.1 (ev T L hs (b (res L p.2))).toMul *
    (ev T L hs (b (res L p.1))).toMul / (ev T L hs (b (res L (p.1 * p.2)))).toMul =
    x.val.1 p / y.val.1 p
  apply Additive.ofMul.injective
  rw [ofMul_div, ofMul_mul, ← equivariance, ofMul_toMul, ofMul_toMul, ofMul_div,
    map_mul, ← map_add, ← map_sub, ← sub_add_eq_add_sub]
  exact hb _ _

theorem point_of_norm (x : Inv T L) (h : ∃ y, (action T L).norm y = x.val) :
    point T L hs x = 0 := by
  obtain ⟨y, hy⟩ := h
  have hn : (D T L).ρ.norm y = x.val := by
    simp only [Representation.norm, LinearMap.sum_apply] at hy ⊢
    exact hy
  change Additive.ofMul ((Complex T).classOf (cycle T L hs x)) = 0
  rw [class_eq T L hs _ 1 (Tate.normZeroCochain (C L) (D T L) (coc L) y) ?_, map_one, ofMul_one]
  intro σ τ
  rw [Rigid.KottwitzFinite.differential, hn]
  change _ = ev T L hs (tensor T L x _) - 0
  rw [sub_zero]
  rfl

/-- A finite tensor lift of a cocycle suffices to represent its class. -/
theorem point_of_tensor (z : (Complex T).cycles) (w : cocycles₂ (V T L))
    (hw : ∀ σ τ : Gal F, ev T L hs (w (res L σ, res L τ)) = Additive.ofMul (z.val.1 (σ, τ))) :
    ∃ x, point T L hs x = Additive.ofMul ((Complex T).classOf z) := by
  have : Module.Free (ULift.{u} ℤ) (D T L) := latticeRepresentation_free F L T hs
  obtain ⟨m, b, hb⟩ := TorusClass.tensor_surj (C L) (D T L) (coc L) (isTate L) w
  let x : Inv T L := ⟨m.val, m.property⟩
  refine ⟨x, congrArg Additive.ofMul (class_eq T L hs (cycle T L hs x) z b ?_)⟩
  intro σ τ
  rw [← hw]
  change _ = ev T L hs (tensor T L x (res L σ, res L τ)) - _
  rw [← map_sub]
  apply congrArg (ev T L hs)
  have e : tensor T L x (res L σ, res L τ) + b (res L σ * res L τ) =
      b (res L σ) + (V T L).ρ (res L σ) (b (res L τ)) + w (res L σ, res L τ) :=
    hb _ _
  rw [eq_sub_iff_add_eq.mpr e]
  abel

/-- If a primitive lifts to the finite tensor representation, the cocharacter
is a norm already over that field. -/
theorem norm_of_primitive (hT : IsTorus T.toGrp) (x : Inv T L)
    (b : (L ≃ₐ[F] L) → V T L)
    (hb : ∀ σ τ : Gal F, ev T L hs ((V T L).ρ (res L σ) (b (res L τ)) -
      b (res L σ * res L τ) + b (res L σ)) = ev T L hs (tensor T L x (res L σ, res L τ))) :
    ∃ y, (action T L).norm y = x.val := by
  have : Module.Free (ULift.{u} ℤ) (D T L) := latticeRepresentation_free F L T hs
  obtain ⟨y, hy⟩ := Rigid.KottwitzFinite.norm_of_boundary (C L) (D T L) (coc L)
    (isTate L) ⟨x.val, x.property⟩ b (by
      intro g h
      obtain ⟨σ, rfl⟩ := res_surjective L g
      obtain ⟨τ, rfl⟩ := res_surjective L h
      exact ev_inj T L hs hT (hb σ τ))
  refine ⟨y, ?_⟩
  simp only [Representation.norm, LinearMap.sum_apply] at hy ⊢
  exact hy

end Langlands.Stabilization.TwistedElliptic.ClassTwo
