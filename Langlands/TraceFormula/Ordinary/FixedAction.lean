import Langlands.TraceFormula.Ordinary.CentralAction
import Langlands.TraceFormula.Ordinary.FixedCompression
import Langlands.TraceFormula.Ordinary.SectionAction

/-! # Local action on the outside fixed space -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary

open CentralFibre

universe v w r

variable {F : Type} [Field F] [NumberField F]

namespace CentralDatum.Level

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem transport_action {D : Type*} [Group D] (π : Representation ℂ D E)
    (i : V →ₗᵢ[ℂ] E) (hs : ∀ y v, π y (i v) ∈ Set.range i) :
    ∃ a : Representation ℂ D V, ∀ y v, i (a y v) = π y (i v) := by
  choose f hf using hs
  let a (y : D) : Module.End ℂ V :=
    { toFun := f y
      map_add' := by
        intro v w
        apply i.injective
        rw [hf, map_add, map_add, map_add, hf, hf]
      map_smul' := by
        intro c v
        apply i.injective
        rw [hf, map_smul, map_smul, RingHom.id_apply, map_smul, hf] }
  refine ⟨{ toFun := a, map_one' := ?_, map_mul' := ?_ }, hf⟩
  · ext v
    apply i.injective
    change i (f 1 v) = i v
    rw [hf, map_one, Module.End.one_apply]
  · intro x y
    ext v
    apply i.injective
    change i (f (x * y) v) = i (f x (f y v))
    rw [hf, hf, hf, map_mul, Module.End.mul_apply]

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {A : CentralDatum F G} (L : A.Level)

/-- Embedding of the local height domain into the global one. -/
def localPoint : L.Domain →ₜ* domain A.Z where
  toFun y := ⟨ofPlaces F G L.V y.val,y.property⟩
  map_one' := Subtype.ext (map_one (ofPlaces F G L.V))
  map_mul' x y := Subtype.ext (map_mul (ofPlaces F G L.V) x.val y.val)
  continuous_toFun := ((ofPlaces F G L.V).continuous.comp continuous_subtype_val).subtype_mk _

theorem localPoint_commute (y : L.Domain) (k : L.K) :
    ofNormOne A.Z (L.outsideInclusion k) * L.localPoint y =
      L.localPoint y * ofNormOne A.Z (L.outsideInclusion k) :=
  Subtype.ext (ofPlaces_commute F G L.V y.val k.val).eq.symm

theorem localPoint_mul (x : normOneSubgroup F G) (y : L.Domain) (z : awayCenter L.V A.Z)
    (hy : atPlaces F G L.V x.val = y.val) (hz : awayPart F G L.V x.val = z.val) :
    ofNormOne A.Z x = ofCentral A.Z (awayInclusion L.V A.Z z) * L.localPoint y := by
  apply Subtype.ext
  change x.val = z.val.val * ofPlaces F G L.V y.val
  rw [← (ofPlaces_commute F G L.V y.val z.val).eq, ← hy, ← hz]
  exact (mul_inv_cancel_left _ _).symm

variable (ρ : Representation ℂ (normOneSubgroup F G) E)
  (hz : ∀ z : kernel A.Z, ∀ v, ρ z.val v = (A.onKernel z : ℂ) • v)
  (i : V →ₗᵢ[ℂ] E) (hi : ∀ x, x ∈ Set.range i ↔ ∀ k, ρ (L.outsideInclusion k) x = x)

include hi in
theorem stable_localPoint (y : L.Domain) (v : V) :
    A.extendAction ρ hz (L.localPoint y) (i v) ∈ Set.range i := by
  apply (hi _).mpr
  intro k
  have hk := (hi (i v)).mp ⟨v,rfl⟩ k
  rw [← A.extendAction_normOne ρ hz, ← Module.End.mul_apply, ← map_mul,
    L.localPoint_commute, map_mul, Module.End.mul_apply, A.extendAction_normOne, hk]

variable [LocallyOfFiniteType G.X.hom]
  (hd : IsClosed (domain A.Z : Set (AdelicGroupPoints F G)))
  (hc : ∀ v, Continuous (fun x => ρ x v))

include hi hd hc in
theorem exists_fixedAction : ∃ P : L.SectionAction V,
    ∀ y v, i (P.ρ y v) = A.extendAction ρ hz (L.localPoint y) (i v) := by
  obtain ⟨a,ha⟩ := transport_action ((A.extendAction ρ hz).comp L.localPoint.toMonoidHom)
    i (L.stable_localPoint ρ hz i hi)
  change ∀ y v, i (a y v) = A.extendAction ρ hz (L.localPoint y) (i v) at ha
  refine ⟨⟨a, ?_, ?_⟩, ha⟩
  · intro v
    apply i.isometry.isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def, ha]
    exact (A.continuous_extendAction ρ hz hd hc (i v)).comp L.localPoint.continuous
  · intro z v
    apply i.injective
    rw [ha, map_smul]
    exact A.extendAction_central ρ hz ⟨ofPlaces F G L.V z.val.val,z.property⟩ (i v)

/-- Restriction of the central extension, transported back along the fixed-space isometry. -/
def fixedAction : L.SectionAction V := (L.exists_fixedAction ρ hz i hi hd hc).choose

theorem fixedAction_apply (y : L.Domain) (v : V) :
    i ((L.fixedAction ρ hz i hi hd hc).ρ y v) = A.extendAction ρ hz (L.localPoint y) (i v) :=
  (L.exists_fixedAction ρ hz i hi hd hc).choose_spec y v

theorem fixedAction_localizes : (L.fixedAction ρ hz i hi hd hc).Localizes ρ i := by
  intro x y z hy hw v
  rw [← A.extendAction_normOne ρ hz, L.localPoint_mul x y z hy hw, map_mul,
    Module.End.mul_apply, A.extendAction_central, L.fixedAction_apply]

theorem fixedAction_norm (hu : ∀ x v, ‖ρ x v‖ = ‖v‖) (y : L.Domain) (v : V) :
    ‖(L.fixedAction ρ hz i hi hd hc).ρ y v‖ = ‖v‖ := by
  rw [← i.norm_map, L.fixedAction_apply, A.norm_extendAction ρ hz hu, i.norm_map]

end CentralDatum.Level

namespace LeviInputs.Level.SectionFamily.FixedModel

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

variable {S : LeviSystem F} {B : LeviInputs S} {L : B.Level}
  [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}} {t : ℝ}
  {C : GlobalLabels.{w} P t} {N : S.Levi} {A : SectionFamily.{v,w} C N}
  {M : S.Levi} {h : M ≤ N} {σ : (C.component M).support t} {ω : L.RelativeTwists h}
  {U : WeightedOperators.{r} (L.Tests N)} (I : A.FixedModel M h σ ω U)
  (hd : IsClosed (CentralFibre.domain (B.group N).A.Z : Set (AdelicGroupPoints F (B.group N).G)))

/-- The local action of the selected inducing sections on an outside fixed model. -/
def localAction : (L.atLevi N).SectionAction U.space :=
  (L.atLevi N).fixedAction (A.selected M h σ ω).ρ (A.selected_central M h σ ω)
    I.embed I.range hd (A.selected M h σ ω).continuous

theorem localizes : (I.localAction hd).Localizes (A.selected M h σ ω).ρ I.embed :=
  (L.atLevi N).fixedAction_localizes _ _ _ _ _ _

theorem localAction_norm (y : (L.atLevi N).Domain) (v : U.space) :
    ‖(I.localAction hd).ρ y v‖ = ‖v‖ :=
  (L.atLevi N).fixedAction_norm _ _ _ _ _ _ (A.selected M h σ ω).norm _ _

end LeviInputs.Level.SectionFamily.FixedModel
end Langlands.TraceFormula.Ordinary
