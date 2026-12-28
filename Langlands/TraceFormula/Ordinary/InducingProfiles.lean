import Langlands.TraceFormula.Ordinary.OutsideProfiles
import Langlands.TraceFormula.Ordinary.InducingSections
import Langlands.TraceFormula.Ordinary.CentralInduction

/-! # Compact profiles detected by evaluation of induced sections -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.Analysis
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre
open scoped Classical CompactlySupported CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.SelectedTrace OutsideRatios

universe v w

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (D : DiscreteComponent.{w} F G) {t : ℝ}

local notation "M" => normOneSubgroup F G
local notation "pr" => canonicalNormOneProjection D.data.induction.hG

namespace DiscreteComponent

/-- A nonzero vector in the inducing class with the specified finite level
and archimedean coefficient bound. -/
def Visible (b : D.A.D.ordinary.Bound) (π : D.unrestricted t) : Prop :=
  ∃ x : π.val.model.P.space, x ≠ 0 ∧
    (∀ k ∈ b.level, π.val.model.act (pr (ofFinite F G k)) x = x) ∧
    ∀ ℓ : π.val.model.P.space →ₗ[ℂ] ℂ,
      (fun k : D.A.D.K => ℓ (π.val.model.act (pr (ofInfinite F G k.val)) x)) ∈ b.coeff

private theorem mem_profile (b : D.A.D.ordinary.Bound) (π : D.unrestricted t)
    (hv : D.Visible b π) (T : TraceTerm.{0,0} (M)) (ho : π.val ∈ Set.range T.classOf) :
    π.val ∈ profileClasses D.data.induction.hG T (D.data.atRadius t) D.A.D b := by
  obtain ⟨π,hπ⟩ := π
  change π ∈ Set.range T.classOf at ho
  obtain ⟨i,rfl⟩ := ho
  obtain ⟨x,hx,hf,hk⟩ := hv
  let U := T.model i
  obtain ⟨e, he⟩ := UnitaryClass.equivalent_model U
  let y := e.symm x
  have hy : y.val ≠ 0 := by
    intro h
    exact hx (e.symm.injective (show e.symm x = e.symm 0 by rw [map_zero]; exact Subtype.ext h))
  have hpart : y.val ∈ i.val := by
    rw [← T.part_model i]
    exact le_isotypicPart U.isometry U.P.irreducible y.property
  have hsel : i.val ≤ selectedSpan (T.parts (D.data.atRadius t)) :=
    (le_iSup (fun j : T.parts (D.data.atRadius t) => j.val.val) ⟨i, hπ.1⟩).trans
      (Submodule.le_topologicalClosure _)
  have he' (g : M) : e (U.act g y) = (T.classOf i).model.act g x := by
    rw [he, show e y = x from e.apply_symm_apply x]
    rfl
  refine ⟨i, ⟨⟨y.val, hsel hpart, (mem_profileAtLevel _ _ _ _ _ _).mpr ⟨?_, ?_⟩⟩, hy, hpart⟩, rfl⟩
  · intro k h
    exact congrArg Subtype.val (e.injective ((he' _).trans
      ((hf k h).trans (e.apply_symm_apply x).symm)))
  · intro ℓ
    let a := U.P.space.subtype.comp e.symm.toLinearEquiv.toLinearMap
    refine (congrArg (fun z => z ∈ b.coeff) ?_).mpr (hk (ℓ.toLinearMap.comp a))
    funext k
    exact congrArg (fun z : U.P.space => ℓ z.val) (e.eq_symm_apply.mpr (he' _))

theorem finite_visible (h : D.FiniteProfiles t) (b : D.A.D.ordinary.Bound) :
    {π : D.unrestricted t | D.Visible b π}.Finite := by
  let V (i : D.data.family.ι) := profileClasses D.data.induction.hG (D.data.family.term i)
    (D.data.atRadius t) D.A.D b
  have hV : (⋃ i, V i).Finite := Set.finite_iUnion fun i => finite_profileClasses _ _ _ _ b (h i)
  refine (hV.preimage (f := fun π : D.unrestricted t => π.val) Subtype.val_injective.injOn).subset ?_
  intro π hπ
  obtain ⟨i, _, hi⟩ := D.data.family.occurs π.property.2
  exact Set.mem_iUnion.mpr ⟨i, D.mem_profile b π hπ _ hi⟩

end DiscreteComponent

namespace InducingSections

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable (i : ↥(normOneSubgroup F G) →* H) (X : Set H) (f : C_c(H, ℂ)) (b : D.A.D.ordinary.Bound)

/-- Scalar left translates of the test along the conjugated Levi at each
point of evaluation, with one common bound. -/
def ProfileBound : Prop := ∀ x ∈ X,
  (∀ k ∈ b.level, ∀ y, f ((x⁻¹ * i (pr (ofFinite F G k)) * x)⁻¹ * y) = f y) ∧
  ∀ y, (fun k : D.A.D.K => f ((x⁻¹ * i (pr (ofInfinite F G k.val)) * x)⁻¹ * y)) ∈ b.coeff

variable {D i X f b}
variable {π : D.unrestricted t}
variable (R : InducingSections.{v,0} i π.val)

omit [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private theorem orbit_mem (s : R.sections) (hs : s.val ∈ translateSpace R.ρ ⊤ f)
    (x : H) {K : Type} (j : K → (M)) (E : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ E]
    (hf : ∀ y, (fun k => f ((x⁻¹ * i (j k) * x)⁻¹ * y)) ∈ E)
    (ℓ : π.val.model.P.space →ₗ[ℂ] ℂ) :
    (fun k => ℓ (π.val.model.act (j k) (R.eval s x))) ∈ E := by
  let a (k : K) := x⁻¹ * i (j k) * x
  let u (k : K) : R.sections := ⟨_, R.stable (a k) s⟩
  obtain ⟨n, p, c, hc, h⟩ := exists_interpolation E
  have hu (k : K) : u k = ∑ l, c l k • u (p l) := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, SetLike.val_smul]
    apply translateSpace_relation hs (a k) (fun l => a (p l)) (fun l => c l k)
    intro y
    exact (h _ (hf y) k).trans (Finset.sum_congr rfl fun l _ => mul_comm _ _)
  let L := ℓ.comp ((LinearMap.proj x).comp R.eval)
  have hL (k : K) : L (u k) = ℓ (π.val.model.act (j k) (R.eval s x)) := by
    change ℓ (R.eval ⟨_, R.stable (a k) s⟩ x) = _
    rw [R.translate, show x * a k = i (j k) * x by simp [a, ← mul_assoc], R.covariance]
  refine (congrArg (fun z => z ∈ E) ?_).mpr (E.sum_mem (t := Finset.univ)
    (fun l _ => E.smul_mem (L (u (p l))) (hc l)))
  funext k
  rw [← hL, hu k, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_comm]

omit [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private theorem visible_eval (s : R.sections) (hr : s.val ∈ translateSpace R.ρ ⊤ f)
    (hb : ProfileBound D i X f b) (x : H) (hx : x ∈ X) (hv' : R.eval s x ≠ 0) : D.Visible b π := by
  obtain ⟨hf,hk⟩ := hb x hx
  let _ : FiniteDimensional ℂ b.coeff := b.finite
  refine ⟨R.eval s x, hv', ?_, orbit_mem (π := π) R s hr x
    (fun k : D.A.D.ordinary.K => pr (ofInfinite F G k.val)) b.coeff hk⟩
  intro k h
  let g := i (pr (ofFinite F G k))
  have he : (⟨_, R.stable (x⁻¹ * g * x) s⟩ : R.sections) = s :=
    Subtype.ext (translateSpace_fixed hr _ (hf k h))
  have he' := congrArg (fun u => R.eval u x) he
  change R.eval ⟨_, R.stable (x⁻¹ * g * x) s⟩ x = R.eval s x at he'
  rw [R.translate, ← mul_assoc, mul_inv_cancel_left] at he'
  exact (R.covariance (pr (ofFinite F G k)) s x).symm.trans he'

variable (dg : Measure H) [IsFiniteMeasureOnCompacts dg] [dg.IsMulLeftInvariant]

private theorem action_mem (v : R.E) : R.action dg f v ∈ translateSpace R.ρ ⊤ f := by
  refine ⟨Submodule.mem_top, ?_⟩
  rw [R.action_apply]
  exact action_relations R.ρ R.norm dg (fun z => (R.continuous z).aestronglyMeasurable)
    f (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) v

/-- A nonzero action detected on sections forces the inducing class into
the common compact profile. -/
theorem visible (hb : ProfileBound D i X f b)
    (hs : ∀ v, R.action dg f v ∈ R.sections)
    (hd : ∀ s : R.sections, (∀ x ∈ X, R.eval s x = 0) → s = 0)
    (hne : R.action dg f ≠ 0) : D.Visible b π := by
  obtain ⟨v,hv⟩ : ∃ v, R.action dg f v ≠ 0 := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  let s : R.sections := ⟨_,hs v⟩
  obtain ⟨x,hx,hv'⟩ : ∃ x ∈ X, R.eval s x ≠ 0 := by
    by_contra! h
    exact hv (congrArg Subtype.val (hd s h))
  exact visible_eval (π := π) R s (action_mem (π := π) R dg v) hb x hx hv'

end InducingSections
end Langlands.TraceFormula.Ordinary
