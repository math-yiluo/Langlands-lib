import Langlands.TraceFormula.Ordinary.InducingProfiles

/-! # The inducing vectors of a fixed compact profile -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2100000

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.Analysis
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre
open scoped Classical CompactlySupported CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.SelectedTrace

universe v w

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (D : DiscreteComponent.{w} F G) {t : ℝ} (b : D.A.D.ordinary.Bound) (π : D.unrestricted t)

local notation "M" => normOneSubgroup F G
local notation "pr" => canonicalNormOneProjection D.data.induction.hG

namespace DiscreteComponent

/-- The profile on the chosen irreducible model of a discrete class.
We test all algebraic functionals on the inducing space. -/
def profileVectors : Submodule ℂ π.val.model.P.space where
  carrier := {x | (∀ k ∈ b.level, π.val.model.actionIsometry (pr (ofFinite F G k)) x = x) ∧
    ∀ ℓ : π.val.model.P.space →ₗ[ℂ] ℂ,
      (fun k : D.A.D.ordinary.K =>
        ℓ (π.val.model.actionIsometry (pr (ofInfinite F G k.val)) x)) ∈ b.coeff}
  zero_mem' := by
    refine ⟨fun _ _ => map_zero _, fun ℓ => ?_⟩
    simp only [map_zero]
    exact b.coeff.zero_mem
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨fun k hk => by rw [map_add, hx k hk, hy k hk], fun ℓ => ?_⟩
    simp only [map_add]
    exact b.coeff.add_mem (hx' ℓ) (hy' ℓ)
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    refine ⟨fun k hk => by rw [map_smul, hx k hk], fun ℓ => ?_⟩
    simp only [map_smul]
    exact b.coeff.smul_mem c (hx' ℓ)

private theorem finite_of_occurs (T : TraceTerm.{0,0} (M)) (ho : π.val ∈ Set.range T.classOf)
    (ht : T.FiniteProfiles D.data.induction.hG (D.data.atRadius t) D.A.D) :
    FiniteDimensional ℂ (D.profileVectors b π) := by
  obtain ⟨π,hπ⟩ := π
  change π ∈ Set.range T.classOf at ho
  obtain ⟨i,rfl⟩ := ho
  let U := T.model i
  obtain ⟨e, he⟩ := UnitaryClass.equivalent_model U
  let a : (T.classOf i).model.P.space →ₗ[ℂ] T.E :=
    U.P.space.subtype.comp e.symm.toLinearEquiv.toLinearMap
  let V := T.profileSpace D.data.induction.hG (D.data.atRadius t) D.A.D b
  have : FiniteDimensional ℂ V := ht b
  have hs : D.profileVectors b ⟨T.classOf i, hπ⟩ ≤ V.comap a := by
    intro x hx
    obtain ⟨hf,hk⟩ := hx
    let y := e.symm x
    have hpart : y.val ∈ i.val := by
      rw [← T.part_model i]
      exact le_isotypicPart U.isometry U.P.irreducible y.property
    have hsel : i.val ≤ selectedSpan (T.parts (D.data.atRadius t)) :=
      (le_iSup (fun j : T.parts (D.data.atRadius t) => j.val.val) ⟨i, hπ.1⟩).trans
        (Submodule.le_topologicalClosure _)
    have he' (g : M) : e (U.act g y) = (T.classOf i).model.act g x := by
      rw [he, show e y = x from e.apply_symm_apply x]
      rfl
    change y.val ∈ V
    refine ⟨hsel hpart, (mem_profileAtLevel _ _ _ _ _ _).mpr ⟨?_, ?_⟩⟩
    · intro k h
      exact congrArg Subtype.val (e.injective ((he' _).trans
        ((hf k h).trans (e.apply_symm_apply x).symm)))
    · intro ℓ
      refine (congrArg (fun z => z ∈ b.coeff) ?_).mpr (hk (ℓ.toLinearMap.comp a))
      funext k
      exact congrArg (fun z : U.P.space => ℓ z.val) (e.eq_symm_apply.mpr (he' _))
  let j : D.profileVectors b ⟨T.classOf i, hπ⟩ →ₗ[ℂ] V :=
    a.restrict (q := V) (fun _ hx => hs hx)
  refine FiniteDimensional.of_injective j ?_
  intro x y heq
  exact Subtype.ext (e.symm.injective (Subtype.ext (congrArg (fun z : V => z.val) heq)))

/-- A single occurrence is enough to bound the inducing vector space. -/
theorem finite_profileVectors (h : D.FiniteProfiles t) :
    FiniteDimensional ℂ (D.profileVectors b π) := by
  obtain ⟨i, _, hi⟩ := D.data.family.occurs π.property.2
  exact D.finite_of_occurs b π _ hi (h i)

end DiscreteComponent

namespace InducingSections

open private orbit_mem from Langlands.TraceFormula.Ordinary.InducingProfiles

variable {H : Type} [Group H] [TopologicalSpace H] {i : ↥(normOneSubgroup F G) →* H}
  {X : Set H} {f : C_c(H, ℂ)}
  {D b π} (R : InducingSections.{v,0} i π.val)

/-- Evaluation of a section satisfying the translate relations lands
in the same finite profile at every point of the indicated set. -/
theorem eval_mem_profileVectors (s : R.sections) (hr : s.val ∈ translateSpace R.ρ ⊤ f)
    (hb : ProfileBound D i X f b) (x : H) (hx : x ∈ X) : R.eval s x ∈ D.profileVectors b π := by
  obtain ⟨hf,hk⟩ := hb x hx
  let _ : FiniteDimensional ℂ b.coeff := b.finite
  refine ⟨?_, orbit_mem (π := π) R s hr x
    (fun k : D.A.D.ordinary.K => pr (ofInfinite F G k.val)) b.coeff hk⟩
  intro k h
  let g := i (pr (ofFinite F G k))
  have he : (⟨_, R.stable (x⁻¹ * g * x) s⟩ : R.sections) = s :=
    Subtype.ext (translateSpace_fixed hr _ (hf k h))
  have he' := congrArg (fun u => R.eval u x) he
  change R.eval ⟨_, R.stable (x⁻¹ * g * x) s⟩ x = R.eval s x at he'
  rw [R.translate, ← mul_assoc, mul_inv_cancel_left] at he'
  exact (R.covariance (pr (ofFinite F G k)) s x).symm.trans he'

end InducingSections
end Langlands.TraceFormula.Ordinary
