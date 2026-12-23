import Langlands.TraceFormula.Ordinary.DiscreteAt
import Langlands.TraceFormula.TwistedDiscrete.SelectedProfileSpan
import Langlands.TraceFormula.TwistedDiscrete.TranslateProfileEstimate
import Langlands.Global.AdelicGroupNormOneFunctorial

/-! # Translate estimates from finite-dimensional spaces of compact profiles -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Stabilization.Geometric

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.SelectedTrace TwistedDiscrete.ProperLevi

universe w

variable {F : Type} [Field F] [NumberField F]

section

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)

local notation "pr" => canonicalNormOneProjection hG

private theorem projection_compact {M : Type} [Group M] [TopologicalSpace M]
    (j : M →ₜ* AdelicGroupPoints F G) (K : Subgroup M) (hK : IsCompact (K : Set M))
    {x : M} (hx : x ∈ K) : (pr (j x)).val = j x := by
  have hm := compactSubgroup_le_normOneSubgroup F G (K.map j.toMonoidHom)
    (hK.image j.continuous) (show j x ∈ K.map j.toMonoidHom from ⟨x, hx, rfl⟩)
  exact congrArg Subtype.val (canonicalNormOneProjection_coe hG ⟨j x, hm⟩)

namespace TraceTerm

variable (T : TraceTerm.{0,0} (normOneSubgroup F G))
    (s : Set (UnitaryClass.{0,0} (normOneSubgroup F G))) (D : TestCompacts F G)

/-- In the selected space take vectors fixed by the finite level whose scalar
profiles on the infinite compact belong to the indicated coefficient space. -/
def profileSpace (b : D.ordinary.Bound) : Submodule ℂ T.E :=
  selectedSpan (T.parts s) ⊓ profileAtLevel (T.ρ.comp pr) (fun g => T.isometry (pr g))
    D.K b.level b.coeff

/-- Finiteness at each fixed compact profile and finite level. -/
def FiniteProfiles : Prop := ∀ b : D.ordinary.Bound, FiniteDimensional ℂ (T.profileSpace hG s D b)

theorem translateSpace_le_profileSpace (b : D.ordinary.Bound) (f : D.ordinary.space)
    (hb : D.ordinary.HasBound b f.val) :
    translateSpace T.ρ (selectedSpan (T.parts s)) (D.restrict f) ≤ T.profileSpace hG s D b := by
  intro x hx
  refine ⟨hx.1, (mem_profileAtLevel _ _ _ _ _ _).mpr ⟨?_, ?_⟩⟩
  · intro u hu
    apply translateSpace_fixed hx (pr (ofFinite F G u))
    intro y
    rw [D.restrict_apply, D.restrict_apply, Subgroup.coe_mul, Subgroup.coe_inv,
      projection_compact hG (ofFinite F G) D.Kf.toSubgroup D.compact_finite (b.le hu), ← map_inv]
    exact hb.2.2.1 u⁻¹ (b.level.inv_mem hu) y.val
  · intro ℓ
    let _ : FiniteDimensional ℂ b.coeff := b.finite
    refine translateSpace_profile hx (fun k : D.ordinary.K => pr (ofInfinite F G k.val)) b.coeff ?_ ℓ
    intro y
    have eq (k : D.ordinary.K) : (pr (ofInfinite F G k.val)).val = ofInfinite F G k.val :=
      projection_compact hG (ofInfinite F G) D.K D.compact k.property
    simp only [D.restrict_apply, Subgroup.coe_mul, Subgroup.coe_inv, eq]
    exact hb.1 y.val

theorem finite_translateSpace (h : T.FiniteProfiles hG s D) (g : D.normOne) :
    FiniteDimensional ℂ (translateSpace T.ρ (selectedSpan (T.parts s)) g.val) := by
  obtain ⟨f, hf⟩ := g.property
  obtain ⟨b, hb⟩ := f.property.2.2.2
  rw [← hf]
  let _ := h b
  exact Submodule.finiteDimensional_of_le (T.translateSpace_le_profileSpace hG s D b f hb)

end TraceTerm

variable [IsAffineHom G.X.hom]

namespace DiscreteComponent

attribute [local instance] haar

variable (D : DiscreteComponent.{w} F G) (t : ℝ)

/-- The fixed-profile finiteness condition on the main and inducing spaces. -/
def FiniteProfiles : Prop := ∀ i, (D.data.family.term i).FiniteProfiles
  D.data.induction.hG (D.data.atRadius t) D.A.D

theorem estimated_of_finiteProfiles (h : D.FiniteProfiles t) (g : D.A.D.normOne) :
    D.Estimated t g := by
  intro i
  exact hasTranslateEstimate_of_finite _ _ _ _
    (g.val.continuous.integrable_of_hasCompactSupport g.val.hasCompactSupport)
    ((D.data.family.term i).finite_translateSpace _ _ _ (h i) g)

end DiscreteComponent
end

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  componentAffineHom

variable {G : GlobalKGroup F} (D : DiscreteSystem.{w} G) (t : ℝ)

theorem DiscreteSystem.estimated_of_finiteProfiles (h : ∀ i, (D.component i).FiniteProfiles t)
    (L : D.Level) (f : L.Tests) : L.Estimated t f :=
  fun i => (D.component i).estimated_of_finiteProfiles t (h i) _

end Langlands.TraceFormula.Ordinary
