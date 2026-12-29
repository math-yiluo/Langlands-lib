import Langlands.TraceFormula.Ordinary.ConjugateProfiles
import Langlands.TraceFormula.Ordinary.ChamberExpansion

/-! # Finite inducing support before and after central projection -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3200000

open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped Classical

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {N : S.Levi}
  (A : SectionFamily.{v,w} C N) (M : S.Levi) (h : M ≤ N)

/-- Section regularity and compact restriction on the full inducing
spectrum, including central characters discarded by projection. -/
structure CompactModel : Prop where
  compatible : (B.group N).A.D.CompatibleAtInfinity (C.component M).A.D (B.between h)
  smooth : ∀ π η (g : (B.group N).A.D.normOne) v,
    (A.model M h π η).action (C.component N).dg g.val v ∈ (A.model M h π η).sections
  determined : ∀ π η (s : (A.model M h π η).sections),
    (∀ x ∈ (B.group N).A.D.compactPoints, (A.model M h π η).eval s x = 0) → s = 0

namespace CompactModel

variable {A M h} (U : A.CompactModel M h) (hp : (C.component M).FiniteProfiles t)
  (g : (B.group N).A.D.normOne)

include U hp

/-- Even allowing the twist to vary, the action of one test sees only
finitely many unrestricted discrete classes. -/
theorem finite_action :
    {π : (C.component M).unrestricted t | ∃ η, ((A.family M h).op π η).action g ≠ 0}.Finite := by
  obtain ⟨b,hb⟩ := (B.group N).A.D.exists_profileBound (B.between h) (C.component M)
    U.compatible g
  apply ((C.component M).finite_visible hp b).subset
  rintro π ⟨η,hη⟩
  exact InducingSections.visible (π := π) (A.model M h π η) (C.component N).dg hb
    (U.smooth π η g) (U.determined π η) hη

/-- The same conclusion on central and unramified labels for a level test. -/
theorem finite_level (f : L.Tests N) :
    {σ : C.Spherical M | ∃ η, (A.system.atLevel M h σ.val η).action f ≠ 0}.Finite := by
  let e : C.Spherical M → (C.component M).unrestricted t :=
    fun σ => ⟨σ.val.val, σ.val.property.1⟩
  have he : Function.Injective e := fun _ _ hσ =>
    Subtype.ext (Subtype.ext (congrArg (fun π : (C.component M).unrestricted t => π.val) hσ))
  exact (U.finite_action hp ((L.atLevi N).lift f)).preimage (f := e) he.injOn

/-- Changing weights leaves the support bound valid. In particular the
integrated weighted traces are summable on any subset of the discrete labels. -/
theorem summable (W : A.SphericalWeights) (p : (C.component M).unrestricted t → Prop) :
    Summable (fun π : Subtype p =>
      ((A.reweight W).family M h).contribution (P.axis h) g π.val) := by
  have hf := (U.finite_action hp g).preimage (f := @Subtype.val _ p) Subtype.val_injective.injOn
  apply summable_of_ne_finset_zero (s := hf.toFinset)
  intro π hπ
  have hz (η : L.RelativeTwists h) : (((A.reweight W).family M h).op π.val η).action g = 0 := by
    by_contra hn
    exact hπ (hf.mem_toFinset.mpr ⟨η,hn⟩)
  unfold CentralInduction.contribution
  simp only [WeightedOperators.trace_apply, hz, ContinuousLinearMap.comp_zero, operatorTrace_zero,
    mul_zero, integral_zero]

end CompactModel

variable {A} (T : A.ChamberFactorization D)

/-- Summability for the characters excluded from the projected expansion. -/
theorem ChamberFactorization.complement (u : ∀ M h, A.CompactModel M h)
    (hp : ∀ M, (C.component M).FiniteProfiles t) (f : L.Tests N) :
    ChamberFactorization.Estimates.Complement T f := by
  intro M h
  exact (u M h).summable (hp M) ((L.atLevi N).lift f) T.globalWeights _

end Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily
