import Langlands.TraceFormula.Ordinary.CentralLift
import Langlands.Analysis.OperatorTraceIsometry

/-! # Irreducible unitary classes and their integrated characters -/

noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete

universe u v

/-- An irreducible realized as a closed invariant Hilbert subspace. The ambient action
and the unit vector are retained to compute multiplicity operators. -/
structure UnitaryModel (H : Type u) [Group H] [TopologicalSpace H] where
  E : Type v
  [normed : NormedAddCommGroup E]
  [innerSpace : InnerProductSpace ℂ E]
  [complete : CompleteSpace E]
  ρ : Representation ℂ H E
  isometry : ∀ g x, ‖ρ g x‖ = ‖x‖
  continuous : ∀ x, Continuous (fun g => ρ g x)
  P : PointedIrreducible ρ

attribute [instance] UnitaryModel.normed UnitaryModel.innerSpace UnitaryModel.complete

variable {H : Type u} [Group H] [TopologicalSpace H]

namespace UnitaryModel

variable (M N : UnitaryModel.{u,v} H)

/-- The action restricted to the irreducible space. -/
def act (g : H) (x : M.P.space) : M.P.space :=
  ⟨M.ρ g x, M.P.irreducible.2.2.1 g x x.property⟩

/-- Unitary equivalence of the restricted representations, ignoring the pointing. -/
def Equivalent : Prop :=
  ∃ e : M.P.space ≃ₗᵢ[ℂ] N.P.space, ∀ g x, e (M.act g x) = N.act g (e x)

def setoid (H : Type u) [Group H] [TopologicalSpace H] : Setoid (UnitaryModel.{u,v} H) where
  r := Equivalent
  iseqv := {
    refl := fun _ => ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl⟩
    symm := by
      rintro A B ⟨e, he⟩
      refine ⟨e.symm, fun g x => e.injective ?_⟩
      rw [he, e.apply_symm_apply, e.apply_symm_apply]
    trans := by
      rintro A B C ⟨e, he⟩ ⟨d, hd⟩
      exact ⟨e.trans d, fun g x => (congrArg d (he g x)).trans (hd g (e x))⟩ }

/-- The action of the specified subgroup is scalar with character `χ`. -/
def HasCharacter {Z : Subgroup H} (χ : Z →* Circle) : Prop :=
  ∀ z : Z, ∀ x : M.P.space, M.act z.val x = (χ z : ℂ) • x

theorem hasCharacter_iff {Z : Subgroup H} (χ : Z →* Circle) :
    M.HasCharacter χ ↔ ∀ z : Z, ∀ x ∈ M.P.space, M.ρ z.val x = (χ z : ℂ) • x := by
  exact ⟨fun h z x hx => congrArg Subtype.val (h z ⟨x, hx⟩),
    fun h z x => Subtype.ext (h z x x.property)⟩

variable {M N} in
theorem Equivalent.hasCharacter {Z : Subgroup H} {χ : Z →* Circle} (h : M.Equivalent N)
    (hM : M.HasCharacter χ) : N.HasCharacter χ := by
  obtain ⟨e, he⟩ := h
  intro z x
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [← he, hM, map_smul]

theorem character_unique {Z : Subgroup H} {χ ψ : Z →* Circle} (hχ : M.HasCharacter χ)
    (hψ : M.HasCharacter ψ) : χ = ψ := by
  have hp : M.P.point ≠ 0 := norm_ne_zero_iff.mp (by rw [M.P.norm_point]; exact one_ne_zero)
  exact MonoidHom.ext fun z => Subtype.ext
    (smul_left_injective ℂ hp ((hχ z M.P.point).symm.trans (hψ z M.P.point)))

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (μ : Measure H) [IsFiniteMeasureOnCompacts μ] (f : C_c(H, ℂ))

/-- Integrated operator on the irreducible copy, expressed by ambient compression. -/
def integrated : M.P.space →L[ℂ] M.P.space :=
  CentralLift.action μ M.isometry M.continuous M.P.space f

theorem integrated_apply (x : M.P.space) : M.integrated μ f x =
    ∫ g, f g • M.act g x ∂μ := by
  have hi : (∫ g, f g • M.ρ g x ∂μ) =
      ((∫ g, f g • M.act g x ∂μ : M.P.space) : M.E) :=
    M.P.space.subtypeₗᵢ.integral_comp_comm (μ := μ) (fun g => f g • M.act g x)
  simp only [integrated, CentralLift.action, summandCompression, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, integratedOperator_apply, hi,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem integrated_conj (e : M.P.space ≃ₗᵢ[ℂ] N.P.space)
    (he : ∀ g x, e (M.act g x) = N.act g (e x)) :
    N.integrated μ f = isometryConj e (M.integrated μ f) := by
  ext x : 1
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [isometryConj_apply, N.integrated_apply, M.integrated_apply]
  simpa only [LinearIsometryEquiv.coe_toLinearIsometry, map_smul, he] using
    e.toLinearIsometry.integral_comp_comm (μ := μ) (fun g => f g • M.act g y)

variable {M N} in
theorem Equivalent.trace (h : M.Equivalent N) (ht : IsTraceClass (M.integrated μ f)) :
    IsTraceClass (N.integrated μ f) ∧
      operatorTrace (N.integrated μ f) = operatorTrace (M.integrated μ f) := by
  obtain ⟨e, he⟩ := h
  rw [M.integrated_conj N μ f e he]
  exact ⟨isTraceClass_isometryConj e _ ht, operatorTrace_isometryConj e _ ht⟩

end UnitaryModel

/-- The unitary dual in the indicated Hilbert-space universe. -/
def UnitaryClass (H : Type u) [Group H] [TopologicalSpace H] :=
  Quotient (UnitaryModel.setoid.{u,v} H)

namespace UnitaryClass

variable (M : UnitaryModel.{u,v} H) (π : UnitaryClass.{u,v} H)

def ofModel : UnitaryClass.{u,v} H := Quotient.mk _ M

def model : UnitaryModel.{u,v} H := Quotient.out π

@[simp] theorem ofModel_model : ofModel π.model = π := Quotient.out_eq π

theorem ofModel_eq_iff (N : UnitaryModel.{u,v} H) :
    ofModel M = ofModel N ↔ M.Equivalent N := Quotient.eq

theorem equivalent_model : M.Equivalent (ofModel M).model :=
  (ofModel_eq_iff M _).mp (ofModel_model _).symm

variable {Z : Subgroup H}

/-- The central-character condition on a class when `Z` is central. -/
def HasCharacter (χ : Z →* Circle) : Prop := π.model.HasCharacter χ

@[simp] theorem ofModel_hasCharacter (χ : Z →* Circle) :
    (ofModel M).HasCharacter χ ↔ M.HasCharacter χ :=
  ⟨((UnitaryModel.setoid H).symm (equivalent_model M) :
    (ofModel M).model.Equivalent M).hasCharacter, (equivalent_model M).hasCharacter⟩

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (μ : Measure H) [IsFiniteMeasureOnCompacts μ] (f : C_c(H, ℂ))

def Traceable : Prop := IsTraceClass (π.model.integrated μ f)

/-- Character value on a test, used with `Traceable`. -/
def character : ℂ := operatorTrace (π.model.integrated μ f)

theorem character_ofModel (ht : IsTraceClass (M.integrated μ f)) :
    (ofModel M).Traceable μ f ∧ (ofModel M).character μ f = operatorTrace (M.integrated μ f) :=
  (equivalent_model M).trace μ f ht

@[simp] theorem ofModel_traceable_iff : (ofModel M).Traceable μ f ↔
    IsTraceClass (M.integrated μ f) := by
  have h : (ofModel M).model.Equivalent M := (ofModel_eq_iff _ _).mp (ofModel_model _)
  exact ⟨fun ht => (h.trace μ f ht).1, fun ht => (character_ofModel M μ f ht).1⟩

variable [IsTopologicalGroup H] (hZ : Z ≤ Subgroup.center H) {χ : Z →* Circle}
    (hχ : π.HasCharacter χ)

include hZ hχ in
theorem character_translate [Measure.IsMulLeftInvariant μ] (z : Z) (ht : π.Traceable μ f) :
    π.Traceable μ (CentralLift.translate z f) ∧
    π.character μ (CentralLift.translate z f) = (χ z : ℂ)⁻¹ * π.character μ f :=
  CentralLift.trace_translate χ μ π.model.isometry π.model.continuous π.model.P.space hZ
    ((π.model.hasCharacter_iff χ).mp hχ) z f ht

variable (μZ : Measure Z) [Measure.IsMulRightInvariant μZ]
    [MeasurableSpace (LeftQuotient Z)] {ν : Measure (LeftQuotient Z)}

include hZ hχ in
theorem character_eq_of_project_eq (hν : IsCompatible Z μ μZ ν) {f' : C_c(H, ℂ)}
    (he : CentralLift.project μZ χ f = CentralLift.project μZ χ f') :
    π.character μ f = π.character μ f' ∧ (π.Traceable μ f ↔ π.Traceable μ f') := by
  have h : π.model.integrated μ f = π.model.integrated μ f' :=
    CentralLift.action_eq_of_project_eq μZ χ μ π.model.isometry π.model.continuous
      π.model.P.space hZ ((π.model.hasCharacter_iff χ).mp hχ) hν he
  simp only [character, Traceable, h, iff_self, and_self]

end UnitaryClass

end Langlands.TraceFormula.Ordinary
