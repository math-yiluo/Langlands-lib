import Langlands.TraceFormula.Ordinary.ArchCentral
import Langlands.Representation.RealReductive.Instances.GeneralLinear

/-! # Full central character on an archimedean torus -/

noncomputable section

open Langlands.RealReductive Langlands.HarishChandraSchwartz
open scoped ENNReal NNReal

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary.ArchTorus

universe u v

open Arch

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) (ζ : (⊤ : Subgroup G) →* Circle)

/-- Realize the quotient by the whole group as the zero-dimensional general linear group. -/
def schwartz : TestModel G :=
  archSchwartzOf R ⊤ ζ 1 (glReal 0)

omit [IsTopologicalGroup G] in
theorem quotient_properties :
    let π : G →* Langlands.GeneralLinear 0 ℝ := 1
    Continuous π ∧ IsOpenMap π ∧ Function.Surjective π ∧ π.ker = ⊤ := by
  refine ⟨continuous_const, ?_, fun y => ⟨1, Subsingleton.elim _ _⟩, ?_⟩
  · intro s _
    exact isOpen_discrete _
  · exact top_unique fun x _ => Subsingleton.elim _ _

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem value_at_one {f : G → ℂ} (h : IsEquivariant ⊤ ζ f) (x : G) :
    f x = (ζ ⟨x, trivial⟩ : ℂ)⁻¹ * f 1 := by
  simpa only [mul_one] using h ⟨x, trivial⟩ 1

theorem mem_hecke (f : G → ℂ) :
    f ∈ (archHecke R ⊤ ζ).carrier ↔ IsEquivariant ⊤ ζ f ∧ f ∈ smooth R := by
  refine ⟨fun h => ⟨h.1.2.1, h.1.1⟩, ?_⟩
  rintro ⟨hf, hs⟩
  refine (mem_archHecke_iff R ⊤ ζ f).mpr ⟨⟨hs, hf, ?_⟩,
    Submodule.span ℂ {f}, Submodule.fg_span_singleton _, ?_⟩
  · exact ⟨{QuotientGroup.mk 1}, isCompact_singleton,
      fun _ _ => Set.mem_singleton_iff.mpr (QuotientGroup.eq.mpr (Subgroup.mem_top _))⟩
  · intro p
    let z : (⊤ : Subgroup G) := ⟨p.1.val * p.2.val, trivial⟩
    have e : (fun x => f (p.1.val * x * p.2.val)) = (ζ z : ℂ)⁻¹ • f := by
      funext x
      rw [mul_right_comm]
      exact hf z x
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem bound_lt_top {f : smooth R} (hf : IsEquivariant ⊤ ζ f.val)
    (a b : ℝ) (i : Words R × ℝ≥0) :
    bound R (fun _ => a) (fun _ => b) i f < ⊤ := by
  have hZ : (⊤ : Subgroup G) ≤ Subgroup.center G :=
    fun x _ => Subgroup.mem_center_iff.mpr fun y => mul_comm y x
  have hm := hf.mixed R hZ i.1
  have hn (x : G) : ‖(mixed R i.1 f).val x‖ₑ = ‖(mixed R i.1 f).val 1‖ₑ := by
    have he := hm.norm_apply ⟨x, trivial⟩ 1
    simpa only [mul_one, ofReal_norm] using congrArg ENNReal.ofReal he
  simp only [bound, nu, hn, weight, iSup_const]
  exact ENNReal.mul_lt_top (enorm_lt_top) ENNReal.ofReal_lt_top

theorem mem_schwartz (f : G → ℂ) :
    f ∈ (schwartz R ζ).carrier ↔ IsEquivariant ⊤ ζ f ∧ f ∈ smooth R := by
  let d := Classical.choice (glReal 0).nonempty_iwasawaCoordinates
  let a := RealReductiveGroup.sphericalXi d 1
  let b := (glReal 0).cartanLength 1
  change f ∈ weightedFunctions R ⊤ ζ (fun _ => a) (fun _ => b) ↔ _
  refine ⟨fun h => ⟨h.1, h.2.choose⟩, ?_⟩
  rintro ⟨hf, hs⟩
  exact ⟨hf, hs, fun i => bound_lt_top R ζ (f := ⟨f, hs⟩) hf a b i⟩

theorem carrier_eq : (archHecke R ⊤ ζ).carrier = (schwartz R ζ).carrier := by
  ext f
  rw [mem_hecke, mem_schwartz]

theorem hecke_finite : FiniteDimensional ℂ (archHecke R ⊤ ζ).Tests := by
  let L := (LinearMap.proj (1 : G)).comp (archHecke R ⊤ ζ).values
  refine FiniteDimensional.of_injective L ?_
  intro f g h
  apply TestModel.ext
  intro x
  have hf := ((mem_hecke R ζ _).mp (TestModel.mem f)).1
  have hg := ((mem_hecke R ζ _).mp (TestModel.mem g)).1
  rw [value_at_one ζ hf x, value_at_one ζ hg x, show f 1 = g 1 from h]

/-- Identity on functions, with continuous inverse for the actual test topologies. -/
def heckeEquiv : (archHecke R ⊤ ζ).Tests ≃L[ℂ] (schwartz R ζ).Tests := by
  let e : (archHecke R ⊤ ζ).Tests ≃ₗ[ℂ] (schwartz R ζ).Tests :=
    LinearEquiv.ofEq _ _ (carrier_eq R ζ)
  let := hecke_finite R ζ
  let : T2Space (schwartz R ζ).Tests := by
    unfold schwartz archSchwartzOf
    infer_instance
  exact e.toContinuousLinearEquiv

@[simp] theorem heckeEquiv_apply (f : (archHecke R ⊤ ζ).Tests) (x : G) :
    heckeEquiv R ζ f x = f x := rfl

theorem dense : (archHecke R ⊤ ζ).DenseInclusion (schwartz R ζ) :=
  ⟨(heckeEquiv R ζ).toContinuousLinearMap, heckeEquiv_apply R ζ,
    (heckeEquiv R ζ).injective, (heckeEquiv R ζ).surjective.denseRange⟩

end Langlands.TraceFormula.Ordinary.ArchTorus
