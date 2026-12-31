import Langlands.TraceFormula.Ordinary.OutsideSplitPicture
import Langlands.TraceFormula.Ordinary.NormOneAdjoint

/-! # Uniform finite-dimensional images of the split section action and its adjoint -/

noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

open MeasureTheory Langlands.Global Langlands.CompactIwasawa
open scoped CategoryTheory.MonObj CompactlySupported InnerProductSpace
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

namespace InducingKernel
open Local.ConstantTerm

variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group M] [TopologicalSpace M] [T2Space M]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [MeasurableSpace M] [BorelSpace M]
  (I : IwasawaChart G M) (f : C_c(G, ℂ)) (dk : Measure I.K) [IsFiniteMeasure dk]

/-- A single finite-dimensional image bound for all inducing weights. -/
theorem finite_images (hf : LeftFinite I f) :
    ∃ S : Submodule ℂ (Lp ℂ 2 dk), FiniteDimensional ℂ S ∧
      ∀ (dm : Measure M) (du : Measure I.U) [IsFiniteMeasureOnCompacts dm]
        [IsFiniteMeasureOnCompacts du] (w : C(M, ℂ)) (v : Lp ℂ 2 dk),
        operator I f dm du dk w v ∈ S := by
  obtain ⟨W, hW, h⟩ := hf
  let c := ContinuousMap.coeFnLinearMap (α := I.K) (M := ℂ) ℂ
  let V := W.comap c
  let u : V →ₗ[ℂ] W := (c.domRestrict V).codRestrict W (fun p => p.property)
  have hV : FiniteDimensional ℂ V := by
    apply FiniteDimensional.of_injective u
    exact fun _ _ he => Subtype.ext (ContinuousMap.ext (congrFun (congrArg Subtype.val he)))
  let j := ContinuousMap.toLp (E := ℂ) 2 dk ℂ
  refine ⟨V.map j.toLinearMap, Module.Finite.map V _, ?_⟩
  intro dm du _ _ w v
  have hc := V.closed_of_finiteDimensional
  exact ⟨_, profile_mem dk (kernel I f dm du w).toContinuousMap V hc
    (column_mem I f dm du w V hc h) v, rfl⟩

theorem adjoint_isometryConj {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace H] [CompleteSpace J]
    (e : H ≃ₗᵢ[ℂ] J) (T : H →L[ℂ] H) :
    (isometryConj e T).adjoint = isometryConj e T.adjoint := by
  ext1 y
  obtain ⟨y, rfl⟩ := e.surjective y
  apply ext_inner_left ℂ
  intro x
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [ContinuousLinearMap.adjoint_inner_right, isometryConj_apply, isometryConj_apply,
    e.inner_map_map, e.inner_map_map, ContinuousLinearMap.adjoint_inner_right]

end InducingKernel

namespace SplitDual.Upper
open InducingKernel

variable (F : Type) [Field F] [NumberField F]
  (C : TestCompacts F (ambientGroup F)) (hC : IsMaximalCompact C.K)
  (π : UnitaryClass.{0,0} (normOneSubgroup F (group F)))
  (hπ : π ∈ Set.range (mainTerm (reductive F)).classOf)
  (dg : Measure (normOneSubgroup F (ambientGroup F))) [dg.IsHaarMeasure]
  (f : C.normOne)

local notation "χ₀" => discreteCharacter π hπ
local notation "E₀" => principalSpace F C hC χ₀ 0
local notation "dk" => compactMeasure F C hC

theorem adjoint_fixedSectionsOp (x : ℝ) :
    (fixedSectionsOp F C hC x π hπ dg f).adjoint =
      fixedSectionsOp F C hC x π hπ dg (C.adjointTest (reductive_ambient F) f) := by
  have : dg.IsMulRightInvariant := by
    have := normOneHaarRightInvariant F (ambientGroup F) (reductive_ambient F).smooth
      (reductive_ambient F).connectedSpace
    rw [Measure.isMulLeftInvariant_eq_smul dg Measure.haar]
    infer_instance
  have : dg.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant dg
  unfold fixedSectionsOp
  refine (adjoint_isometryConj (changeTwist F C hC χ₀ x 0)
    ((discreteSections F C hC π hπ x).action dg f.val)).trans ?_
  exact congrArg (isometryConj (changeTwist F C hC χ₀ x 0))
    ((discreteSections F C hC π hπ x).action_adjoint dg
      (C.adjointTest_apply (reductive_ambient F) f)).symm

theorem fixedSectionsOp_images :
    ∃ S : Submodule ℂ (Lp ℂ 2 dk), FiniteDimensional ℂ S ∧
      ∀ (π : UnitaryClass.{0,0} (normOneSubgroup F (group F)))
        (hπ : π ∈ Set.range (mainTerm (reductive F)).classOf)
        (dg : Measure (normOneSubgroup F (ambientGroup F))) [dg.IsHaarMeasure]
        (x : ℝ) (v : principalSpace F C hC (discreteCharacter π hπ) 0),
        (fixedSectionsOp F C hC x π hπ dg f v).val ∈ S := by
  obtain ⟨a, rfl⟩ := C.toNormOne_surjective f
  obtain ⟨S, hS, h⟩ := finite_images _ (adelicTest C a) dk
    (leftFinite_ordinary _ C a (testChart_infinite F C hC))
  refine ⟨S, hS, ?_⟩
  intro π hπ dg _ x v
  rw [fixedSectionsOp_val]
  exact S.smul_mem _ (h Measure.haar (unipotentMeasure F C hC)
    (principalWeight F (discreteCharacter π hπ) x) v.val)

/-- Restriction of an ambient finite image bound to a discrete class's fixed picture. -/
def sectionBlock (W : Submodule ℂ (Lp ℂ 2 dk)) : Submodule ℂ E₀ :=
  W.comap (picture (testChart F C hC) (principalWeight F χ₀ 0) dk).subtype

theorem sectionBlock_finite (W : Submodule ℂ (Lp ℂ 2 dk)) (hW : FiniteDimensional ℂ W) :
    FiniteDimensional ℂ (sectionBlock F C hC π hπ W) := by
  let j : sectionBlock F C hC π hπ W →ₗ[ℂ] W :=
    { toFun := fun v => ⟨v.val.val, v.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hj : Function.Injective j := by
    intro a b he
    have e : a.val.val = b.val.val := congrArg (fun z : W => z.val) he
    exact Subtype.ext (show a.val = b.val from Subtype.ext e)
  exact FiniteDimensional.of_injective j hj

theorem mem_sectionBlock (W : Submodule ℂ (Lp ℂ 2 dk)) (v : E₀) (hv : v.val ∈ W) :
    v ∈ sectionBlock F C hC π hπ W := hv

theorem fixedSectionsOp_image :
    ∃ V : Submodule ℂ E₀, FiniteDimensional ℂ V ∧
      ∀ (x : ℝ) (v : E₀), fixedSectionsOp F C hC x π hπ dg f v ∈ V := by
  obtain ⟨S, hS, h⟩ := fixedSectionsOp_images F C hC f
  exact ⟨sectionBlock F C hC π hπ S, sectionBlock_finite F C hC π hπ S hS,
    fun x v => mem_sectionBlock F C hC π hπ S (fixedSectionsOp F C hC x π hπ dg f v)
      (h π hπ dg x v)⟩

private theorem combine_images {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A B : ℝ → E →L[ℂ] E) (h : ∀ x, (A x).adjoint = B x)
    (ha : ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧ ∀ x v, A x v ∈ V)
    (hb : ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧ ∀ x v, B x v ∈ V) :
    ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧ ∀ x v, A x v ∈ V ∧ (A x).adjoint v ∈ V := by
  obtain ⟨S, hS, a⟩ := ha
  obtain ⟨T, hT, b⟩ := hb
  refine ⟨S ⊔ T, Submodule.finiteDimensional_sup S T, ?_⟩
  intro x v
  rw [h x]
  exact ⟨(show S ≤ S ⊔ T from le_sup_left) (a x v),
    (show T ≤ S ⊔ T from le_sup_right) (b x v)⟩

theorem fixedSectionsOp_block :
    ∃ V : Submodule ℂ E₀, FiniteDimensional ℂ V ∧
      ∀ (x : ℝ) (v : E₀), fixedSectionsOp F C hC x π hπ dg f v ∈ V ∧
        (fixedSectionsOp F C hC x π hπ dg f).adjoint v ∈ V :=
  combine_images (fun x => fixedSectionsOp F C hC x π hπ dg f)
    (fun x => fixedSectionsOp F C hC x π hπ dg (C.adjointTest (reductive_ambient F) f))
    (adjoint_fixedSectionsOp F C hC π hπ dg f)
    (fixedSectionsOp_image F C hC π hπ dg f)
    (fixedSectionsOp_image F C hC π hπ dg (C.adjointTest (reductive_ambient F) f))

end SplitDual.Upper
end Langlands.TraceFormula.Ordinary.OutsideRatios
