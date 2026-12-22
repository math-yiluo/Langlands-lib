import Langlands.TraceFormula.Ordinary.OutsideCommutativity
import Langlands.TraceFormula.Ordinary.DiscreteAt

/-! # Spherical labels at a prescribed hyperspecial level -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.Stabilization.Spectral
open Langlands.Shimura Langlands.Shimura.LevelHecke

namespace Langlands.TraceFormula.Ordinary

universe w

variable {F : Type} [Field F] [NumberField F]

section

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (L : AdelicLevels F G) (V : Finset (Langlands.Global.FinitePlace F))

namespace OutsideAlgebra

open Langlands.AlgebraicGeometry.PointTopology Langlands.Hecke GaloisPointComparison

local instance completionValuativeRel (p : Langlands.Global.FinitePlace F) :
    ValuativeRel (FiniteCompletion F p) := FiniteCompletion.valuativeRel p

local instance completionLocalField (p : Langlands.Global.FinitePlace F) :
    IsNonarchimedeanLocalField (FiniteCompletion F p) := FiniteCompletion.isNonarchimedeanLocalField p

/-- The hyperspecial condition on coefficient points gives commutativity at the
specified level, including places inside any exceptional set for a spreading. -/
theorem of_hyperspecial [LocallyOfFiniteType G.X.hom]
    (h : ∀ p ∉ V, Descent.IsHyperspecial (G := G) p (L.L p).toSubgroup) : SphericalOff L V := by
  intro p hp a b
  obtain ⟨M, hM, he⟩ := h p hp
  let Gp := baseChanged F (FiniteCompletion F p) G
  have hr : IsConnectedReductive Gp := isConnectedReductive_of_isReductive_model M hM
  have hloc := hyperspecialCornerCommutativity (FiniteCompletion F p) Gp hr M
    (hM.isConnectedReductive_algebraMap 𝓀[FiniteCompletion F p])
  have : IsAffineHom Gp.X.hom := hr.isAffineHom
  have : IsAffine Gp.X.left := isAffine_of_isAffineHom Gp.X.hom
  have : Smooth Gp.X.hom := hr.smooth
  let : TopologicalSpace (rationalPoints Gp) := rationalPointTopology (FiniteCompletion F p) Gp.X
  have : IsTopologicalGroup (rationalPoints Gp) := rationalPoint_isTopologicalGroup (FiniteCompletion F p) Gp
  let : MeasurableSpace (rationalPoints Gp) := borel (rationalPoints Gp)
  have : BorelSpace (rationalPoints Gp) := ⟨rfl⟩
  obtain ⟨d, hdval⟩ : ∃ d : rationalPoints Gp ≃ₜ* PlaceGroupPoints F G (.inr p),
      ∀ x, d x = baseChangeCoeffEquiv F (FiniteCompletion F p) G x :=
    ⟨baseChangeCoeffContinuousMulEquiv F (FiniteCompletion F p) G, fun _ => rfl⟩
  have hd (x) : d x ∈ L.L p ↔ x ∈ M.integralPoints := by
    change d x ∈ (L.L p).toSubgroup ↔ _
    rw [← he]
    refine (IntegralModel.mem_coefficientIntegralPoints_iff F (FiniteCompletion F p) M
      (d x)).trans ?_
    rw [hdval, MulEquiv.symm_apply_apply]
  have hc := IntegralFamilyCorner.corner_mul_comm_of_comap d Measure.haar (L.L p)
    (L.compact p) M.integralPoints hd hloc
  apply LevelCorner.toCorner_injective Measure.haar (L.L p) (L.compact p)
  have hm := LevelCorner.toCorner_mul Measure.haar (L.L p) (L.compact p)
  exact (hm a b).trans ((hc _ _).trans (hm b a).symm)

end OutsideAlgebra

variable [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (D : DiscreteData.{w} F G) (t : ℝ)

/-- The label criterion on the actual support uses only a fixed vector. -/
theorem DiscreteData.label_iff_fixed (hc : OutsideAlgebra.SphericalOff L V)
    {π : UnitaryClass.{0,0} (normOneSubgroup F G)} (hπ : π ∈ D.family.support (D.atRadius t)) :
    (∃! i : D.LabelFibre L V t, π ∈ D.labelled L V i.val) ↔
      π.OutsideFixed D.induction.hG L V := by
  constructor
  · rintro ⟨i, hi, -⟩
    obtain ⟨x, hx, hn, hk, -⟩ := hi.2.1
    exact ⟨x, hx, hn, hk⟩
  · intro hf
    obtain ⟨ν, hν, -⟩ := hπ.1
    obtain ⟨χ, hχ⟩ := π.exists_heckeLabel D.induction.hG L V ν hν hf
      (OutsideAlgebra.commutative L V hc)
    obtain ⟨i, hi⟩ := D.mem_slices L V t hπ ⟨(ν, χ), rfl⟩ hχ
    exact ⟨i, hi, fun _ hj => (D.slices L V t).unique hj hi⟩

end

namespace DiscreteSystem.Level

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  componentAffineHom

variable {G : GlobalKGroup F} {D : DiscreteSystem.{w} G} (L : D.Level)

/-- The labels of radius `t` in one component of the global family. -/
abbrev ComponentLabels (t : ℝ) (i : G.Index) :=
  (D.component i).data.LabelFibre (L.levels i) L.finite t

theorem sphericalOff (i : G.Index) : OutsideAlgebra.SphericalOff (L.levels i) L.finite :=
  OutsideAlgebra.of_hyperspecial _ _ (L.hyperspecial i)

theorem label_iff_fixed {t : ℝ} (π : D.Support t) :
    (∃! s : L.ComponentLabels t π.1, π.2.val ∈
      (D.component π.1).data.labelled (L.levels π.1) L.finite s.val) ↔
      π.2.val.OutsideFixed (D.component π.1).data.induction.hG (L.levels π.1) L.finite :=
  (D.component π.1).data.label_iff_fixed _ _ t (L.sphericalOff π.1) π.2.property.1

end DiscreteSystem.Level

end Langlands.TraceFormula.Ordinary
