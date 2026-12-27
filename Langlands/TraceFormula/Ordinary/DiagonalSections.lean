import Langlands.TraceFormula.Ordinary.LevelCoefficients
import Langlands.TraceFormula.Ordinary.FixedCompression
import Langlands.TraceFormula.Ordinary.ChamberExpansion

/-! # The ordinary branch of the induced section comparison -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3200000

open Langlands.GMFamily Filter MeasureTheory Langlands.QuotientIntegration
open scoped Classical InnerProductSpace Topology

namespace Langlands.TraceFormula.Ordinary

open OutsideSplitting OutsideRatios ChamberSplitting

namespace ChamberSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} {d : Family a}

theorem parabolics_central (R : Finset E) : parabolics R (centralSpace R) = {∅} := by
  obtain ⟨x, hx⟩ := exists_regular_point R (centralSpace R)
  have he : ∀ y ∈ centralSpace R, posSet R y = ∅ := by
    intro y hy
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro α hα
    obtain ⟨hα, hp⟩ := mem_posSet_iff.mp hα
    exact (ne_of_gt hp) (mem_centralSpace_iff.mp hy α hα)
  ext P
  rw [Finset.mem_singleton, mem_parabolics_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact he y hy.1
  · rintro rfl
    exact ⟨x, hx, by rw [he x hx.1]⟩

theorem inducedValue_central (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hd : IsFamily R a d) {Q : Finset E} (hQ : Q ∈ parabolics R a) :
    inducedValue R a d (centralSpace R) = d Q 0 := by
  let Z := centralSpace R
  have ho : pure (0 : Z) ≤ approach R Z := by
    apply pure_le_nhdsWithin
    intro α hα hn
    exact (hn (restrictedRoot_eq_zero_iff.mpr (root_mem_orthogonal_centralSpace hα))).elim
  have hc := (induced_limit hR ha hd (centralSpace_mem_leviSpaces hR ha)).mono_left ho
  have he := tendsto_nhds_unique hc (tendsto_pure_nhds _ 0)
  have hm : ∅ ∈ parabolics R Z := by rw [parabolics_central]; simp
  have ht : theta Z (∅ : Finset E) 0 = 1 := by
    have : IsEmpty ↥(simpleRoots Z (∅ : Finset E)) := by
      rw [show simpleRoots Z (∅ : Finset E) = ∅ from by simp [simpleRoots, restrictedRoots]]
      exact ⟨fun j => Finset.notMem_empty _ j.property⟩
    exact thetaOf_isEmpty Z _ 0
  rw [he, cM, parabolics_central, Finset.sum_singleton, map_zero, ht,
    inducedFamily_eq_of_extension hR (centralSpace_le_of_isLeviSpace ha) hd hm hQ
      (Finset.empty_subset _) _, ← coe_extendParamL, map_zero, inv_one, mul_one]

end ChamberSplitting

namespace LeviInputs.Level.SectionFamily

open CentralFibre

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel CentralDatum.invariant

universe v w r

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {M N : S.Levi}
  {A : SectionFamily.{v,w} C N} (T : A.ChamberFactorization D)
  (W : L.SpectralOperators.{0,r})

/-- Compatible global central quotient with the outside volume fixed by the local quotient. -/
def LevelMeasures (C : GlobalLabels.{w} P t) (N : S.Levi) : Prop :=
  ∃ (_ : MeasurableSpace (LeftQuotient (kernel (B.group N).A.Z)))
      (ν : Measure (LeftQuotient (kernel (B.group N).A.Z))),
    IsCompatible (kernel (B.group N).A.Z) (C.component N).dg (B.group N).A.dz ν ∧
    CentralDatum.Level.AtLevel (W.measures N) ν

namespace ChamberFactorization

variable (h : M ≤ N) (σ : C.Spherical M) (η : L.RelativeTwists h)

local notation "π₀" => P.branch h (C.inside M σ) η

/-- Identification of the ordinary branch at the group level, together with
normalization on a single chamber at zero. -/
structure DiagonalModel where
  fixed : A.FixedModel M h σ.val η (W.ordinaryOp N π₀)
  localizes : CentralDatum.Level.Localizes π₀ (A.selected M h σ.val η).ρ fixed.embed
  origin : ∃ Q ∈ parabolics (subsystem D.R (D.a N)) (D.a M), ∀ v,
    T.normalized M h σ η Q 0 (fixed.embed v) = fixed.embed v

variable {T W h σ η}

theorem DiagonalModel.weight (I : T.DiagonalModel W h σ η)
    (hr : ∀ z y, IsFamily (subsystem D.R (D.a N)) (D.a M)
      ((T.normalized M h σ η).matrix z y)) (v : (W.ordinaryOp N π₀).space) :
    T.localWeights M h h le_rfl σ η (I.fixed.embed v) = I.fixed.embed v := by
  obtain ⟨hR, ha, hz⟩ := subsystem_geometry D.roots (D.levi M) (D.above h)
  obtain ⟨Q, hQ, hi⟩ := I.origin
  apply ext_inner_left ℂ
  intro z
  have hm := centralSpace_mem_leviSpaces hR ha
  rw [hz] at hm
  have hc := inducedValue_central hR ha (hr z (I.fixed.embed v)) hQ
  rw [hz] at hc
  exact ((T.normalized M h σ η).inner_induced hR ha hr hm z (I.fixed.embed v)).trans
    (hc.trans (congrArg (fun x => ⟪z, x⟫_ℂ) (hi v)))

theorem DiagonalModel.action (I : T.DiagonalModel W h σ η) (hd : LevelMeasures W C N)
    (f : L.Tests N) (u v : (W.ordinaryOp N π₀).space) :
    ⟪I.fixed.embed u, (A.system.atLevel M h σ.val η).action f (I.fixed.embed v)⟫_ℂ =
      ⟪u, (W.ordinaryOp N π₀).action f v⟫_ℂ := by
  obtain ⟨inst, ν, hq, hm⟩ := hd
  have hi := fun k v => (I.fixed.range (I.fixed.embed v)).mp ⟨v, rfl⟩ k
  exact I.localizes.inner_lift (W.measures N) ν hi hm (C.component N).dg hq
    (A.selected M h σ.val η).continuous (A.selected_central M h σ.val η) f u v

theorem diagonal (hd : LevelMeasures W C N) {H : D.HeightPairing} (X : D.FullAxes H W)
    (h : M ≤ N) (σ : C.Spherical M) (f : L.Tests N)
    (hI : ∀ᵐ η ∂P.axis h, Nonempty (T.DiagonalModel W h σ η)) :
    ∀ᵐ η ∂P.axis h, (A.intertwining T.localWeights M h).BranchCompression X h le_rfl σ f η := by
  filter_upwards [T.regular M h σ, hI] with η hr hη
  obtain ⟨I⟩ := hη
  unfold IntertwiningData.BranchCompression
  dsimp only
  rw [dite_eq_left rfl, D.join_self_right h η 1]
  apply I.fixed.compresses f (T.localWeights M h h le_rfl σ η) 1
  · intro u v
    exact (congrArg (fun x => ⟪I.fixed.embed u, x⟫_ℂ) (I.weight hr.2.1 v)).trans
      (I.fixed.embed.inner_map_map u v)
  · intro u v
    rw [one_mul, I.action hd]

end ChamberFactorization
end LeviInputs.Level.SectionFamily
end Langlands.TraceFormula.Ordinary
