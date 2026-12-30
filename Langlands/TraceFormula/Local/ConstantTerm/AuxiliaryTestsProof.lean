import Langlands.TraceFormula.Local.ConstantTerm.AuxiliaryTests
import Langlands.TraceFormula.Local.ConstantTerm.AuxiliaryProof
import Langlands.TraceFormula.Local.ConstantTerm.AuxiliarySmoothProof
import Langlands.TraceFormula.Local.ConstantTerm.RationalDescentProof
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryTest
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryAction

/-! # Local constancy and rational realization of the auxiliary constant term -/

noncomputable section

open MeasureTheory Topology Filter CategoryTheory AlgebraicGeometry
open scoped NNReal

namespace Langlands.TraceFormula.Local.ConstantTerm

open Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.HarmonicAnalysis

universe u v w z

/-- A compact bound on the projected support gives local constancy of the auxiliary
constant term whenever the downstairs modulus and the input are locally constant. -/
theorem auxiliaryLocallyConstant : AuxiliaryLocallyConstantStatement.{u,v,w,z} := by
  intro G _ _ _ _ _ _ _ _ X _ _ M _ _ _ _ _ _ _ _ Y _ _ B C P G₁ _ _ _ X₁ _ M₁ _ _ _ Y₁ _ _
    B₁ C₁ Z _ A dg _ dm _ ω _ hδ f hf hs
  obtain ⟨S, hS, hfs⟩ := hs
  obtain ⟨_, U₀, _, hU, hb⟩ := P.compact_bounds hS
  let W := U₀ ×ˢ (Set.univ : Set P.K)
  have hW : IsCompact W := hU.prod isCompact_univ
  let F := fun y (q : P.U × P.K) => f (A.act q.2.val (B₁.right (A.j y) (A.σ q.1)))
  have hF : IsLocallyConstant (Function.uncurry F) := hf.comp_continuous A.continuous_argument
  have hz (y q) (hq : q ∉ W) : F y q = 0 := by
    by_contra hn
    apply hq
    have h := hfs _ hn
    rw [A.project_argument] at h
    exact ⟨(hb _ _ _ h).2, Set.mem_univ _⟩
  have hloc : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_eventually_eq F).mpr
    intro y
    have he : ∀ᶠ y' in 𝓝 y, ∀ q ∈ W, F y' q = F y q := by
      apply hW.eventually_forall_of_forall_eventually
      intro q _
      have h₀ : IsLocallyConstant fun p : Y₁ × (P.U × P.K) => F y p.2 :=
        hF.comp_continuous (continuous_const.prodMk continuous_snd)
      filter_upwards [hF.eventually_eq (y, q), h₀.eventually_eq (y, q)] with p hp hp'
      exact hp.trans hp'.symm
    filter_upwards [he] with y' hy'
    funext q
    by_cases hq : q ∈ W
    · exact hy' q hq
    · exact (hz y' q hq).trans (hz y q hq).symm
  exact (hδ.comp_continuous A.continuousY).comp₂ hloc
    (fun d g => (NNReal.sqrt d : ℂ) * ∫ q, (ω q.2.val : ℂ) * g q ∂P.radicalMeasure dg dm)

open scoped CategoryTheory.MonObj PointInstances

section Rational

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {H J M N : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine M.X.left] [IsAffine N.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType N.X.hom]
  {θ : H ≅ H} {φ : J ≅ J} {σ : M ≅ M} {ψ : N ≅ N}
  {E : Auxiliary θ φ} {B : Auxiliary σ ψ} (L : AuxiliaryLevi E B) (S : Stable E) (T : Stable B)
  (hi : L.down.chart.Iwasawa S.dg T.dg)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType H.X.hom]
  [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType N.X.hom] in
private theorem centerSurj :
    Function.Surjective (rationalPoints.map (CommGroupScheme.groupHom L.center.hom)) := by
  intro a
  refine ⟨rationalPoints.map (CommGroupScheme.groupHom L.center.inv) a, ?_⟩
  simp only [rationalPoints.map_apply, Category.assoc]
  change a ≫ (CommGroupScheme.groupHom (L.center.inv ≫ L.center.hom)).hom.hom = a
  rw [L.center.inv_hom_id]
  exact Category.comp_id _

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType H.X.hom]
  [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType N.X.hom] in
private theorem centerKernel (g : rationalPoints J) : E.project g = 1 ↔
    ∃ a, L.up.chart.i (B.includeCenter a) = g := by
  rw [← MonoidHom.mem_ker, E.project_ker]
  simp only [L.chart_i_includeCenter]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨a, rfl⟩ := centerSurj L c
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, rfl⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine M.X.left] [IsAffine N.X.left] [LocallyOfFiniteType M.X.hom]
  [LocallyOfFiniteType N.X.hom] in
private theorem centerFibers (B : Auxiliary σ ψ) (y y' : rationalPoints N) :
    B.project y = B.project y' ↔ ∃ a, B.includeCenter a * y = y' := by
  constructor
  · intro h
    have hk : y' * y⁻¹ ∈ B.project.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    rw [B.project_ker] at hk
    obtain ⟨a, ha⟩ := hk
    exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩
  · rintro ⟨a, rfl⟩
    have hk : B.includeCenter a ∈ B.project.ker := by rw [B.project_ker]; exact ⟨a, rfl⟩
    rw [map_mul, MonoidHom.mem_ker.mp hk, one_mul]

/-- The auxiliary chart of compatible rational Levi coordinates with the given
Iwasawa identity. The central group comes from the Levi extension. -/
def rationalAuxiliaryChart :
    AuxiliaryChart (LeviChart.ofParabolic L.down.chart hi) (rationalTwist φ) (rationalTwist ψ)
      (rationalPoints B.C.toGrp) where
  ambient := L.up.chart.ambient
  π := ⟨E.project, E.continuous_project⟩
  surjective := S.action.surjective
  openMap := S.action.openMap
  i := L.up.chart.i
  c := B.includeCenter
  central a g := by
    rw [L.chart_i_includeCenter]
    exact (Subgroup.mem_center_iff.mp (E.central.map_mem_center _) g).symm
  kernel := centerKernel L
  conjCenter a x := by rw [L.chart_i_includeCenter, E.conj_includeCenter]
  j := L.up.chart.j
  continuousJ := L.up.chart.continuous_j
  left := L.up.chart.left
  right := L.up.chart.right
  πX := E.project
  πY := B.project
  continuousX := E.continuous_project
  continuousY := B.continuous_project
  projectLeft := map_mul E.project
  projectRight := E.project_right
  projectJ := L.project
  surjectiveY := T.action.surjective
  openY := T.action.openMap
  fiberY := centerFibers B
  σ := {
    toFun := fun u => (L.radical u).val
    map_one' := by simp
    map_mul' := by intro u v; simp
    continuous_toFun := continuous_subtype_val.comp L.radical.continuous }
  lift := L.sectionU

set_option maxHeartbeats 800000 in
/-- For each continuous ambient character, the auxiliary integral gives a unique
complex-linear map on the prescribed central-character tests. -/
theorem rationalAuxiliaryMap (hχ : L.SameCharacter S T)
    (ω : rationalPoints H →* ℂˣ) (hω : Continuous ω) :
    ∃! D : E.testSpace S.χ →ₗ[ℂ] B.testSpace T.χ, ∀ f y,
      (D f).val y = (rationalAuxiliaryChart L S T hi).constantTerm S.dg T.dg ω f.val y := by
  let P := LeviChart.ofParabolic L.down.chart hi
  let A := rationalAuxiliaryChart L S T hi
  have hc (f : E.testSpace S.χ) := auxiliaryCompact P A S.dg T.dg ω hω f.val
    f.property.1.continuous f.property.2.2
  have hmem (f : E.testSpace S.χ) : A.constantTerm S.dg T.dg ω f.val ∈ B.testSpace T.χ := by
    refine ⟨auxiliaryLocallyConstant P A S.dg T.dg ω hω (LeviChart.ofParabolic_local _ hi)
      f.val f.property.1 f.property.2.2, ?_, ?_⟩
    · apply auxiliaryCentral P A S.dg T.dg ω T.χ f.val
      intro a x
      change f.val (L.up.chart.i (B.includeCenter a) * x) = _
      rw [L.chart_i_includeCenter, f.property.2.1, show T.χ = _ from hχ]
      rfl
    · obtain ⟨Ω, hΩ, h⟩ := (hc f).2.2
      refine ⟨A.πY '' Ω, hΩ.image A.continuousY, ?_⟩
      intro y hy
      obtain ⟨a, ha⟩ := h y hy
      exact ⟨_, ha, ((A.fiberY _ _).mpr ⟨a, rfl⟩).symm⟩
  let D : E.testSpace S.χ →ₗ[ℂ] B.testSpace T.χ := {
    toFun := fun f => ⟨_, hmem f⟩
    map_add' := by
      intro f g
      ext y
      change A.constantTerm S.dg T.dg ω (f + g).val y =
        A.constantTerm S.dg T.dg ω f.val y + A.constantTerm S.dg T.dg ω g.val y
      simp only [AuxiliaryChart.constantTerm, Submodule.coe_add, Pi.add_apply, mul_add]
      rw [integral_add ((hc f).1 y) ((hc g).1 y), mul_add]
    map_smul' := by
      intro c f
      ext y
      change A.constantTerm S.dg T.dg ω (c • f).val y = c * A.constantTerm S.dg T.dg ω f.val y
      have he (k : P.K) (x : ℂ) : (ω k.val : ℂ) * (c * x) = c * ((ω k.val : ℂ) * x) :=
        mul_left_comm _ _ _
      simp only [AuxiliaryChart.constantTerm, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, he,
        integral_const_mul]
      exact mul_left_comm _ _ _ }
  refine ⟨D, fun _ _ => rfl, ?_⟩
  intro D' hD'
  ext f y
  exact hD' f y

end Rational

/-- Realize the rational charts with the original Haar factors and compare the
constant term at the trivial ambient character with `AuxiliaryLevi.constant`. -/
theorem auxiliaryRational : AuxiliaryRationalStatement.{u} := by
  intro F _ _ _ _ _ H J M N _ _ _ _ _ _ _ _ θ φ σ ψ E B L S T hχ hi
  let P := LeviChart.ofParabolic L.down.chart hi
  let A := rationalAuxiliaryChart L S T hi
  have h := LeviChart.ofParabolic_local L.down.chart hi
  have hc := LeviChart.ofParabolic_eq L.down.chart hi
  have hm := LeviChart.ofParabolic_measure L.down.chart hi
  refine ⟨P, A, h, L.down.chart.du, L.down.chart.haarU, L.down.chart.dk, L.down.chart.haarK,
    hc, hm, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
    rationalAuxiliaryMap L S T hi hχ, ?_⟩
  exact auxiliaryComparison H J M N θ φ σ ψ E B L S P A h L.down.chart.du L.down.chart.dk
    hc (fun _ => rfl) rfl (fun _ => rfl) (fun _ _ => rfl) S.dg T.dg hm

/-- Regularity of auxiliary constant terms and their realization on rational tests. -/
theorem auxiliaryTests : AuxiliaryTestsStatement.{u,v,w,z} :=
  ⟨auxiliaryLocallyConstant, auxiliarySmooth, auxiliaryRational⟩

end Langlands.TraceFormula.Local.ConstantTerm
