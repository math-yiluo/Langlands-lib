import Langlands.TraceFormula.Local.ConstantTerm.RationalDescent
import Langlands.TraceFormula.Local.ConstantTerm.ParabolicProof
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicJacobian
import Langlands.Endoscopy.SimultaneousTransfer.LeviJacobian
import Langlands.Endoscopy.SimultaneousTransfer.LeviDiscriminant
import Langlands.Endoscopy.SimultaneousTransfer.LeviSeparation
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.Endoscopy.SimultaneousTransfer.WeightedIntegrable
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicOrbit

/-! # Normalized constant terms on the full rational orbital quotients -/

noncomputable section

open MeasureTheory Topology
open scoped NNReal ENNReal Pointwise

namespace Langlands.TraceFormula.Local.ConstantTerm

open Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.HarmonicAnalysis

universe u v w z

namespace LeviChart

variable {G : Type u} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] {X : Type v} [TopologicalSpace X]
  {M : Type w} [Group M] [TopologicalSpace M]
  {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
  (D : ParabolicChart B C)

theorem stable_of_parabolic (y : Y) (g : G) : B.ad (D.j y) g ∈ D.U ↔ g ∈ D.U := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (D.adU y).surjective ⟨_, h⟩
    have he : u.val = g := (B.ad (D.j y)).injective (by rw [← D.restrict, hu])
    exact he ▸ u.property
  · intro h
    exact D.restrict y ⟨g, h⟩ ▸ (D.adU y ⟨g, h⟩).property

theorem normal_of_parabolic (m : M) (u : G) (hu : u ∈ D.U) :
    D.i m * u * (D.i m)⁻¹ ∈ D.U := by
  obtain ⟨y⟩ := C.nonempty
  obtain ⟨v, rfl⟩ := (B.ad (D.j y)).surjective u
  have h := (stable_of_parabolic D (C.left m y) v).2 ((stable_of_parabolic D y v).1 hu)
  rwa [D.left, B.ad_left, MulEquiv.trans_apply, MulAut.conj_apply] at h

theorem embedding_of_parabolic :
    IsClosedEmbedding (fun q : M × D.U => D.i q.1 * q.2.val) := by
  obtain ⟨y⟩ := C.nonempty
  let e := (C.chartHomeomorph D.levi y).prodCongr (D.adU y).symm.toHomeomorph
  let b := B.chartHomeomorph D.ambient (D.j y)
  have he : (fun q : M × D.U => D.i q.1 * q.2.val) =
      b.symm ∘ (fun q : Y × D.U => B.right (D.j q.1) q.2.val) ∘ e := by
    funext q
    apply b.injective
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
    change B.left (D.i q.1 * q.2.val) (D.j y) =
      B.right (D.j (C.left q.1 y)) ((D.adU y).symm q.2).val
    rw [D.left, B.commute, B.mul_left, B.right_eq_left_ad, ← D.restrict,
      ContinuousMulEquiv.apply_symm_apply]
  rw [he]
  exact b.symm.isClosedEmbedding.comp (D.product.comp e.isClosedEmbedding)

variable [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G]
  [MeasurableSpace M] [BorelSpace M]
  {dg : Measure G} [dg.IsHaarMeasure] {dm : Measure M} (hi : D.Iwasawa dg dm)

include hi in
theorem factor_of_parabolic (g : G) :
    ∃ m : M, ∃ u ∈ D.U, ∃ k ∈ D.K, g = D.i m * u * k := by
  let S := Set.range (fun q : M × D.U => D.i q.1 * q.2.val) * (D.K : Set G)
  have hc : IsClosed S := (embedding_of_parabolic D).isClosed_range.mul_right_of_isCompact D.compact
  let f := fun q : M × (D.U × D.K) => D.i q.1 * D.uk q.2
  have hr (q) : f q ∈ S :=
    ⟨_, ⟨(q.1, q.2.1), rfl⟩, _, q.2.2.property, mul_assoc _ _ _⟩
  have hg : g ∈ S := by
    by_contra hn
    have hp := hc.isOpen_compl.measure_ne_zero dg ⟨g, hn⟩
    have hf : Continuous f := by unfold f ParabolicChart.uk; fun_prop
    let : BorelSpace D.U := inferInstanceAs (BorelSpace (D.U : Set G))
    let : BorelSpace D.K := inferInstanceAs (BorelSpace (D.K : Set G))
    let : SecondCountableTopology D.U := inferInstanceAs (SecondCountableTopology (D.U : Set G))
    let : SecondCountableTopology D.K := inferInstanceAs (SecondCountableTopology (D.K : Set G))
    apply hp
    rw [show dg = (dm.prod (D.du.prod D.dk)).map f from hi,
      Measure.map_apply hf.measurable hc.isOpen_compl.measurableSet]
    have he : f ⁻¹' Sᶜ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q h => h (hr q)
    rw [he, measure_empty]
  obtain ⟨_, ⟨⟨m, u⟩, rfl⟩, k, hk, he⟩ := hg
  exact ⟨m, u.val, u.property, k, hk, he.symm⟩

/-- Recover a twisted Levi chart from parabolic coordinates satisfying Iwasawa integration.
The two subgroup coordinates are unchanged, so the original Haar measures still apply. -/
abbrev ofParabolic (hi : D.Iwasawa dg dm) : LeviChart B C where
  i := D.i
  U := D.U
  K := D.K
  closed := D.closed
  compact := D.compact
  normal := normal_of_parabolic D
  levi := embedding_of_parabolic D
  factor := factor_of_parabolic D hi
  ambient := D.ambient
  leviTopological := D.levi
  j := D.j
  left := D.left
  right := D.right
  product := D.product
  stable := stable_of_parabolic D

theorem ofParabolic_adU : (ofParabolic D hi).adU = D.adU := by
  funext y
  apply ContinuousMulEquiv.ext
  intro u
  exact Subtype.ext (D.restrict y u).symm

variable [T2Space G] [LocallyCompactSpace G]

theorem ofParabolic_modulus (y : Y) : (ofParabolic D hi).modulus y = D.root y ^ 2 := by
  let : LocallyCompactSpace D.U := D.closed.locallyCompactSpace
  let : BorelSpace D.U := inferInstanceAs (BorelSpace (D.U : Set G))
  let : SecondCountableTopology D.U := inferInstanceAs (SecondCountableTopology (D.U : Set G))
  unfold modulus
  rw [ofParabolic_adU]
  change mulEquivHaarChar (D.adU y) = _
  apply ParabolicChart.scale_unique D.du
  rw [ENNReal.coe_pow, ← D.modulus]
  have hc : (mulEquivHaarChar (D.adU y) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (mulEquivHaarChar_pos (D.adU y)).ne'
  have hs := mulEquivHaarChar_smul_map D.du (D.adU y)
  conv_lhs => arg 2; rw [← hs]
  rw [ENNReal.smul_def, smul_smul, ENNReal.inv_mul_cancel hc ENNReal.coe_ne_top, one_smul]

theorem ofParabolic_local : IsLocallyConstant (ofParabolic D hi).modulus := by
  rw [funext (ofParabolic_modulus D hi)]
  exact D.smooth.comp (fun a => a ^ 2)

theorem ofParabolic_eq :
    (ofParabolic D hi).parabolicChart (ofParabolic_local D hi) D.du D.dk = D := by
  have ha := ofParabolic_adU D hi
  have hr : (fun y => NNReal.sqrt ((ofParabolic D hi).modulus y)) = D.root :=
    funext fun y => by rw [ofParabolic_modulus, NNReal.sqrt_sq]
  cases D
  simp only [parabolicChart]
  simp only [ha, hr]

omit [T2Space G] [LocallyCompactSpace G] in
theorem ofParabolic_measure : (ofParabolic D hi).IsIwasawaMeasure dg dm (D.du.prod D.dk) := by
  unfold IwasawaChart.IsIwasawaMeasure IwasawaChart.iwasawaMap
  simp only [mul_assoc]
  exact hi

end LeviChart

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj PointInstances

section Rational
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
  [LocallyOfFiniteType M.X.hom] {α : G ≅ G} {β : M ≅ M}
  (L : LeviCoordinates α β)
  {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure] {dm : Measure (rationalPoints M)}

/-- The Iwasawa identity realizes the rational coordinates, including their Lie modulus. -/
theorem realizes_of_iwasawa (hi : L.chart.Iwasawa dg dm) :
    Realizes L (LeviChart.ofParabolic L.chart hi) dg dm := by
  refine ⟨funext fun y => ?_, LeviChart.ofParabolic_local L.chart hi, L.chart.du,
    L.chart.haarU, L.chart.dk, L.chart.haarK, LeviChart.ofParabolic_eq L.chart hi,
    LeviChart.ofParabolic_measure L.chart hi⟩
  exact (LeviChart.ofParabolic_modulus L.chart hi y).trans ((leviJacobian G M α β L).1 y)

omit [CharZero F] in
/-- Every realization computes the same normalized test integral. -/
theorem Realizes.constant [dm.IsHaarMeasure]
    {P : LeviChart (rationalTwist α) (rationalTwist β)} (h : Realizes L P dg dm)
    (ω : rationalPoints G →* ℂˣ) (f : SchwartzBruhat (rationalPoints G)) (y : rationalPoints M) :
    L.chart.constant ω f y = P.constantTerm dg dm ω f y := by
  obtain ⟨_, hδ, du, hu, dk, hk, hc, hi⟩ := h
  rw [← hc]
  exact (constantTermParabolic P hδ dg dm du dk hi).2 ω f y

end Rational

/-- The normalized constant term descends simultaneously for all compatible coordinates. -/
theorem rationalDescent : RationalDescentStatement.{u} := by
  intro F _ _ _ _ _ G M _ _ _ _ _ _ α β L D R r
  have h := D.convergence semisimpleOrbitProper weightedIntegrable
  have k := R.convergence semisimpleOrbitProper weightedIntegrable
  obtain ⟨T, ⟨he, _⟩, _⟩ := r.descent h k leviJacobian leviDiscriminant parabolicOrbit
    parabolicTest leviSeparation
  refine ⟨h, k, T, ?_, ?_⟩
  · intro L' _ hj r'
    -- The regularity test and the ambient point both depend on the twisted inclusion.
    have eval (p : L'.regular) (x : (D.tests h).Q) :
        (R.tests k).eval p.val (T x) = (D.tests h).eval (L'.ambient p) x := by
      have hp : p.val ∈ L.regular := by
        change Nonempty (RegularModel α (L.chart.j p.val.val))
        rw [← hj]
        exact p.property
      have heq : L.ambient ⟨p.val, hp⟩ = L'.ambient p :=
        Subtype.ext (congrFun hj.symm p.val.val)
      rw [← heq]
      exact he ⟨p.val, hp⟩ x
    refine ⟨⟨_, realizes_of_iwasawa L' r'.iwasawa⟩, eval, ?_⟩
    intro P hP f
    let g := L'.chart.constantTest D.ω D.continuous f
    refine ⟨g, hP.constant L' D.ω f, ?_⟩
    apply SourceRestriction.eq_of_eval (L := L') k leviSeparation
    intro p
    rw [eval]
    exact (r'.evaluation h k leviJacobian leviDiscriminant parabolicOrbit p f g
      (fun _ => rfl)).symm
  · intro T' hT'
    apply LinearMap.ext
    intro x
    apply SourceRestriction.eq_of_eval (L := L) k leviSeparation
    intro p
    rw [(hT' L rfl rfl r).2.1 p, he]

end Langlands.TraceFormula.Local.ConstantTerm
