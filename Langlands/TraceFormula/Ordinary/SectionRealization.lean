import Langlands.TraceFormula.Ordinary.SectionSpectrum

/-! # Matching relative chamber families to selected global sections -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 3500000

open Langlands.GMFamily Filter MeasureTheory Langlands.Global
open scoped Classical InnerProductSpace Topology CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily

open OutsideSplitting OutsideRatios ChamberSplitting

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel CentralDatum.invariant

universe v w r

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {M K N : S.Levi}
  {A : SectionFamily.{v,w} C N} {H : D.HeightPairing}

namespace ChamberFactorization.InStages

variable {T : A.ChamberFactorization D} {W : L.SpectralOperators.{0,r}}
  {hd : IsClosed (CentralFibre.domain (B.group N).A.Z : Set (AdelicGroupPoints F (B.group N).G))}
  {i : M ≤ K} {k : K ≤ N} {σ : C.Spherical M} {ω : L.RelativeTwists (i.trans k)}
  {U : LocalChambers.{w,r} D K N (W.measures N)} (I : T.InStages hd i k σ ω U)

include I in
theorem compresses (hm : LevelMeasures W C N)
    (hr : ∀ z y, IsFamily (subsystem D.R (D.a N)) (D.a M)
      ((T.normalized M (i.trans k) σ ω).matrix z y)) (c : ℂ) (f : L.Tests N) :
    (A.system.atLevel M (i.trans k) σ.val ω).Compresses f
      (T.localWeights M (i.trans k) i k σ ω) (U.op c) c := by
  apply (I.fixed c).compresses f _ _ (T.fixed_weight i k σ ω (I.fixed c) hr (I.weight c))
  intro u v
  change U.E at u v
  obtain ⟨inst, ν, hq, hν⟩ := hm
  let _ := (W.measures N).quot
  have hi := fun a v => ((I.fixed c).range ((I.fixed c).embed v)).mp ⟨v, rfl⟩ a
  have he := (I.localizes c).inner_lift (W.measures N) ν hi hν (C.component N).dg hq
    (A.selected M (i.trans k) σ.val ω).continuous (A.selected_central M (i.trans k) σ.val ω) f u v
  change ⟪u, c • U.act.integrated U.norm (W.measures N) f v⟫_ℂ = _
  rw [inner_smul_right, U.act.inner_integrated]
  exact congrArg (c * ·) he.symm

end ChamberFactorization.InStages

namespace ParabolicFactorization

variable (T : A.ParabolicFactorization D) (J : D.LocalSpectrum.{w,r} H)

/-- Realization on the relative axes, before choosing an ambient height
extension or integrating the unweighted chamber families. -/
structure LocalRealization : Prop where
  closed : IsClosed (CentralFibre.domain (B.group N).A.Z : Set (AdelicGroupPoints F (B.group N).G))
  intertwiners : ∀ M (h : M ≤ N) (σ : C.Spherical M), ∀ᵐ ω ∂P.axis h, T.Realized h σ ω
  constituents : ∀ M (h : M ≤ N) (σ : C.Spherical M), ∀ᵐ ω ∂P.axis h,
    Nonempty ((A.onFixed h σ ω closed).Constituents (P.constituents h (C.inside M σ) ω))
  stages : ∀ M K (i : M ≤ K) (k : K < N) (σ : C.Spherical M),
    ∀ᵐ ξ ∂P.axis i, ∀ᵐ ψ ∂P.axis k.le,
      T.chambers.InStages closed i k.le σ (D.join i k.le (ξ, ψ))
        (J.chambers N K k (P.branch i (C.inside M σ) ξ) ψ)

namespace LocalRealization

variable {T J} (R : T.LocalRealization J) (b : ∀ M, ContDiffBump (0 : ↥(D.a M ⊓ J.zᗮ)))
  (hm : LevelMeasures (J.operators b) C N)

include R in
theorem diagonal (h : M ≤ N) (σ : C.Spherical M) :
    ∀ᵐ ω ∂P.axis h, Nonempty (T.chambers.DiagonalModel (J.operators b) h σ ω) :=
  T.ae_diagonal h σ R.closed (J.operators b) (R.intertwiners M h σ) (R.constituents M h σ)

include R hm

theorem models {s : (J.full b).HeightSection N} (hs : s.Splits) :
    T.chambers.BranchModels (J.full b) (b N) s := by
  refine ⟨hm, fun M h σ => R.diagonal b h σ, ?_⟩
  intro M K i k σ
  filter_upwards [R.stages M K i k σ] with ξ hξ
  filter_upwards [hξ] with ψ hψ
  refine Eventually.of_forall fun τ => ?_
  change Nonempty (T.chambers.ProperModel (J.full b) (b N) s i k.le σ (D.join i k.le (ξ, ψ)) τ
    (J.op b N K k (P.branch i (C.inside M σ) ξ) (J.join k.le (ψ, τ))))
  rw [J.op_join]
  exact ⟨hψ.proper (J.full b) (b N) hs τ⟩

/-- Compression for every ambient scalar on almost every pair of relative
twists. This step uses only the action on the local height domain. -/
theorem relative (i : M ≤ K) (k : K < N) (σ : C.Spherical M) :
    ∀ᵐ ξ ∂P.axis i, ∀ᵐ ψ ∂P.axis k.le, ∀ c : ℂ, ∀ f : L.Tests N,
      let ω := D.join i k.le (ξ, ψ)
      (A.system.atLevel M (i.trans k.le) σ.val ω).Compresses f
        (T.chambers.localWeights M (i.trans k.le) i k.le σ ω)
        ((J.chambers N K k (P.branch i (C.inside M σ) ξ) ψ).op c) c := by
  have := D.axis_sFinite J.axes k.le
  have hr := T.chambers.regular M (i.trans k.le) σ
  rw [← (D.measurePreserving_join J.axes i k.le).map_eq] at hr
  have hreg := Measure.ae_ae_of_ae_prod
    (ae_of_ae_map (D.join i k.le).measurable.aemeasurable hr)
  filter_upwards [hreg, R.stages M K i k σ] with ξ rξ hξ
  filter_upwards [rξ, hξ] with ψ rψ hψ
  exact hψ.compresses (W := J.operators b) hm rψ.2.1

theorem compress (f : L.Tests N) (M K : S.Levi) (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M) :
    ∀ᵐ ξ ∂P.axis i, (A.intertwining T.chambers.localWeights M (i.trans k)).BranchCompression
      (J.full b) i k σ f ξ := by
  by_cases he : K = N
  · subst K
    exact ChamberFactorization.diagonal hm (J.full b) i σ f (R.diagonal b i σ)
  have hk := lt_of_le_of_ne k he
  filter_upwards [R.relative b hm i hk σ] with ξ hξ
  unfold IntertwiningData.BranchCompression
  dsimp only
  rw [dite_eq_right he]
  filter_upwards [hξ] with ψ hψ
  refine ⟨(J.full b).cutoff N (b N), (J.full b).integral_cutoff N (b N), ?_⟩
  refine Eventually.of_forall fun τ => ?_
  change (A.system.atLevel M (i.trans k) σ.val (D.join i k (ξ, ψ))).Compresses f _
    (J.op b N K hk (P.branch i (C.inside M σ) ξ) (J.join k (ψ, τ))) _
  rw [J.op_join]
  exact hψ _ f

theorem integral (f : L.Tests N) (M K : S.Levi) (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M) :
    ∀ᵐ ξ ∂P.axis i, (∫ ψ, (A.intertwining T.chambers.localWeights M (i.trans k)).localTrace
      f i k σ (D.join i k (ξ, ψ)) ∂P.axis k) =
        (J.operators b).weighted N K k (P.branch i (C.inside M σ) ξ) f :=
  (R.compress b hm f M K i k σ).mono fun _ h => h.integral J.axes

end LocalRealization
end ParabolicFactorization
end Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily
