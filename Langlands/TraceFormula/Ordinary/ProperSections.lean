import Langlands.TraceFormula.Ordinary.ChamberRestriction
import Langlands.TraceFormula.Ordinary.DiagonalSections
import Langlands.TraceFormula.Ordinary.SectionAction
import Langlands.TraceFormula.Ordinary.HeightCutoff

/-! # Compression on proper Levi branches of the induced section comparison -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3500000

open Langlands.GMFamily Filter MeasureTheory Langlands.QuotientIntegration
open scoped Classical InnerProductSpace Topology CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily.ChamberFactorization

open OutsideSplitting OutsideRatios ChamberSplitting

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel CentralDatum.invariant

universe v w r

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {M K N : S.Levi}
  {A : SectionFamily.{v,w} C N} (T : A.ChamberFactorization D)
  {W : L.SpectralOperators.{0,r}} {H : D.HeightPairing} (X : D.FullAxes H W)
  (b : ContDiffBump (0 : X.Height N)) (s : X.HeightSection N)
  (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M) (ω : L.RelativeTwists (i.trans k))
  (τ : L.Twists N) (U : WeightedOperators.{r} (L.Tests N))

/-- Realization of the local operator by integrating the product extension
on full local points, with chamber data on the embedded space. -/
structure ProperModel where
  fixed : A.FixedModel M (i.trans k) σ.val ω U
  chambers : Operators.ModelsWeight (subsystem D.R (D.a N)) (D.a K) (T.normalized M (i.trans k) σ ω)
    fixed.embed U.weight
  act : (L.atLevi N).SectionAction U.space
  localizes : act.Localizes (A.selected M (i.trans k) σ.val ω).ρ fixed.embed
  full : Representation ℂ (L.LocalPoints N) U.space
  restrict : ∀ x : L.domain N, ∀ y, full x.val y = act.ρ x y
  scalar : ∀ Y y, full (s.point Y) y = (L.twist N τ (s.point Y) : ℂ) • y
  integrated : ∀ (f : L.Tests N) (u v : U.space),
    letI := (W.measures N).quot
    ⟪u, U.action f v⟫_ℂ = ∫ Y : X.Height N, ∫ q : LeftQuotient (L.atLevi N).centre,
      (b Y : ℂ) * f.val q.out * ⟪u, full (s.point Y * q.out.val) v⟫_ℂ ∂(W.measures N).dq

variable {T X b s i k σ ω τ U}

theorem ProperModel.action (I : T.ProperModel X b s i k σ ω τ U) (hd : LevelMeasures W C N)
    (f : L.Tests N) (u v : U.space) :
    ⟪u, U.action f v⟫_ℂ = X.cutoff N b τ *
      ⟪I.fixed.embed u, (A.system.atLevel M (i.trans k) σ.val ω).action f (I.fixed.embed v)⟫_ℂ := by
  obtain ⟨inst, ν, hq, hm⟩ := hd
  let _ := (W.measures N).quot
  have hi := fun k v => (I.fixed.range (I.fixed.embed v)).mp ⟨v, rfl⟩ k
  have hq' := I.localizes.inner_lift (W.measures N) ν hi hm (C.component N).dg hq
    (A.selected M (i.trans k) σ.val ω).continuous (A.selected_central M (i.trans k) σ.val ω) f u v
  refine (I.integrated f u v).trans (Eq.trans ?_ (congrArg (X.cutoff N b τ * ·) hq'.symm))
  refine Eq.trans ?_ (s.integral b (W.measures N).dq (fun q => q.out) (I.act.matrix f u v) τ)
  refine integral_congr_ae (Eventually.of_forall fun Y => integral_congr_ae
    (Eventually.of_forall fun q => ?_))
  have he : I.act.matrix f u v q = f.val q.out * ⟪u, I.act.ρ q.out v⟫_ℂ := by
    conv => lhs; rw [← Quotient.out_eq q, CentralDatum.Level.SectionAction.matrix_mk]
  dsimp only
  rw [map_mul, Module.End.mul_apply, I.restrict, I.scalar, inner_smul_right, he,
    map_mul, L.twist_trivial, mul_one]
  ring

theorem ProperModel.compresses (I : T.ProperModel X b s i k σ ω τ U) (hd : LevelMeasures W C N)
    (hr : ∀ z y, IsFamily (subsystem D.R (D.a N)) (D.a M) ((T.normalized M (i.trans k) σ ω).matrix z y))
    (f : L.Tests N) :
    (A.system.atLevel M (i.trans k) σ.val ω).Compresses f
      (T.localWeights M (i.trans k) i k σ ω) U (X.cutoff N b τ) :=
  I.fixed.compresses f _ _ (T.fixed_weight i k σ ω I.fixed hr I.chambers) (I.action hd f)

variable (T X b s)

/-- The ordinary model on diagonal branches and the full height models on
proper branches, using a common product extension for the ambient level. -/
structure BranchModels : Prop where
  measures : LevelMeasures W C N
  ordinary : ∀ M (h : M ≤ N) (σ : C.Spherical M), ∀ᵐ ω ∂P.axis h,
    Nonempty (T.DiagonalModel W h σ ω)
  proper : ∀ M K (i : M ≤ K) (k : K < N) (σ : C.Spherical M),
    ∀ᵐ ξ ∂P.axis i, ∀ᵐ ψ ∂P.axis k.le, ∀ᵐ τ ∂W.dξ N,
      Nonempty (T.ProperModel X b s i k.le σ (D.join i k.le (ξ, ψ)) τ
        (W.op N K k (P.branch i (C.inside M σ) ξ) (X.join k.le (ψ, τ))))

variable {T X b s}

theorem BranchModels.compress (I : T.BranchModels X b s) (hn : D.NormalizedAxes)
    (f : L.Tests N) (M K : S.Levi) (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M) :
    ∀ᵐ ξ ∂P.axis i,
      (A.intertwining T.localWeights M (i.trans k)).BranchCompression X i k σ f ξ := by
  by_cases he : K = N
  · subst K
    exact diagonal I.measures X i σ f (I.ordinary M i σ)
  have := D.axis_sFinite hn k
  have hr := T.regular M (i.trans k) σ
  rw [← (D.measurePreserving_join hn i k).map_eq] at hr
  have hreg := Measure.ae_ae_of_ae_prod (ae_of_ae_map (D.join i k).measurable.aemeasurable hr)
  filter_upwards [hreg, I.proper M K i (lt_of_le_of_ne k he) σ] with ξ hξ mξ
  unfold IntertwiningData.BranchCompression
  dsimp only
  rw [dite_eq_right he]
  filter_upwards [hξ, mξ] with ψ hψ mψ
  refine ⟨X.cutoff N b, X.integral_cutoff N b, ?_⟩
  filter_upwards [mψ] with τ mτ
  exact mτ.some.compresses I.measures hψ.2.1 f

theorem BranchModels.integral (I : T.BranchModels X b s) (hn : D.NormalizedAxes)
    (f : L.Tests N) (M K : S.Levi) (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M) :
    ∀ᵐ ξ ∂P.axis i, (∫ ψ, (A.intertwining T.localWeights M (i.trans k)).localTrace f
        i k σ (D.join i k (ξ, ψ)) ∂P.axis k) =
      W.weighted N K k (P.branch i (C.inside M σ) ξ) f :=
  (I.compress hn f M K i k σ).mono fun _ h => h.integral hn

end Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily.ChamberFactorization
