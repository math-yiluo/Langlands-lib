import Langlands.TraceFormula.Ordinary.WeightedCharacter.RationalChambers
import Langlands.Representation.RealReductive.CartanCoverExponential
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Analytic unramified columns and extension of transition identities -/

noncomputable section
open Filter Langlands.GMFamily Langlands.Plancherel
open scoped NNReal Topology

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open TraceChambers UnramifiedOperatorFamily
universe u t t' v w v' w'

namespace RationalChambers

variable {G : Type t} [Group G] [TopologicalSpace G] {ι : Type t'} {ν : ι → (G →* ℝ≥0ˣ)}
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {χ : X → unramifiedCharacters ν}

theorem analytic_regular (hc : ∀ g, Continuous fun x => unramifiedEvaluation ν g (χ x))
    (h0 : χ 0 = 1) (hadd : ∀ x y, χ (x + y) = χ x * χ y)
    (b : unramifiedRegularFunctions ν) (x : X) :
    AnalyticAt ℝ (fun y => b.val (χ y)) x := by
  refine Algebra.adjoin_induction
    (p := fun a _ => AnalyticAt ℝ (fun y => a (χ y)) x) ?_ ?_ ?_ ?_ b.property
  · rintro _ ⟨g, rfl⟩
    obtain ⟨l, hl⟩ := RealReductive.RealReductiveGroup.exists_linearMap_exp_of_continuous_map_add
      (hc g) (by rw [h0]; rfl) (fun y z => by rw [hadd]; rfl)
    have h : AnalyticAt ℝ Complex.exp (l.toContinuousLinearMap x) :=
      analyticAt_cexp.restrictScalars
    exact (h.comp (l.toContinuousLinearMap.analyticAt x)).congr
      (Eventually.of_forall fun y => (hl y).symm)
  · intro c
    exact analyticAt_const
  · intro a b _ _ ha hb
    exact ha.add hb
  · intro a b _ _ ha hb
    exact ha.mul hb

theorem analytic_column (hc : ∀ g, Continuous fun x => unramifiedEvaluation ν g (χ x))
    (h0 : χ 0 = 1) (hadd : ∀ x y, χ (x + y) = χ x * χ y)
    {V : Type v} [AddCommGroup V] [Module ℂ V] {W : Type w} [AddCommGroup W] [Module ℂ W]
    {K : Type w'} [NormedAddCommGroup K] [NormedSpace ℂ K]
    {A : X → V →ₗ[ℂ] W} (hA : RationalOnAxis ν χ A) (j : W →ₗ[ℂ] K) (z : V) (x : X) :
    AnalyticAt ℝ (fun y => j (A y z)) x := by
  obtain ⟨U, D, ⟨b, hb, hp⟩, hD⟩ := hA x
  obtain ⟨n, c, w, he⟩ := hp z
  have hn : AnalyticAt ℝ (fun y => ∑ k, (c k).val (χ y) • j (w k)) x :=
    Finset.analyticAt_fun_sum _ fun k _ =>
      (analytic_regular hc h0 hadd (c k) x).fun_smul analyticAt_const
  have hx : b.val (χ x) ≠ 0 := hb ⟨χ x, hD.self_of_nhds.choose⟩
  refine (((analytic_regular hc h0 hadd b x).inv hx).fun_smul hn).congr ?_
  filter_upwards [hD] with y hy
  obtain ⟨hu, h⟩ := hy
  have he' : b.val (χ y) • D ⟨χ y, hu⟩ z = ∑ k, (c k).val (χ y) • w k := he ⟨χ y, hu⟩
  change (b.val (χ y))⁻¹ • (∑ k, (c k).val (χ y) • j (w k)) = _
  rw [h, ← show j (∑ k, (c k).val (χ y) • w k) =
      ∑ k, (c k).val (χ y) • j (w k) from by simp,
    ← he', map_smul, inv_smul_smul₀ (show b.val (χ y) ≠ 0 from hb ⟨χ y, hu⟩)]

section Continuity

variable {Y : Type*} [TopologicalSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (N : Y → H ≃ₗᵢ[ℂ] K)

private theorem strong {V : Type*} {i : V → H} (hi : DenseRange i)
    (h : ∀ z, Continuous fun x => N x (i z)) (z : H) :
    Continuous fun x => N x z := by
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε, hε, hδ⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨w, hw⟩ := Metric.denseRange_iff.mp hi z ε hε
  refine ⟨_, h w, fun x => hδ ?_⟩
  rwa [(N x).isometry.dist_eq]

private theorem inverse (h : ∀ z, Continuous fun x => N x z) (z : K) :
    Continuous fun x => (N x).symm z := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  have ht := tendsto_iff_dist_tendsto_zero.mp ((h ((N x).symm z)).tendsto x)
  refine ht.congr fun y => ?_
  rw [← (N y).isometry.dist_eq ((N y).symm z), LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply, dist_comm]

private theorem varying (h : ∀ z, Continuous fun x => N x z)
    {f : Y → H} (hf : Continuous f) : Continuous fun x => N x (f x) := by
  refine continuous_iff_continuousAt.mpr fun x => ((h (f x)).tendsto x).congr_dist ?_
  simpa only [LinearIsometryEquiv.dist_map, dist_comm] using
    (tendsto_iff_dist_tendsto_zero.mp (hf.tendsto x))

end Continuity

end RationalChambers

open RationalChambers

theorem rationalChambers : RationalChambersStatement.{u,t,t',v,w,v',w'} := by
  intro E _ _ _ R a G _ _ ι ν χ hc h0 hadd V _ _ W _ _ A hA hw H _ _ _ K _ _ _ i j hi hj hn
  have ha : ∀ S z x, AnalyticAt ℝ (fun y => j S (A S y z)) x :=
    fun S z x => analytic_column hc h0 hadd (hA S) (j S) z x
  have hcont : ∀ S z, Continuous fun y => j S (A S y z) :=
    fun S z => continuous_iff_continuousAt.mpr fun x => (ha S z x).continuousAt
  have hnorm : ∀ S x z, ‖j S (A S x z)‖ = ‖i z‖ := by
    intro S x z
    exact congrFun (Continuous.ext_on (hn S) (hcont S z).norm
      (continuous_const (y := ‖i z‖)) (fun _ hx => hx z)) x
  let N := fun S x => (A S x).extendOfIsometry i (j S) hi (hj S) (hnorm S x)
  have he : ∀ S x z, N S x (i z) = j S (A S x z) :=
    fun S x z => (A S x).extendOfIsometry_eq i (j S) hi (hj S) (hnorm S x) z
  have hs : ∀ S z, Continuous fun x => N S x z :=
    fun S => strong (N S) hi fun z => by simpa only [he] using hcont S z
  have hinv := fun S => inverse (N S) (hs S)
  refine ⟨N, ⟨he, ?_, ?_, hs, hinv⟩, ?_⟩
  · intro S hS T hT v hv x y hxy
    have he' : ∀ x z, (N T x).symm (j T z) = i ((A T x).symm z) :=
      fun x z => (A T x).extendOfIsometry_symm_eq i (j T) hi (hj T) (hnorm T x) z
    let B := fun x => (N T x).symm.trans (N S x)
    have hg : ∀ p : Aligned a v,
        (A T p.val.1).symm.trans (A S p.val.1) = (A T p.val.2).symm.trans (A S p.val.2) →
        B p.val.1 = B p.val.2 := by
      intro p hp
      apply LinearIsometryEquiv.ext
      refine congrFun ((hj T).equalizer (B p.val.1).continuous (B p.val.2).continuous ?_)
      funext z
      change N S _ ((N T _).symm (j T z)) = N S _ ((N T _).symm (j T z))
      rw [he', he', he, he]
      exact congrArg (j S) (DFunLike.congr_fun hp z)
    apply LinearIsometryEquiv.ext
    intro z
    have ht : Continuous fun x => B x z := varying (N S) (hs S) (hinv T z)
    refine congrFun (Continuous.ext_on (hw S hS T hT v hv)
      (ht.comp continuous_subtype_val.fst) (ht.comp continuous_subtype_val.snd) ?_)
      (⟨(x,y),hxy⟩ : Aligned a v)
    intro p hp
    exact DFunLike.congr_fun (hg p hp) z
  · rintro S _ ⟨z, rfl⟩ x _
    simp only [he]
    exact ha S z x
  · intro M hM
    funext S x
    apply LinearIsometryEquiv.ext
    exact congrFun (hi.equalizer (M S x).continuous (N S x).continuous
      (funext fun z => (hM.1 S x z).trans (he S x z).symm))

end Langlands.TraceFormula.Ordinary.WeightedCharacter
