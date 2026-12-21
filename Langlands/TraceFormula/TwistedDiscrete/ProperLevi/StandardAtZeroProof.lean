import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZero
import Langlands.Global.AdelicImaginaryIntertwiningProperties
import Langlands.Global.ImaginaryIntertwiningExistenceProof
import Langlands.Global.AdelicIntertwiningCocycleProof
import Langlands.Global.AdelicIntertwiningRepresentativeProof
import Langlands.Global.AdelicIntertwiningIdentity
import Langlands.Global.AdelicRelativeSpectralChartExistenceProof
import Langlands.Global.AdelicEisensteinImaginaryContinuation

/-! # The standard operator on the completed spaces at zero -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints

namespace InducingParabolic

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} {X Y Z : InducingParabolic D M}

theorem Compatible.weyl (h : X.Compatible Y) :
    IsWeylConjugation X.p X.l Y.p Y.l 1 (𝟙 M) :=
  ⟨inferInstance, by rw [innerIso_one_inv, Category.id_comp, Category.comp_id, h.levi]⟩

private theorem chart_comp (X Y Z : InducingParabolic D M) (x : Fin X.n → ℝ) :
    Z.e.symm (realWeylParameter Y.l (𝟙 M) Z.π
      (Y.e (Y.e.symm (realWeylParameter X.l (𝟙 M) Y.π (X.e x))))) =
    Z.e.symm (realWeylParameter X.l (𝟙 M) Z.π (X.e x)) := by
  rw [LinearEquiv.apply_symm_apply, ← LinearMap.comp_apply,
    realWeylParameter_comp_of_retraction _ _ _ _ _ _ Y.hπ, Category.id_comp]

theorem Compatible.trans (h : X.Compatible Y) (k : Y.Compatible Z) : X.Compatible Z := by
  refine ⟨h.levi.trans k.levi, ?_⟩
  simpa only [Function.comp_def, chart_comp] using k.charts.comp h.charts

theorem Compatible.symm (h : X.Compatible Y) : Y.Compatible X := by
  let f := fun x => Y.e.symm (realWeylParameter X.l (𝟙 M) Y.π (X.e x))
  let g := fun y => X.e.symm (realWeylParameter Y.l (𝟙 M) X.π (Y.e y))
  have inv : g ∘ f = id := by
    funext x
    dsimp only [g, f, Function.comp_apply, id_eq]
    rw [chart_comp, realWeylParameter_id X.r X.hπ, LinearMap.id_apply,
      LinearEquiv.symm_apply_apply]
  have mg : Measurable g := (X.e.symm.toLinearMap.comp
    ((realWeylParameter Y.l (𝟙 M) X.π).comp Y.e.toLinearMap)).continuous_of_finiteDimensional.measurable
  refine ⟨h.levi.symm, mg, ?_⟩
  calc
    Measure.map g volume = Measure.map g (Measure.map f volume) :=
      congrArg (Measure.map g) h.charts.map_eq.symm
    _ = volume := by rw [Measure.map_map mg h.charts.measurable, inv, Measure.map_id]

theorem Compatible.expansion (h : X.Compatible Y) (v : AdelicGroupPoints F G → ℂ)
    (hv : X.IsForm v) : ∃ (m : ℕ) (ψ : Fin m → AdelicGroupPoints F G → ℂ)
      (c : Fin m → ComplexCharacterParameter F X.P → ℂ) (Ω : Set (ComplexCharacterParameter F X.P)),
      X.Expansion Y v ψ c Ω :=
  MainTermFamily.intertwiningSquareIntegrableExpansion F G X.P M X.U Y.P M Y.U X.A Y.A
    X.p X.iU X.l X.a X.r X.hA X.hT Y.p Y.iU Y.l Y.a Y.r Y.π 1 (𝟙 M)
    D.hG X.hUR Y.hUR Y.hMul Y.hπ h.weyl D.K X.hK Y.hK D.rho D.hsmooth D.hcalc
    v D.hmax D.hrho hv

/-- Two maps agreeing on all represented inducing forms agree on the completion. -/
theorem ext_on_forms {T S : X.Space →L[ℂ] Y.Space}
    (h : ∀ v, X.IsForm v → ∀ x, X.Represents x v → T x = S x) : T = S := by
  have dense := Langlands.Analysis.Submodule.topologicalClosure_span_subtype_eq_top
    {f : Lp ℂ 2 X.measure | ∃ v, X.IsForm v ∧
      f =ᵐ[X.measure] inducedRestriction D.K X.p X.l v}
  refine ContinuousLinearMap.ext_on (f := T) (g := S)
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr dense) ?_
  rintro x ⟨v, hv, hx⟩
  exact h v hv x hx

theorem IsStandardAtZero.unique (h : X.Compatible Y) {T S : X.Space →L[ℂ] Y.Space}
    (hT : X.IsStandardAtZero Y T) (hS : X.IsStandardAtZero Y S) : T = S := by
  refine ext_on_forms fun v hv x hx => ?_
  obtain ⟨_, _, _, _, e⟩ := h.expansion v hv
  exact Subtype.ext (Lp.ext ((hT hv hx e).trans (hS hv hx e).symm))

theorem IsStandardAtZero.diagonal {T : X.Space →L[ℂ] X.Space}
    (hT : X.IsStandardAtZero X T) : T = ContinuousLinearMap.id ℂ X.Space := by
  refine ext_on_forms fun v hv x hx => ?_
  let : FiniteDimensional ℂ (ComplexCharacterParameter F X.P) :=
    finiteDimensional_complexCharacterParameter X.r D.hG
  have e : X.Expansion X v (fun _ : Fin 1 => v) (fun _ _ => 1) Set.univ := by
    refine ⟨fun _ => hv, Set.subset_univ _, fun _ =>
      Langlands.Analysis.Meromorphic.isMeromorphicInCoordinatesOn_const 1, 0, fun lam _ g => ?_⟩
    rw [X.hK.intertwiningOperator_one_self X.iU X.r X.π X.hπ X.hUR v
      (fun y hy g => hv.1.1 y (Subgroup.mem_sup_left hy) g) lam g]
    simp
  have hx' := hT hv hx e
  simp only [Fin.sum_univ_one, one_mul] at hx'
  exact Subtype.ext (Lp.ext (hx'.trans hx.symm))

/-- The full imaginary family for the identity on the common Levi. -/
private abbrev Family (X Y : InducingParabolic D M)
    (T : (Fin X.n → ℝ) → X.Space →L[ℂ] Y.Space) : Prop :=
  IsImaginaryIntertwiningOperator X.hK Y.hK D.rho D.hsmooth D.hcalc
    X.iU X.l X.a X.r X.hA X.hT Y.iU Y.l Y.π 1 (𝟙 M)
    X.μM Y.μM X.e Y.e X.β Y.β T

private theorem Compatible.family (h : X.Compatible Y) : ∃ T, Family X Y T :=
  imaginaryIntertwiningExistence F G X.P M X.U Y.P M Y.U X.A Y.A
    X.p X.iU X.l X.a X.r X.hA X.hT X.π Y.p Y.iU Y.l Y.a Y.r Y.hA Y.hT Y.π
    D.hG X.hUR Y.hUR X.hMul Y.hMul X.hπ Y.hπ D.K X.hK Y.hK D.rho D.hsmooth D.hcalc
    D.hmax D.hrho X.μM Y.μM X.hμM Y.hμM X.e Y.e X.β Y.β X.hβ Y.hβ 1 (𝟙 M) h.weyl h.charts

private theorem Family.atZero {T : (Fin X.n → ℝ) → X.Space →L[ℂ] Y.Space}
    (ht : Family X Y T) : X.IsStandardAtZero Y (T 0) := by
  intro v x hv hx m ψ c Ω e
  have he := ht v hv m ψ c Ω e.1 e.2.1 e.2.2.1 e.2.2.2 x hx 0
  rw [map_zero, map_zero] at he
  exact he

set_option maxHeartbeats 2000000 in
private theorem Family.norm (h : X.Compatible Y)
    {T : (Fin X.n → ℝ) → X.Space →L[ℂ] Y.Space} (ht : Family X Y T)
    (x : X.Space) : ‖T 0 x‖ = ‖x‖ := by
  have hi := inner_map_map_of_isImaginaryIntertwiningOperator (r' := Y.r)
    (hA' := Y.hA) (hT' := Y.hT) (hK := X.hK) (hK' := Y.hK)
    MainTermFamily.intertwiningImaginaryUnitarity inducedRestrictionMemLp
    MainTermFamily.intertwiningSquareIntegrableExpansion D.hG X.hUR Y.hUR
    Y.hMul Y.hπ D.hmax D.hrho X.hμM Y.hμM X.hβ Y.hβ h.weyl h.charts T ht 0 x x
  rw [@norm_eq_sqrt_re_inner ℂ _ _ _ _ (T 0 x), @norm_eq_sqrt_re_inner ℂ _ _ _ _ x, hi]

set_option maxHeartbeats 3000000 in
private theorem Family.comp (h : X.Compatible Y) (k : Y.Compatible Z)
    {T : (Fin X.n → ℝ) → X.Space →L[ℂ] Y.Space} (ht : Family X Y T)
    {S : (Fin Y.n → ℝ) → Y.Space →L[ℂ] Z.Space} (hs : Family Y Z S)
    {U : (Fin X.n → ℝ) → X.Space →L[ℂ] Z.Space} (hu : Family X Z U) :
    U 0 = (S 0).comp (T 0) := by
  refine ext_on_forms fun v hv x hx => ?_
  have eq := map_comp_of_isImaginaryIntertwiningOperator
    (r := X.r) (r' := Y.r) (r'' := Z.r) (hA'' := Z.hA) (hT'' := Z.hT)
    (hK := X.hK) (hK' := Y.hK) (hK'' := Z.hK)
    MainTermFamily.intertwiningSquareIntegrableExpansion intertwiningCocycle
    intertwiningRepresentativeIndependence inducedRestrictionMemLp D.hG
    X.hUR Y.hUR Z.hUR X.hMul Y.hMul Z.hMul Y.hπ Z.hπ D.hmax D.hrho Y.hμM Z.hμM
    Y.hβ Z.hβ h.weyl k.weyl (h.trans k).weyl (by rw [Category.id_comp])
    T ht S hs U hu hv x hx 0
  rw [map_zero, map_zero, map_zero] at eq
  exact eq

/-- Composition at zero for arbitrary bounded realizations of the standard operator. -/
theorem IsStandardAtZero.comp (h : X.Compatible Y) (k : Y.Compatible Z)
    {T : X.Space →L[ℂ] Y.Space} {S : Y.Space →L[ℂ] Z.Space}
    (ht : X.IsStandardAtZero Y T) (hs : Y.IsStandardAtZero Z S) :
    X.IsStandardAtZero Z (S.comp T) := by
  obtain ⟨A, ha⟩ := h.family
  obtain ⟨B, hb⟩ := k.family
  obtain ⟨C, hc⟩ := (h.trans k).family
  rw [ht.unique h ha.atZero, hs.unique k hb.atZero, ← Family.comp h k ha hb hc]
  exact hc.atZero

end InducingParabolic

/-- The completed change of parabolic at zero is unitary, with the reverse
change as adjoint, and satisfies the standard composition law. -/
theorem standardAtZero : StandardAtZeroStatement := by
  intro F _ _ G M _ _ _ _ _ D X Y h
  obtain ⟨T, ht⟩ := h.family
  obtain ⟨S, hs⟩ := h.symm.family
  have ht₀ : X.IsStandardAtZero Y (T 0) := ht.atZero
  have hs₀ : Y.IsStandardAtZero X (S 0) := hs.atZero
  have hts := InducingParabolic.IsStandardAtZero.diagonal
    (InducingParabolic.IsStandardAtZero.comp h.symm h hs₀ ht₀)
  have hst := InducingParabolic.IsStandardAtZero.diagonal
    (InducingParabolic.IsStandardAtZero.comp h h.symm ht₀ hs₀)
  let L : X.Space →ₗᵢ[ℂ] Y.Space := ⟨(T 0).toLinearMap, ht.norm h⟩
  let A : X.Space ≃ₗᵢ[ℂ] Y.Space := LinearIsometryEquiv.ofLinearIsometry L (S 0).toLinearMap
    (congrArg ContinuousLinearMap.toLinearMap hts)
    (congrArg ContinuousLinearMap.toLinearMap hst)
  exact ⟨h.expansion, A, ht₀, fun _ hR => hR.unique h ht₀, hs₀, A.adjoint_eq_symm,
    fun _ k _ hR => InducingParabolic.IsStandardAtZero.comp h k ht₀ hR⟩

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
