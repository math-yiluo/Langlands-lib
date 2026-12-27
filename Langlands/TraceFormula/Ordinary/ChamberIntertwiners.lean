import Langlands.TraceFormula.Ordinary.ParabolicSections
import Langlands.TraceFormula.Ordinary.StableChambers

/-! # Global intertwining ratios on the outside compact subgroup -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

open Langlands.GMFamily Filter MeasureTheory Langlands.Global
open scoped Classical Topology CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily.ParabolicFactorization

open OutsideSplitting OutsideRatios ChamberSplitting

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {M K N : S.Levi}
  {A : SectionFamily.{v,w} C N} (T : ParabolicFactorization D A)
  (h : M ≤ N) (σ : C.Spherical M) (ω : L.RelativeTwists h)

local notation "U₀" => A.selected M h σ.val ω
local notation "Ω₀" => parabolics (subsystem D.R (D.a N)) (D.a M)
local notation "P₀" => D.positive M ∩ subsystem D.R (D.a N)

/-- A common target for the compact action in a single chamber. The global ratio
identity is needed only on the dense subspace of inducing sections. -/
structure Intertwiners (Q : Finset D.E) where
  V : Type v
  [add : AddCommGroup V]
  [module : Module ℂ V]
  target : Representation ℂ (L.atLevi N).K V
  J : StrongDual ℝ (D.a M) → (U₀).E →ₗ[ℂ] V
  injective : Function.Injective (J 0)
  intertwines : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ (D.a M)), ∀ k y,
    J Λ ((U₀).ρ ((L.atLevi N).outsideInclusion k) y) = target k (J Λ y)
  ratio : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ (D.a M)), ∀ y : (U₀).sections,
    J 0 (T.globalOp M h σ ω Q Λ y.val) = J Λ y.val

variable {T h σ ω} {Q : Finset D.E}

namespace Intertwiners

variable (I : T.Intertwiners h σ ω Q)
include I

theorem origin (y : (U₀).E) : T.globalOp M h σ ω Q 0 y = y := by
  have he : Set.EqOn (T.globalOp M h σ ω Q 0) id (U₀).sections :=
    fun x hx => I.injective (I.ratio.self_of_nhds ⟨x, hx⟩)
  exact he.closure (T.globalOp M h σ ω Q 0).continuous continuous_id ((U₀).dense y)

theorem commute : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ (D.a M)), ∀ k y,
    T.globalOp M h σ ω Q Λ ((U₀).ρ ((L.atLevi N).outsideInclusion k) y) =
      (U₀).ρ ((L.atLevi N).outsideInclusion k) (T.globalOp M h σ ω Q Λ y) := by
  filter_upwards [I.ratio, I.intertwines] with Λ hr hi k y
  let g := (L.atLevi N).outsideInclusion k
  let R := T.globalOp M h σ ω Q Λ
  have he : Set.EqOn (fun x => R ((U₀).ρ g x)) (fun x => (U₀).ρ g (R x)) (U₀).sections := by
    intro x hx
    apply I.injective
    exact (hr ⟨_, (U₀).stable g ⟨x, hx⟩⟩).trans ((hi k x).trans
      ((congrArg (I.target k) (hr ⟨x, hx⟩).symm).trans
        (I.intertwines.self_of_nhds k (R x)).symm))
  have hc := ((U₀).isometry g).continuous
  exact he.closure (R.continuous.comp hc) (hc.comp R.continuous) ((U₀).dense y)

end Intertwiners

variable (T h σ ω)

/-- Intertwining realizations in every parabolic chamber of the subsystem. -/
def Realized : Prop := ∀ Q ∈ Ω₀, Nonempty (T.Intertwiners h σ ω Q)

variable {T h σ ω}

theorem Realized.stable (I : T.Realized h σ ω) :
    ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ (D.a M)), ∀ Q ∈ Ω₀, ∀ y ∈ A.fixedSpace M h σ.val ω,
      T.chambers.globalOp M h σ ω Q Λ y ∈ A.fixedSpace M h σ.val ω := by
  refine (eventually_all_finset (Ω₀)).mpr fun Q hQ => ?_
  filter_upwards [(I Q hQ).some.commute] with Λ he y hy
  have hy' : T.globalOp M h σ ω Q Λ y ∈ A.fixedSpace M h σ.val ω := by
    rw [mem_fixedSpace] at hy ⊢
    intro k
    rw [← he, hy k]
  change (T.globalOp M h σ ω).adjusted _ _ _ Q Λ y ∈ _
  unfold Operators.adjusted
  split
  · exact (A.fixedSpace M h σ.val ω).smul_mem _ hy'
  · exact hy'

variable (T h σ)

theorem ae_normalized_origin (hi : ∀ᵐ ω ∂P.axis h, T.Realized h σ ω) :
    ∀ᵐ ω ∂P.axis h, ∃ Q ∈ Ω₀, ∀ y ∈ A.fixedSpace M h σ.val ω,
      T.chambers.normalized M h σ ω Q 0 y = y := by
  have hp : (P₀) ∈ Ω₀ := by
    obtain ⟨y, hy⟩ := exists_regular_point D.R (D.a N)
    rw [subsystem_eq D.roots hy]
    exact inter_leviRoots_mem_parabolics (D.parabolic M)
  filter_upwards [T.regular M h σ, hi] with ω hr hw
  refine ⟨(P₀), hp, fun y hy => ?_⟩
  have he := (hr.2.2 y hy).self_of_nhds (P₀) hp
  have hf : fixedChambers D h σ ω (P₀) 0 = 1 := by
    refine Finset.prod_eq_one fun α hα => ?_
    simp only [ite_eq_left hα]
  rw [hf, one_smul, (hw _ hp).some.origin] at he
  exact he.symm

variable {W : L.SpectralOperators.{0,v}} {H : D.HeightPairing} (X : D.FullAxes H W)
  (b : ContDiffBump (0 : X.Height N)) {s : X.HeightSection N} (i : M ≤ K) (k : K ≤ N)
  (hd : IsClosed (CentralFibre.domain (B.group N).A.Z : Set (AdelicGroupPoints F (B.group N).G)))
  (hm : LevelMeasures W C N) (hs : s.Splits)

include hd hm hs in
theorem ae_canonicalProper (hi : ∀ᵐ ω ∂P.axis (i.trans k), T.Realized (i.trans k) σ ω) :
    ∀ᵐ ω ∂P.axis (i.trans k), ∀ τ, Nonempty (T.chambers.ProperModel X b s i k σ ω τ
      (A.fixedOp M (i.trans k) σ.val ω (T.chambers.localWeights M (i.trans k) i k σ ω)
        (X.cutoff N b τ))) := by
  apply T.chambers.ae_canonicalProper σ X b i k hd hm hs
  filter_upwards [hi] with ω hw y hy
  filter_upwards [hw.stable] with Λ hΛ Q hQ
  exact hΛ Q hQ y hy

end Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily.ParabolicFactorization
