import Langlands.TraceFormula.Ordinary.SectionConstituents

/-! # Local weighted operators from the inducing action and normalized chambers -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3500000

open Langlands.GMFamily Filter MeasureTheory Langlands.Global Langlands.Analysis.OperatorIdeals
open scoped Classical InnerProductSpace Topology CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level

open OutsideSplitting OutsideRatios ChamberSplitting

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe v w r

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} (D : OutsideData C) {M K N : S.Levi}

/-- Local data at a relative twist, with chamber parameters for the inducing Levi.
The action is on the local height domain of the ambient group. -/
structure LocalChambers (K N : S.Levi) (d : (L.atLevi N).Measures) where
  E : Type r
  [normed : NormedAddCommGroup E]
  [innerSpace : InnerProductSpace ℂ E]
  [complete : CompleteSpace E]
  act : (L.atLevi N).SectionAction E
  norm : ∀ x v, ‖act.ρ x v‖ = ‖v‖
  traceClass : ∀ f, IsTraceClass (act.integrated norm d f)
  family : Operators (D.a K) E
  regular : ∀ z y, IsFamily (subsystem D.R (D.a N)) (D.a K) (family.matrix z y)

attribute [instance] LocalChambers.normed LocalChambers.innerSpace LocalChambers.complete

namespace LocalChambers

variable {D}

section
variable {d : (L.atLevi N).Measures} (J : LocalChambers.{w,r} D K N d)

/-- The local chamber limit, with an arbitrary scalar on the integrated action. -/
def op (c : ℂ) : WeightedOperators.{r} (L.Tests N) where
  space := J.E
  weight := J.family.induced (subsystem D.R (D.a N)) (D.a K)
  action := c • J.act.integrated J.norm d
  traceClass f := isTraceClass_smul c _ (J.traceClass f)

theorem trace_op (c : ℂ) (f : L.Tests N) : (J.op c).trace f = c * (J.op 1).trace f := by
  have he : (J.op c).action f = c • (J.op 1).action f := by
    change c • J.act.integrated J.norm d f = c • ((1 : ℂ) • J.act.integrated J.norm d f)
    rw [one_smul]
  rw [WeightedOperators.trace_apply, he]
  change operatorTrace ((J.op 1).weight ∘L (c • (J.op 1).action f)) = _
  rw [ContinuousLinearMap.comp_smul]
  exact operatorTrace_smul c _ ((J.op 1).traceClass_comp f)

end

variable {W : L.SpectralOperators.{0,r}} {H : D.HeightPairing} (X : D.FullAxes H W)
  (b : ContDiffBump (0 : X.Height N)) (J : LocalChambers.{w,r} D K N (W.measures N))
  (f : L.Tests N)

theorem integrable_trace :
    Integrable (fun τ => (J.op (X.cutoff N b τ)).trace f) (W.dξ N) := by
  simp_rw [trace_op J (X.cutoff N b _) f]
  exact (X.cutoff_integrable N b).mul_const _

theorem integral_trace :
    (∫ τ, (J.op (X.cutoff N b τ)).trace f ∂W.dξ N) = (J.op 1).trace f := by
  simp_rw [trace_op J (X.cutoff N b _) f]
  rw [integral_mul_const, X.integral_cutoff, one_mul]

variable {s : X.HeightSection N} (hs : s.Splits) (τ : L.Twists N)

theorem inner_op (u v : J.E) :
    letI := (W.measures N).quot
    ⟪u, (J.op (X.cutoff N b τ)).action f v⟫_ℂ =
      ∫ Y, ∫ q, hs.kernel J.act τ b f u v Y q ∂(W.measures N).dq := by
  let _ := (W.measures N).quot
  change ⟪u, X.cutoff N b τ • J.act.integrated J.norm (W.measures N) f v⟫_ℂ = _
  rw [hs.integral_kernel, inner_smul_right, J.act.inner_integrated]

end LocalChambers

namespace SectionFamily.ChamberFactorization

variable {D} {A : SectionFamily.{v,w} C N} (T : A.ChamberFactorization D)
  {W : L.SpectralOperators.{0,r}} {H : D.HeightPairing} (X : D.FullAxes H W)
  (b : ContDiffBump (0 : X.Height N)) {s : X.HeightSection N}
  (hd : IsClosed (CentralFibre.domain (B.group N).A.Z : Set (AdelicGroupPoints F (B.group N).G)))
  (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M) (ω : L.RelativeTwists (i.trans k))
  {d : (L.atLevi N).Measures}

local notation "V₀" => A.fixedSpace M (i.trans k) σ.val ω
local notation "R₀" => subsystem D.R (D.a N)

/-- Compatibility before taking weights: a unitary identification of actions
on the local domain and agreement of the unweighted chamber germs. -/
def InStages (J : LocalChambers.{w,r} D K N d) : Prop :=
  ∃ equiv : J.E ≃ₗᵢ[ℂ] (V₀),
  (∀ x v, equiv (J.act.ρ x v) = (A.onFixed (i.trans k) σ ω hd).ρ x (equiv v)) ∧
  ∀ v, ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ (D.a K)), ∀ Q ∈ parabolics (R₀) (D.a K),
    ∃ Q' ∈ parabolics (R₀) (D.a M), Q ⊆ Q' ∧
      T.normalized M (i.trans k) σ ω Q' (extendParam (D.a K) (D.a M) Λ) (equiv v).val =
        (equiv (J.family Q Λ v)).val

namespace InStages

variable {T hd i k σ ω}

section
variable {J : LocalChambers.{w,r} D K N d} (I : T.InStages hd i k σ ω J)

def equiv : J.E ≃ₗᵢ[ℂ] (V₀) := I.choose

def fixed (c : ℂ) : A.FixedModel M (i.trans k) σ.val ω (J.op c) where
  embed := (V₀).subtypeₗᵢ.comp I.equiv.toLinearIsometry
  range y := by
    change _ ↔ y ∈ (V₀)
    constructor
    · rintro ⟨x, rfl⟩
      exact (I.equiv x).property
    · intro hy
      obtain ⟨x, hx⟩ := I.equiv.surjective ⟨y, hy⟩
      exact ⟨x, congrArg Subtype.val hx⟩

theorem localizes (c : ℂ) : J.act.Localizes (A.selected M (i.trans k) σ.val ω).ρ
    (I.fixed c).embed := by
  intro x y z hy hz v
  exact (A.onFixed_localizes (i.trans k) σ ω hd x y z hy hz (I.equiv v)).trans
    (congrArg (fun u => _ • (V₀).subtypeₗᵢ u) (I.choose_spec.1 y v).symm)

theorem weight (c : ℂ) : Operators.ModelsWeight (R₀) (D.a K)
    (T.normalized M (i.trans k) σ ω) (I.fixed c).embed (J.op c).weight := by
  obtain ⟨hR, ha, -⟩ := subsystem_geometry D.roots (D.levi K) (D.above k)
  exact Operators.modelsWeight_of_family hR ha J.regular I.choose_spec.2

end

variable {J : LocalChambers.{w,r} D K N (W.measures N)}
  (I : T.InStages hd i k σ ω J) (hs : s.Splits) (τ : L.Twists N)

/-- Assemble the local branch model from group actions and unweighted operators. -/
def proper : T.ProperModel X b s i k σ ω τ (J.op (X.cutoff N b τ)) where
  fixed := I.fixed _
  chambers := I.weight _
  act := J.act
  localizes := I.localizes _
  full := hs.full J.act τ
  restrict := hs.restrict _ _
  scalar := hs.scalar _ _
  integrated f := J.inner_op X b f hs τ

end InStages
end SectionFamily.ChamberFactorization
end Langlands.TraceFormula.Ordinary.LeviInputs.Level
