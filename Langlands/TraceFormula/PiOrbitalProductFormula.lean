import Langlands.TraceFormula.PiQuotientMeasure
import Langlands.TraceFormula.AbstractSimpleWeightedStatement
import Langlands.HarmonicAnalysis.SchwartzBruhatPiTensor

/-!
# Orbital integrals of product functions on finite products of groups

Let `γ = (γ_i)` be an element of a finite product `∏ G_i` of groups. Its centralizer consists of
the families `x` with `x_i` in the centralizer of `γ_i` (`mem_twistedCentralizer_pi`), so the
coset space of the centralizer is the product of the coset spaces of the block centralizers
(`piCentralizerQuotientHomeomorph`). Through this homeomorphism the orbit function of a product
`x ↦ ∏ f_i(x_i)` is the product of the block orbit functions (`twistedOrbitFunction_pi`), also
with a weight `ω(x) = ∏ ω_i(x_i)` (`weightedOrbitFunction_pi`).

If the homeomorphism carries a quotient measure `ν` to the product `∏ ν_i` of block quotient
measures, orbital integrals of pure tensors are products of block orbital integrals
(`orbitalIntegral_piTensor`, `weightedOrbitalIntegral_piTensor`). If moreover the block orbit
functions of all Schwartz–Bruhat functions are integrable, so are the orbit functions of all
Schwartz–Bruhat functions on the product (`integrable_twistedOrbitFunction_pi`,
`integrable_weightedOrbitFunction_pi`), and the orbital integrals are linear functionals
(`orbitalIntegralLinear`, `weightedOrbitalIntegralLinear`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace Langlands.TraceFormula

open MeasureTheory Topology
open Langlands.QuotientIntegration Langlands.HarmonicAnalysis

universe u w

section Linear

variable {G : Type u} [Group G] [TopologicalSpace G] (δ : G)

/-- The orbital integral at `δ` as a linear functional on Schwartz–Bruhat functions, when all
their orbit functions are integrable. -/
def orbitalIntegralLinear [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ)))
    (h : ∀ f : SchwartzBruhat G, Integrable (twistedOrbitFunction (MonoidHom.id G) δ f) ν) :
    SchwartzBruhat G →ₗ[ℂ] ℂ where
  toFun f := orbitalIntegral δ ν f
  map_add' f g := by
    have heq : twistedOrbitFunction (MonoidHom.id G) δ (⇑(f + g)) =
        twistedOrbitFunction (MonoidHom.id G) δ f + twistedOrbitFunction (MonoidHom.id G) δ g := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => rfl
    change (∫ q, twistedOrbitFunction (MonoidHom.id G) δ (⇑(f + g)) q ∂ν) = _
    rw [heq]
    exact integral_add (h f) (h g)
  map_smul' a f := by
    have heq : twistedOrbitFunction (MonoidHom.id G) δ (⇑(a • f)) =
        fun q => a * twistedOrbitFunction (MonoidHom.id G) δ f q := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => rfl
    change (∫ q, twistedOrbitFunction (MonoidHom.id G) δ (⇑(a • f)) q ∂ν) = _
    rw [heq]
    exact integral_const_mul a _

@[simp]
theorem orbitalIntegralLinear_apply
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ)))
    (h : ∀ f : SchwartzBruhat G, Integrable (twistedOrbitFunction (MonoidHom.id G) δ f) ν)
    (f : SchwartzBruhat G) :
    orbitalIntegralLinear δ ν h f = orbitalIntegral δ ν f :=
  rfl

/-- The orbital integral at `δ` weighted by `ω` as a linear functional on Schwartz–Bruhat
functions, when all their weighted orbit functions are integrable. -/
def weightedOrbitalIntegralLinear (ω : G →* Circle)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, ω c = 1)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ)))
    (h : ∀ f : SchwartzBruhat G, Integrable (weightedOrbitFunction ω δ hω f) ν) :
    SchwartzBruhat G →ₗ[ℂ] ℂ where
  toFun f := weightedOrbitalIntegral ω δ hω ν f
  map_add' f g := by
    have heq : weightedOrbitFunction ω δ hω (⇑(f + g)) =
        weightedOrbitFunction ω δ hω f + weightedOrbitFunction ω δ hω g := by
      funext q
      induction q using Quotient.inductionOn with
      | h x =>
        change (ω x : ℂ) * (f (x⁻¹ * δ * x) + g (x⁻¹ * δ * x)) =
          (ω x : ℂ) * f (x⁻¹ * δ * x) + (ω x : ℂ) * g (x⁻¹ * δ * x)
        ring
    change (∫ q, weightedOrbitFunction ω δ hω (⇑(f + g)) q ∂ν) = _
    rw [heq]
    exact integral_add (h f) (h g)
  map_smul' a f := by
    have heq : weightedOrbitFunction ω δ hω (⇑(a • f)) =
        fun q => a * weightedOrbitFunction ω δ hω f q := by
      funext q
      induction q using Quotient.inductionOn with
      | h x =>
        change (ω x : ℂ) * (a * f (x⁻¹ * δ * x)) = a * ((ω x : ℂ) * f (x⁻¹ * δ * x))
        ring
    change (∫ q, weightedOrbitFunction ω δ hω (⇑(a • f)) q ∂ν) = _
    rw [heq]
    exact integral_const_mul a _

@[simp]
theorem weightedOrbitalIntegralLinear_apply (ω : G →* Circle)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, ω c = 1)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ)))
    (h : ∀ f : SchwartzBruhat G, Integrable (weightedOrbitFunction ω δ hω f) ν)
    (f : SchwartzBruhat G) :
    weightedOrbitalIntegralLinear δ ω hω ν h f = weightedOrbitalIntegral ω δ hω ν f :=
  rfl

end Linear

section Algebra

variable {ι : Type w} {G : ι → Type u} [∀ i, Group (G i)] (γ : ∀ i, G i)

/-- The centralizer of `γ` in `∏ G_i` consists of the families `x` with `x_i` in the centralizer
of `γ_i` for every `i`. -/
theorem mem_twistedCentralizer_pi (x : ∀ i, G i) :
    x ∈ twistedCentralizer (MonoidHom.id (∀ i, G i)) γ ↔
      ∀ i, x i ∈ twistedCentralizer (MonoidHom.id (G i)) (γ i) := by
  simp only [mem_twistedCentralizer, MonoidHom.id_apply]
  exact funext_iff

end Algebra

section Topology

variable {ι : Type w} {G : ι → Type u} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] (γ : ∀ i, G i)

/-- The coset space of the centralizer of `γ` in `∏ G_i` is the product of the coset spaces of
the centralizers of the `γ_i`, `[x] ↦ ([x_i])_i`. -/
abbrev piCentralizerQuotientHomeomorph :
    LeftQuotient (twistedCentralizer (MonoidHom.id (∀ i, G i)) γ) ≃ₜ
      ∀ i, LeftQuotient (twistedCentralizer (MonoidHom.id (G i)) (γ i)) :=
  piLeftQuotientHomeomorph _ _ (mem_twistedCentralizer_pi γ)

/-- The orbit function of a product function is the product of the block orbit functions. -/
theorem twistedOrbitFunction_pi [Fintype ι] (f : ∀ i, G i → ℂ) :
    twistedOrbitFunction (MonoidHom.id (∀ i, G i)) γ (fun x => ∏ i, f i (x i)) =
      (fun q => ∏ i, twistedOrbitFunction (MonoidHom.id (G i)) (γ i) (f i) (q i)) ∘
        piCentralizerQuotientHomeomorph γ := by
  funext q
  induction q using Quotient.inductionOn with
  | h x => rfl

/-- The weighted orbit function of a product function, for a weight `ω(x) = ∏ ω_i(x_i)`, is the
product of the block weighted orbit functions. -/
theorem weightedOrbitFunction_pi [Fintype ι] (ω : (∀ i, G i) →* Circle)
    (ω' : ∀ i, G i →* Circle) (hω : ∀ x, (ω x : ℂ) = ∏ i, (ω' i (x i) : ℂ))
    (h : ∀ c ∈ twistedCentralizer (MonoidHom.id (∀ i, G i)) γ, ω c = 1)
    (h' : ∀ i, ∀ c ∈ twistedCentralizer (MonoidHom.id (G i)) (γ i), ω' i c = 1)
    (f : ∀ i, G i → ℂ) :
    weightedOrbitFunction ω γ h (fun x => ∏ i, f i (x i)) =
      (fun q => ∏ i, weightedOrbitFunction (ω' i) (γ i) (h' i) (f i) (q i)) ∘
        piCentralizerQuotientHomeomorph γ := by
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    change (ω x : ℂ) * ∏ i, f i ((x⁻¹ * γ * x) i) =
      ∏ i, ((ω' i (x i) : ℂ) * f i ((x i)⁻¹ * γ i * x i))
    rw [hω, Finset.prod_mul_distrib]
    rfl

end Topology

section Measures

variable {ι : Type w} [Fintype ι] {G : ι → Type u} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, SecondCountableTopology (G i)] (γ : ∀ i, G i)
  [∀ i, MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (G i)) (γ i)))]
  [∀ i, BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (G i)) (γ i)))]
  [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (∀ i, G i)) γ))]
  [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (∀ i, G i)) γ))]
  (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (∀ i, G i)) γ)))
  (ν' : ∀ i, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (G i)) (γ i))))
  [∀ i, SigmaFinite (ν' i)]

/-- Integrals of products of block functions on the coset space of the centralizer of `γ`. -/
theorem integral_comp_piCentralizerQuotientHomeomorph
    (he : MeasurePreserving (piCentralizerQuotientHomeomorph γ) ν (Measure.pi ν'))
    (Φ : ∀ i, LeftQuotient (twistedCentralizer (MonoidHom.id (G i)) (γ i)) → ℂ) :
    ∫ q, ∏ i, Φ i (piCentralizerQuotientHomeomorph γ q i) ∂ν = ∏ i, ∫ q, Φ i q ∂ν' i := by
  let : ∀ i, SecondCountableTopology
      (LeftQuotient (twistedCentralizer (MonoidHom.id (G i)) (γ i))) := fun i =>
    (leftQuotient_isOpenQuotientMap _).secondCountableTopology
  rw [he.integral_comp (piCentralizerQuotientHomeomorph γ).measurableEmbedding
    (fun p => ∏ i, Φ i (p i))]
  exact integral_fintype_prod_eq_prod Φ

/-- Integrability of products of integrable block functions. -/
theorem integrable_comp_piCentralizerQuotientHomeomorph
    (he : MeasurePreserving (piCentralizerQuotientHomeomorph γ) ν (Measure.pi ν'))
    (Φ : ∀ i, LeftQuotient (twistedCentralizer (MonoidHom.id (G i)) (γ i)) → ℂ)
    (hΦ : ∀ i, Integrable (Φ i) (ν' i)) :
    Integrable (fun q => ∏ i, Φ i (piCentralizerQuotientHomeomorph γ q i)) ν :=
  he.integrable_comp_of_integrable (Integrable.fintype_prod_dep hΦ)

/-- The orbital integral of a pure tensor is the product of the block orbital integrals. -/
theorem orbitalIntegral_piTensor
    (he : MeasurePreserving (piCentralizerQuotientHomeomorph γ) ν (Measure.pi ν'))
    (f : ∀ i, SchwartzBruhat (G i)) :
    orbitalIntegral γ ν (SchwartzBruhat.piTensor f) =
      ∏ i, orbitalIntegral (γ i) (ν' i) (f i) := by
  change (∫ q, twistedOrbitFunction (MonoidHom.id (∀ i, G i)) γ
    (fun x => ∏ i, f i (x i)) q ∂ν) = _
  rw [twistedOrbitFunction_pi]
  exact integral_comp_piCentralizerQuotientHomeomorph γ ν ν' he _

/-- The weighted orbital integral of a pure tensor is the product of the block weighted orbital
integrals. -/
theorem weightedOrbitalIntegral_piTensor
    (he : MeasurePreserving (piCentralizerQuotientHomeomorph γ) ν (Measure.pi ν'))
    (ω : (∀ i, G i) →* Circle)
    (ω' : ∀ i, G i →* Circle) (hω : ∀ x, (ω x : ℂ) = ∏ i, (ω' i (x i) : ℂ))
    (h : ∀ c ∈ twistedCentralizer (MonoidHom.id (∀ i, G i)) γ, ω c = 1)
    (h' : ∀ i, ∀ c ∈ twistedCentralizer (MonoidHom.id (G i)) (γ i), ω' i c = 1)
    (f : ∀ i, SchwartzBruhat (G i)) :
    weightedOrbitalIntegral ω γ h ν (SchwartzBruhat.piTensor f) =
      ∏ i, weightedOrbitalIntegral (ω' i) (γ i) (h' i) (ν' i) (f i) := by
  change (∫ q, weightedOrbitFunction ω γ h (fun x => ∏ i, f i (x i)) q ∂ν) = _
  rw [weightedOrbitFunction_pi γ ω ω' hω h h']
  exact integral_comp_piCentralizerQuotientHomeomorph γ ν ν' he _

variable [∀ i, T2Space (G i)]

/-- If the block orbit functions of all Schwartz–Bruhat functions are integrable, so are the
orbit functions of all Schwartz–Bruhat functions on the product. -/
theorem integrable_twistedOrbitFunction_pi
    (he : MeasurePreserving (piCentralizerQuotientHomeomorph γ) ν (Measure.pi ν'))
    (hint : ∀ i (f : SchwartzBruhat (G i)),
      Integrable (twistedOrbitFunction (MonoidHom.id (G i)) (γ i) f) (ν' i))
    (Ψ : SchwartzBruhat (∀ i, G i)) :
    Integrable (twistedOrbitFunction (MonoidHom.id (∀ i, G i)) γ Ψ) ν := by
  have hspan : Ψ ∈ Submodule.span ℂ (Set.range (SchwartzBruhat.piTensor (X := G))) := by
    rw [SchwartzBruhat.span_piTensor]
    exact Submodule.mem_top
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    change Integrable (twistedOrbitFunction (MonoidHom.id (∀ i, G i)) γ
      (fun x => ∏ i, f i (x i))) ν
    rw [twistedOrbitFunction_pi]
    exact integrable_comp_piCentralizerQuotientHomeomorph γ ν ν' he _ fun i => hint i (f i)
  | zero =>
    have heq : twistedOrbitFunction (MonoidHom.id (∀ i, G i)) γ
        (⇑(0 : SchwartzBruhat (∀ i, G i))) = 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => rfl
    rw [heq]
    exact integrable_zero _ _ _
  | add x y _ _ hx hy =>
    have heq : twistedOrbitFunction (MonoidHom.id (∀ i, G i)) γ (⇑(x + y)) =
        twistedOrbitFunction (MonoidHom.id (∀ i, G i)) γ x +
          twistedOrbitFunction (MonoidHom.id (∀ i, G i)) γ y := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => rfl
    rw [heq]
    exact hx.add hy
  | smul a x _ hx =>
    have heq : twistedOrbitFunction (MonoidHom.id (∀ i, G i)) γ (⇑(a • x)) =
        a • twistedOrbitFunction (MonoidHom.id (∀ i, G i)) γ x := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => rfl
    rw [heq]
    exact hx.smul a

/-- If the block weighted orbit functions of all Schwartz–Bruhat functions are integrable, so
are the weighted orbit functions of all Schwartz–Bruhat functions on the product, for a weight
`ω(x) = ∏ ω_i(x_i)`. -/
theorem integrable_weightedOrbitFunction_pi
    (he : MeasurePreserving (piCentralizerQuotientHomeomorph γ) ν (Measure.pi ν'))
    (ω : (∀ i, G i) →* Circle)
    (ω' : ∀ i, G i →* Circle) (hω : ∀ x, (ω x : ℂ) = ∏ i, (ω' i (x i) : ℂ))
    (h : ∀ c ∈ twistedCentralizer (MonoidHom.id (∀ i, G i)) γ, ω c = 1)
    (h' : ∀ i, ∀ c ∈ twistedCentralizer (MonoidHom.id (G i)) (γ i), ω' i c = 1)
    (hint : ∀ i (f : SchwartzBruhat (G i)),
      Integrable (weightedOrbitFunction (ω' i) (γ i) (h' i) f) (ν' i))
    (Ψ : SchwartzBruhat (∀ i, G i)) :
    Integrable (weightedOrbitFunction ω γ h Ψ) ν := by
  have hspan : Ψ ∈ Submodule.span ℂ (Set.range (SchwartzBruhat.piTensor (X := G))) := by
    rw [SchwartzBruhat.span_piTensor]
    exact Submodule.mem_top
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    change Integrable (weightedOrbitFunction ω γ h (fun x => ∏ i, f i (x i))) ν
    rw [weightedOrbitFunction_pi γ ω ω' hω h h']
    exact integrable_comp_piCentralizerQuotientHomeomorph γ ν ν' he _ fun i => hint i (f i)
  | zero =>
    have heq : weightedOrbitFunction ω γ h (⇑(0 : SchwartzBruhat (∀ i, G i))) = 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => exact mul_zero _
    rw [heq]
    exact integrable_zero _ _ _
  | add x y _ _ hx hy =>
    have heq : weightedOrbitFunction ω γ h (⇑(x + y)) =
        weightedOrbitFunction ω γ h x + weightedOrbitFunction ω γ h y := by
      funext q
      induction q using Quotient.inductionOn with
      | h z => exact mul_add _ _ _
    rw [heq]
    exact hx.add hy
  | smul a x _ hx =>
    have heq : weightedOrbitFunction ω γ h (⇑(a • x)) =
        a • weightedOrbitFunction ω γ h x := by
      funext q
      induction q using Quotient.inductionOn with
      | h z => exact mul_left_comm _ _ _
    rw [heq]
    exact hx.smul a

end Measures

end Langlands.TraceFormula
