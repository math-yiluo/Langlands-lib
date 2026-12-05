import Langlands.TraceFormula.FullFactorTwistedOrbital
import Langlands.TraceFormula.AbstractSimpleWeightedStatement

/-!
# Weighted orbital integrals as ordinary orbital integrals, and through a full direct factor

For a character `ω` of a group `G` trivial on the centralizer `C_δ` of `δ`, the value `ω(x)` is a
function of the conjugate `x⁻¹ δ x`. So the weighted orbital integrand `x ↦ ω(x) f(x⁻¹ δ x)` is
the ordinary orbital integrand of the function `orbitWeight ω δ f`, equal to `ω(x) f(x⁻¹ δ x)` at
`x⁻¹ δ x` and to `0` off the orbit (`weightedOrbitalIntegral_eq_orbitalIntegral_orbitWeight`).

For an isomorphism of topological groups `D : A × Y ≃ₜ* X`, `weightedOrbitalIntegral_fullFactor`
transports the integral at `D (1, δ)` to `Y` with the restricted function and character, assuming
the character is trivial on the centralizer of `D (1, δ)` and the quotient measures correspond.
The Fubini identity `weightedOrbitalIntegral_average_fullFactor` exchanges the average over `A`
and the weighted orbital integral under the hypotheses in its declaration and companion.
See `WeightedOrbitalFullFactor.md`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open Langlands.QuotientIntegration

set_option linter.unusedSectionVars false

namespace Langlands.TraceFormula

section OrbitWeight

variable {G : Type*} [Group G]

open Classical in
/-- The function equal to `ω(x) f(x⁻¹ δ x)` at the conjugate `x⁻¹ δ x` (for one chosen `x`) and
to `0` off the conjugacy class of `δ`. When `ω` is trivial on the centralizer of `δ` the value
does not depend on the chosen `x` (`orbitWeight_conj`). -/
def orbitWeight (ω : G →* Circle) (δ : G) (f : G → ℂ) : G → ℂ := fun g =>
  if h : ∃ x : G, x⁻¹ * δ * x = g then (ω h.choose : ℂ) * f g else 0

theorem orbitWeight_conj (ω : G →* Circle) (δ : G)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, ω c = 1) (f : G → ℂ) (x : G) :
    orbitWeight ω δ f (x⁻¹ * δ * x) = (ω x : ℂ) * f (x⁻¹ * δ * x) := by
  have h : ∃ y : G, y⁻¹ * δ * y = x⁻¹ * δ * x := ⟨x, rfl⟩
  rw [orbitWeight, dite_eq_left_of_eq_true (eq_true h)]
  congr 2
  set y := h.choose with hy
  have hyx : y⁻¹ * δ * y = x⁻¹ * δ * x := h.choose_spec
  have hc : y * x⁻¹ ∈ twistedCentralizer (MonoidHom.id G) δ := by
    rw [mem_twistedCentralizer, MonoidHom.id_apply]
    calc (y * x⁻¹)⁻¹ * δ * (y * x⁻¹) = x * (y⁻¹ * δ * y) * x⁻¹ := by group
      _ = δ := by rw [hyx]; group
  have h1 := hω _ hc
  rw [map_mul, map_inv, mul_inv_eq_one] at h1
  exact h1

theorem orbitWeight_eq_zero_of_not_mem (ω : G →* Circle) (δ : G) (f : G → ℂ) (g : G)
    (hg : ∀ x : G, x⁻¹ * δ * x ≠ g) : orbitWeight ω δ f g = 0 := by
  have hn : ¬ ∃ x : G, x⁻¹ * δ * x = g := fun ⟨x, hx⟩ => hg x hx
  rw [orbitWeight, dite_eq_right_of_eq_false (eq_false hn)]

/-- An orbital integral depends only on the values of the function on the conjugacy class. -/
theorem orbitalIntegral_congr_conj (δ : G)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))) {f g : G → ℂ}
    (h : ∀ x : G, f (x⁻¹ * δ * x) = g (x⁻¹ * δ * x)) :
    orbitalIntegral δ ν f = orbitalIntegral δ ν g := by
  unfold orbitalIntegral twistedOrbitalIntegral
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x => simpa only [twistedOrbitFunction_mk, MonoidHom.id_apply] using h x

/-- A weighted orbital integral is the ordinary orbital integral of the orbit-weighted
function. -/
theorem weightedOrbitalIntegral_eq_orbitalIntegral_orbitWeight (ω : G →* Circle) (δ : G)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, ω c = 1)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))) (f : G → ℂ) :
    weightedOrbitalIntegral ω δ hω ν f = orbitalIntegral δ ν (orbitWeight ω δ f) := by
  unfold weightedOrbitalIntegral orbitalIntegral twistedOrbitalIntegral
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    simp only [weightedOrbitFunction_mk, twistedOrbitFunction_mk, MonoidHom.id_apply,
      orbitWeight_conj ω δ hω f x]

end OrbitWeight

section FullFactor

variable {A Y X : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  (D : A × Y ≃ₜ* X) (δ : Y) (δX : X) (hδ : δX = D (1, δ))

/-- The isomorphism `D` acts on the trivial twists factorwise. -/
theorem fullFactor_id_comm (a : A) (y : Y) :
    MonoidHom.id X (D (a, y)) = D (a, MonoidHom.id Y y) := rfl

include hδ in
/-- The image of the centralizer of `δ` in `Y` lies in the centralizer of `D (1, δ)`. -/
theorem fullFactor_mem_centralizer {c : Y} (hc : c ∈ twistedCentralizer (MonoidHom.id Y) δ) :
    D (1, c) ∈ twistedCentralizer (MonoidHom.id X) δX := by
  rw [mem_twistedCentralizer_fullFactor D (MonoidHom.id X) (MonoidHom.id Y)
    (fullFactor_id_comm D) δ δX hδ]
  exact Subgroup.mem_prod.mpr ⟨Subgroup.one_mem _, hc⟩

/-- The restriction of a character of `X` along `y ↦ D (1, y)`. -/
def fullFactorWeight (ω : X →* Circle) : Y →* Circle :=
  ω.comp (D.toMonoidHom.comp (MonoidHom.inr A Y))

@[simp] theorem fullFactorWeight_apply (ω : X →* Circle) (y : Y) :
    fullFactorWeight D ω y = ω (D (1, y)) := rfl

include hδ in
theorem fullFactorWeight_trivial (ω : X →* Circle)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id X) δX, ω c = 1) :
    ∀ c ∈ twistedCentralizer (MonoidHom.id Y) δ, fullFactorWeight D ω c = 1 :=
  fun _ hc => hω _ (fullFactor_mem_centralizer D δ δX hδ hc)

/-- The weighted orbital integral at `δX = D (1, δ)` in `X` is the weighted orbital integral at
`δ` in `Y` of the restriction along `y ↦ D (1, y)`, for the restricted character and the
transported quotient measure. -/
theorem weightedOrbitalIntegral_fullFactor
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id Y) δ))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id Y) δ))]
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id X) δX))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id X) δX))]
    (ω : X →* Circle) (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id X) δX, ω c = 1)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id Y) δ))) (F : X → ℂ) :
    weightedOrbitalIntegral ω δX hω
        (Measure.map (fullFactorOrbitQuotient D (MonoidHom.id X) (MonoidHom.id Y)
          (fullFactor_id_comm D) δ δX hδ) ν) F =
      weightedOrbitalIntegral (fullFactorWeight D ω) δ
        (fullFactorWeight_trivial D δ δX hδ ω hω) ν (fun y => F (D (1, y))) := by
  rw [weightedOrbitalIntegral_eq_orbitalIntegral_orbitWeight,
    weightedOrbitalIntegral_eq_orbitalIntegral_orbitWeight]
  change twistedOrbitalIntegral (MonoidHom.id X) δX _ _ = _
  rw [twistedOrbitalIntegral_fullFactor]
  apply orbitalIntegral_congr_conj
  intro x
  have hconj : D (1, x⁻¹ * δ * x) = (D (1, x))⁻¹ * δX * D (1, x) := by
    rw [hδ, ← map_inv, ← map_mul, ← map_mul]
    simp
  rw [hconj, orbitWeight_conj ω δX hω, orbitWeight_conj _ δ
    (fullFactorWeight_trivial D δ δX hδ ω hω), fullFactorWeight_apply, ← hconj]

end FullFactor

section Fubini

variable {A Y X : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  (D : A × Y ≃ₜ* X) (δ : Y)
  [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
  [SecondCountableTopology A] [SecondCountableTopology Y]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id Y) δ))]
  [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id Y) δ))]

include D in
/-- Let `Y` be Hausdorff, locally compact and σ-compact, with `A` and `Y` second countable.
Give `A`, `X` and the centralizer quotient their Borel measurable structures. For a closed class,
a continuous character `ω` of `Y` trivial on the centralizer, and a continuous compactly
supported `F` on `X`, the weighted orbital integral of the `A`-average of `F` is the
`A`-average of the weighted orbital integrals under the stated measure hypotheses. -/
theorem weightedOrbitalIntegral_average_fullFactor
    (hClosed : IsClosed (Set.range fun y : Y => twistedConj (MonoidHom.id Y) y δ))
    (ω : Y →* Circle) (hωc : Continuous ω)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id Y) δ, ω c = 1)
    (αA : Measure A) [SigmaFinite αA] [IsFiniteMeasureOnCompacts αA]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id Y) δ)))
    [IsFiniteMeasureOnCompacts ν] [SFinite ν] (F : X → ℂ) (hF : Continuous F)
    (hFc : HasCompactSupport F) :
    weightedOrbitalIntegral ω δ hω ν (fun y => ∫ a, F (D (a, y)) ∂αA) =
      ∫ a, weightedOrbitalIntegral ω δ hω ν (fun y => F (D (a, y))) ∂αA := by
  have horb := isClosedEmbedding_twistedOrbitFunction_id (MonoidHom.id Y) continuous_id δ hClosed
  let orb := twistedOrbitFunction (MonoidHom.id Y) δ (id : Y → Y)
  let w := weightedOrbitFunction ω δ hω (fun _ => (1 : ℂ))
  have hfun : ∀ (g : Y → ℂ) (q : LeftQuotient (twistedCentralizer (MonoidHom.id Y) δ)),
      weightedOrbitFunction ω δ hω g q = w q * g (orb q) := by
    intro g q
    induction q using Quotient.inductionOn with
    | h y => simp [w, orb]
  have hwc : Continuous w := by
    apply (leftQuotient_isOpenQuotientMap _).isQuotientMap.continuous_iff.mpr
    change Continuous (fun y : Y => (ω y : ℂ) * 1)
    exact (continuous_subtype_val.comp hωc).mul continuous_const
  have hwb : ∀ q, ‖w q‖ ≤ 1 := by
    intro q
    induction q using Quotient.inductionOn with
    | h y => simp [w]
  unfold weightedOrbitalIntegral
  simp_rw [hfun]
  have hg : IsClosedEmbedding
      (fun p : LeftQuotient (twistedCentralizer (MonoidHom.id Y) δ) × A => D (p.2, orb p.1)) :=
    D.toHomeomorph.isClosedEmbedding.comp
      ((Homeomorph.prodComm _ _).isClosedEmbedding.comp (horb.prodMap IsClosedEmbedding.id))
  have hint : Integrable (Function.uncurry fun (q : LeftQuotient (twistedCentralizer
      (MonoidHom.id Y) δ)) (a : A) => F (D (a, orb q))) (ν.prod αA) :=
    (hF.comp hg.continuous).integrable_of_hasCompactSupport (hFc.comp_isClosedEmbedding hg)
  have hint' : Integrable (Function.uncurry fun (q : LeftQuotient (twistedCentralizer
      (MonoidHom.id Y) δ)) (a : A) => w q * F (D (a, orb q))) (ν.prod αA) :=
    hint.bdd_mul (f := fun p : LeftQuotient (twistedCentralizer (MonoidHom.id Y) δ) × A => w p.1)
      (c := 1)
      (hwc.comp continuous_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hwb p.1)
  have hL : ∀ q, w q * ∫ a, F (D (a, orb q)) ∂αA = ∫ a, w q * F (D (a, orb q)) ∂αA :=
    fun q => (integral_const_mul _ _).symm
  simp_rw [hL]
  exact integral_integral_swap hint'

end Fubini

end Langlands.TraceFormula
