import Langlands.TraceFormula.Ordinary.DiscreteInput
import Langlands.Stabilization.Ordinary.Spectral.AdelicDiscrete

/-! # The two ordinary character expansions on adelic tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.Stabilization.Ordinary.Spectral

namespace Langlands.TraceFormula.Ordinary

universe w
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  RationalTest.torus_affine componentAffineHom componentFintype DiscreteComponent.haar
  centralFiniteType centralClosed

theorem DiscreteComponent.normOne_expansion
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : DiscreteComponent.{w} F H) (t : ℝ) (g : C.A.D.normOne) (he : C.Estimated t g) :
    HasSum (fun π : C.data.family.support (C.data.atRadius t) =>
      C.data.aDisc π.val * π.val.character C.dg g.val) (C.data.trace t C.dg g.val) :=
  C.data.family.expansion_support (C.data.atRadius t) C.dg g.val he

namespace DiscreteSystem

variable (D : DiscreteSystem.{w} G) (t : ℝ)

/-- All nonzero discrete coefficients at the given radius, before fixing
the character on the central torus. -/
abbrev NormOneSupport :=
  Σ i, (D.component i).data.family.support ((D.component i).data.atRadius t)

theorem mem_normOneSupport (π : DiscreteClass G) :
    π.2 ∈ (D.component π.1).data.family.support ((D.component π.1).data.atRadius t) ↔
      π.2 ∈ (D.component π.1).data.atRadius t ∧ aDisc D π ≠ 0 := Iff.rfl

/-- The sum of the unprojected traces over the connected components. -/
def normOneTrace (g : D.Lifts) : ℂ :=
  ∑ i, (D.component i).data.trace t (D.component i).dg (g i).val

def normOneValue (π : DiscreteClass G) (g : D.Lifts) : ℂ :=
  π.2.character (D.component π.1).dg (g π.1).val

private theorem hasSum_components {I : Type} [Fintype I] {S : I → Type*}
    (a : (Σ i, S i) → ℂ) (b : I → ℂ) (hs : ∀ i, HasSum (fun j => a ⟨i, j⟩) (b i)) :
    HasSum a (∑ i, b i) := by
  refine (hasSum_fintype b).sigma_of_hasSum hs (Summable.of_norm ?_)
  exact (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr
    ⟨fun i => (hs i).summable.norm, (hasSum_fintype _).summable⟩

namespace IsStandardAtInfinity

variable {D t} (h : D.IsStandardAtInfinity)

include h in
theorem traceable_normOne (g : D.Lifts) (π : D.NormOneSupport t) :
    π.2.val.Traceable (D.component π.1).dg (g π.1).val :=
  (D.component π.1).data.family.traceable _ _ _ (h.estimatedLift t g π.1) π.2

include h in
theorem normOne_expansion (t : ℝ) (g : D.Lifts) :
    HasSum (fun π : D.NormOneSupport t =>
      aDisc D ⟨π.1, π.2.val⟩ * D.normOneValue ⟨π.1, π.2.val⟩ g) (D.normOneTrace t g) :=
  hasSum_components _ _ fun i =>
    (D.component i).normOne_expansion t (g i) (h.estimatedLift t g i)

include h in
theorem normOneValue_add (π : D.NormOneSupport t) (f g : D.Lifts) :
    D.normOneValue ⟨π.1, π.2.val⟩ (f + g) =
      D.normOneValue ⟨π.1, π.2.val⟩ f + D.normOneValue ⟨π.1, π.2.val⟩ g := by
  exact π.2.val.character_add (D.component π.1).dg (f π.1).val (g π.1).val
    (h.traceable_normOne f π) (h.traceable_normOne g π)

include h in
theorem normOneValue_smul (π : D.NormOneSupport t) (c : ℂ) (f : D.Lifts) :
    D.normOneValue ⟨π.1, π.2.val⟩ (c • f) = c * D.normOneValue ⟨π.1, π.2.val⟩ f := by
  exact π.2.val.character_smul (D.component π.1).dg (f π.1).val c (h.traceable_normOne f π)

/-- Linear form on the full norm-one Hecke space, with no level chosen. -/
def normOneDistribution (h : D.IsStandardAtInfinity) (t : ℝ) : D.Lifts →ₗ[ℂ] ℂ where
  toFun := D.normOneTrace t
  map_add' f g := by
    refine (h.normOne_expansion t (f + g)).unique ?_
    refine ((h.normOne_expansion t f).add (h.normOne_expansion t g)).congr_fun fun π => ?_
    rw [h.normOneValue_add π f g, mul_add]
  map_smul' c f := by
    refine (h.normOne_expansion t (c • f)).unique ?_
    refine ((h.normOne_expansion t f).mul_left c).congr_fun fun π => ?_
    rw [h.normOneValue_smul π c f, mul_left_comm]

/-- The central linear form on all projected adelic tests. The level
serves only to obtain a cofinal family for the linearity proof. -/
def adelicDistribution (h : D.IsStandardAtInfinity) (L : D.Level) (t : ℝ) :
    AdelicDiscrete.Tests D →ₗ[ℂ] ℂ :=
  AdelicDiscrete.distribution L (t := t) (fun M _ => h.estimated M t)

theorem adelicDistribution_eq (L M : D.Level) (t : ℝ) :
    h.adelicDistribution L t = h.adelicDistribution M t := by
  ext
  rfl

theorem adelic_extend (L M : D.Level) (t : ℝ) (f : M.Tests) :
    h.adelicDistribution L t (AdelicDiscrete.extend M f) = discreteAt D M t f := rfl

theorem adelic_expansion (L : D.Level) (t : ℝ) (f : AdelicDiscrete.Tests D) :
    HasSum (fun π : D.Support t =>
      aDisc D (D.tag π) * AdelicDiscrete.character D (D.tag π) f)
      (h.adelicDistribution L t f) := by
  obtain ⟨_, M, _, _, g, rfl⟩ := (AdelicDiscrete.eventually_range L f).exists
  exact h.expansion M t g

theorem adelic_expansion_all (L : D.Level) (t : ℝ) (f : AdelicDiscrete.Tests D) :
    HasSum (fun π : D.Fibre t =>
      aDisc D ⟨π.1, π.2.val⟩ * AdelicDiscrete.character D ⟨π.1, π.2.val⟩ f)
      (h.adelicDistribution L t f) :=
  AdelicDiscrete.expansion L (fun M _ => h.estimated M t) f

end IsStandardAtInfinity
end DiscreteSystem

namespace DiscreteInput

variable {Z : GlobalCentralTorus G} (I : DiscreteInput Z)

/-- Simultaneous translation through the common central embeddings. -/
def translate (z : normOneSubgroup F Z.Z.toGrp) : I.system.Lifts →ₗ[ℂ] I.system.Lifts :=
  LinearMap.piMap fun i => (I.coordinates i).tests.translate (I.coordinates i).smooth
    (CentralTorus.kernelEquiv (Z.embed i) Z.induced.isTorus (Z.central i) z).val
    (fun x => commute_of_mem_center (Z.central i _ z.val) x)

theorem sum_integrand (t : ℝ) (g : I.system.Lifts) (q : NormOneRationalQuotient F Z.Z.toGrp) :
    ∑ i, I.integrand t g i q =
      I.standard.normOneDistribution t (I.translate q.out g) * (I.ζ.character q.out.val : ℂ) := by
  change _ = I.system.normOneTrace t (I.translate q.out g) * _
  rw [DiscreteSystem.normOneTrace, Finset.sum_mul]
  rfl

theorem integrable_normOneDistribution (t : ℝ) (g : I.system.Lifts) :
    Integrable (fun q : NormOneRationalQuotient F Z.Z.toGrp =>
      I.standard.normOneDistribution t (I.translate q.out g) * (I.ζ.character q.out.val : ℂ))
        (CentralTorus.probability F Z.Z.toGrp) := by
  simp_rw [← I.sum_integrand t g]
  exact integrable_finsetSum _ fun i _ => I.integrable t g i

theorem adelic_integral (L : I.system.Level) (t : ℝ) (f : AdelicDiscrete.Tests I.system)
    (g : I.system.Lifts) (hl : ∀ i, (I.system.component i).A.project (g i) = (f i).val) :
    I.standard.adelicDistribution L t f =
      ∑ i, ∫ q, I.integrand t g i q ∂CentralTorus.probability F Z.Z.toGrp := by
  obtain ⟨_, M, _, _, u, rfl⟩ := (AdelicDiscrete.eventually_range L f).exists
  exact I.distribution_integral M t u g hl

theorem adelic_projection (L : I.system.Level) (t : ℝ) (f : AdelicDiscrete.Tests I.system)
    (g : I.system.Lifts) (hl : ∀ i, (I.system.component i).A.project (g i) = (f i).val) :
    I.standard.adelicDistribution L t f =
      ∫ q : NormOneRationalQuotient F Z.Z.toGrp,
        I.standard.normOneDistribution t (I.translate q.out g) * (I.ζ.character q.out.val : ℂ)
          ∂CentralTorus.probability F Z.Z.toGrp := by
  simp_rw [← I.sum_integrand t g]
  rw [integral_finsetSum _ (fun i _ => I.integrable t g i)]
  exact I.adelic_integral L t f g hl

theorem adelic_normalized (L : I.system.Level) (t : ℝ) (f : AdelicDiscrete.Tests I.system)
    (g : I.system.Lifts) (hl : ∀ i, (I.system.component i).A.project (g i) = (f i).val)
    (b : I.system.Profiles) :
    ∃ M : I.system.Level, DiscreteCoverage.Refines L M ∧
      I.standard.adelicDistribution L t f = ∑ i, (I.system.component i).normalizedAverage
        (M.levels i) M.finite (I.system.component i).data.coordinates (b i) t (g i) := by
  obtain ⟨_, M, _, hr, u, rfl⟩ := (AdelicDiscrete.eventually_range L f).exists
  exact ⟨M, hr, I.distribution_normalized M t u g hl b⟩

end DiscreteInput

end Langlands.TraceFormula.Ordinary
