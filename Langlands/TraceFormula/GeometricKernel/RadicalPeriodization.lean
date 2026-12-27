import Langlands.TraceFormula.GeometricKernel.RadicalDefect
import Langlands.TraceFormula.GeometricKernel.RadicalDecayProof
import Langlands.Global.AdelicNestedRadicalHaar
import Langlands.Analysis.Local.QuotientWeilKernel
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Periodization of twisted conjugation over a radical lattice -/

noncomputable section

open MeasureTheory ProbabilityTheory Topology CategoryTheory AlgebraicGeometry
open scoped ProbabilityTheory

namespace Langlands.TraceFormula.GeometricKernel

open Global QuotientIntegration

section Periodization

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] (Λ : Subgroup H)
  [BorelSpace (LeftCosetSpace Λ)]
  {dn : Measure H} [IsFiniteMeasureOnCompacts dn] {dq : Measure (LeftCosetSpace Λ)}

/-- Periodizing an integrable function over a discrete subgroup. The series is
absolutely convergent for every representative of almost every coset. -/
theorem integral_periodization (hΛ : IsDiscrete (Λ : Set H))
    (hw : IsCompatible Λ dn Measure.count dq) {f : H → ℂ} (hf : Integrable f dn) :
    (∀ᵐ q ∂dq, ∀ x : H, LeftCosetSpace.mk Λ x = q →
      Summable fun r : Λ => f (r.val * x)) ∧
    Integrable (LeftCosetSpace.automorphize Λ f) dq ∧
    (∫ q, LeftCosetSpace.automorphize Λ f q ∂dq) = ∫ n, f n ∂dn := by
  have : Countable Λ := LeftCosetSpace.countable_of_isDiscrete Λ hΛ
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure Λ) :=
    LeftCosetSpace.isFiniteMeasureOnCompacts_count Λ hΛ
  have hc := Λ.isClosed_of_isDiscrete hΛ
  let κ := orbitKernel Λ hc Measure.count
  have h : Integrable f ((κ ∘ₖ Kernel.const Unit dq) ()) := by
    rw [← Measure.comp_eq_comp_const_apply, orbitKernel_comp Λ hc Measure.count dn dq hw]
    exact hf
  have ha : ∀ᵐ q ∂dq, Integrable f (κ q) := by simpa using h.ae_of_comp
  have hi : Integrable (fun q => ∫ x, f x ∂κ q) dq := by simpa using h.integral_comp
  have he := Kernel.integral_comp h
  rw [← Measure.comp_eq_comp_const_apply, orbitKernel_comp Λ hc Measure.count dn dq hw,
    Kernel.const_apply] at he
  have hemb (x : H) : MeasurableEmbedding (fun r : Λ => r.val * x) :=
    ((Homeomorph.mulRight x).isClosedEmbedding.comp hc.isClosedEmbedding_subtypeVal).measurableEmbedding
  have hsum : ∀ᵐ q ∂dq, ∀ x : H, LeftCosetSpace.mk Λ x = q →
      Integrable (fun r : Λ => f (r.val * x)) Measure.count := by
    filter_upwards [ha] with q hq x hx
    rw [← hx] at hq
    exact (hemb x).integrable_map_iff.mp hq
  have hav : (fun q => ∫ x, f x ∂κ q) =ᵐ[dq] LeftCosetSpace.automorphize Λ f := by
    filter_upwards [hsum] with q hq
    obtain ⟨x,rfl⟩ := LeftCosetSpace.mk_surjective Λ q
    change (∫ y, f y ∂(Measure.count.map fun r : Λ => r.val * x)) = _
    rw [(hemb x).integral_map, LeftCosetSpace.automorphize_mk]
    simpa only [count_real_singleton, one_smul] using integral_countable (hq x rfl)
  refine ⟨?_, hi.congr hav, (integral_congr_ae hav.symm).trans he.symm⟩
  filter_upwards [hsum] with q hq x hx
  exact (integrable_count_iff.mp (hq x hx)).of_norm

end Periodization

section Conjugation

variable {A : Type*} [Group A] (N : Subgroup A) (Λ : Subgroup N)

/-- The periodized twisted conjugation row based at a Levi element `m`. -/
def conjugationRow (θ : A ≃* A) (m : A) (f : A → ℂ) : LeftCosetSpace Λ → ℂ :=
  LeftCosetSpace.automorphize Λ (fun n => f (n.val⁻¹ * m * θ n.val))

variable [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A] [LocallyCompactSpace N] [BorelSpace (LeftCosetSpace Λ)]
  {dn : Measure N} [IsFiniteMeasureOnCompacts dn] {dq : Measure (LeftCosetSpace Λ)}

theorem integral_conjugationRow (hΛ : IsDiscrete (Λ : Set N))
    (hw : IsCompatible Λ dn Measure.count dq) (θ : A ≃* A) (m : A)
    (D : N → N) (hD : ∀ x, (D x).val * m = x.val⁻¹ * m * θ x.val)
    (hp : MeasurePreserving D dn dn) (f : A → ℂ)
    (hf : Integrable (fun n : N => f (n.val * m)) dn) :
    (∀ᵐ q ∂dq, ∀ x : N, LeftCosetSpace.mk Λ x = q →
      Summable fun r : Λ => f ((r.val * x).val⁻¹ * m * θ (r.val * x).val)) ∧
    Integrable (conjugationRow N Λ θ m f) dq ∧
    (∫ q, conjugationRow N Λ θ m f q ∂dq) = ∫ n : N, f (n.val * m) ∂dn := by
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology (N : Set A)
  have h := hp.integrable_comp_of_integrable hf
  have he : (∫ x : N, f ((D x).val * m) ∂dn) = ∫ n : N, f (n.val * m) ∂dn := by
    have hm : AEStronglyMeasurable (fun n : N => f (n.val * m)) (dn.map D) := by
      rw [hp.map_eq]
      exact hf.1
    exact (integral_map hp.measurable.aemeasurable hm).symm.trans (by rw [hp.map_eq])
  simp only [Function.comp_def, hD] at h he
  obtain ⟨hs,hi,he'⟩ := integral_periodization Λ hΛ hw h
  exact ⟨hs, hi, he'.trans he⟩

end Conjugation

namespace Adelic

open GroupScheme TwistedParabolic
  AdelicGroupPoints AdelicSubgroupPoints
open scoped CategoryTheory.MonObj

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} {θ : G ≅ G} (b : BasedAction i ν θ) (I : Index b.perm)
  (hG : IsConnectedReductive G)
  [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  {m s : GroupScheme.rationalPoints G} (hm : m ∈ standardLeviPoints i ν (roots b.perm I))
  (hs : IsSemisimplePart θ m s) (hC : radicalCentralizer b I s = ⊥)

attribute [local instance] RadicalDecayProof.isClosed_radical

local notation "J" => roots b.perm I
local notation "U" => unipotent i ν J
local notation "Λ" => lattice i ν J
local notation "dn" => normalizedHaarMeasure F G (radical i ν J)
local notation "dq" => normalizedRationalQuotientHaarMeasure F G (radical i ν J)
local notation "a" => principal F G m
local notation "τ" => adelicPointsIso F θ

include hG hi hν hm hs hC in
set_option maxHeartbeats 1000000 in
/-- The normalized integral of the periodized twisted conjugation row in a regular slice. -/
theorem integral_regular_conjugationRow (f : AdelicGroupPoints F G → ℂ)
    (hf : Integrable (fun n : U => f (n.val * a)) dn) :
    (∀ᵐ q ∂dq, ∀ x : U, LeftCosetSpace.mk Λ x = q →
      Summable fun r : Λ => f ((r.val * x).val⁻¹ * a * τ (r.val * x).val)) ∧
    Integrable (conjugationRow U Λ (τ).toMulEquiv a f) dq ∧
    (∫ q, conjugationRow U Λ (τ).toMulEquiv a f q ∂dq) = ∫ n : U, f (n.val * a) ∂dn := by
  have := RadicalDecayProof.compactSpace_radical i ν hG hi hν (roots_subset b.perm I)
  have : LocallyCompactSpace U := (RadicalDecayProof.isClosed_radical i ν J).locallyCompactSpace
  have : BorelSpace (LeftCosetSpace Λ) := rationalQuotientBorelSpace F G (radical i ν J)
  have : (dn).IsHaarMeasure := isHaarMeasure_normalizedHaarMeasure (radical i ν J)
  have : (Measure.haar : Measure U).IsMulRightInvariant :=
    haar_isMulRightInvariant_of_compactRationalQuotient F G (radical i ν J)
  obtain ⟨D, hD, hp⟩ := exists_measurePreserving_radicalAction b I hG hi hν hm hs hC dn
  exact integral_conjugationRow U Λ (isDiscrete_rationalSubgroup F G (radical i ν J))
    (normalizedRationalQuotientHaarMeasure_isCompatible F G (radical i ν J))
    (τ).toMulEquiv a D hD hp f hf

end Adelic

end Langlands.TraceFormula.GeometricKernel
