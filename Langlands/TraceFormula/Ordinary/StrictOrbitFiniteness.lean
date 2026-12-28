import Langlands.TraceFormula.Ordinary.SeparatingRay

/-! Finiteness of orthonormal families from strict orbit bounds and convolution identities. -/


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj InnerProductSpace Classical TensorProduct
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.InfiniteAdelicGroupPoints

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete
open Langlands.Analysis.SeveralComplex

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅)) {d r a : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {rho : MatrixRepresentation G (Fin r)}

local notation "Δ" => simpleRelativeRoots i ν
local notation "Q" => NormOneRationalQuotient F G
local notation "mQ" => normOneRationalQuotientHaarMeasure F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "P₁" => canonicalNormOnePullback hG

open scoped Manifold
open Langlands.Analysis.Meromorphic

variable (atlas : NormOneLieAtlas F G hs a) (hcalc : AdelicDifferentialCommutator F G hs)
  (hr : 0 < r) (hrho : IsClosedSubgroup rho) (L : Subgroup (FiniteAdelicGroupPoints F G))

local notation "valAt" => fun R => UniformGrowthFrechetSpace.toFun F G rho hs hcalc hr hrho R L
local notation "H" => AdelicGroupPoints F G

variable (g : LocalFinitenessGroupDatum i ν) {I : Type}

local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "Idx" => Langlands.Global.StandardIndex F G i ν

/-- An expansion of the constant terms at *all* standard parabolics with common
length and degree, imposing strict step inequalities only at proper ones. -/
def StrictExpansion (b p : ℕ) (φ : H → ℂ) : Prop :=
  ∃ (lam : ∀ J : Idx, Fin b → ComplexCharacterParameter F ((𝓕).P J))
    (f : ∀ _ : Idx, Fin b → H → ℂ),
    (∀ J k, (𝓕).HasPolynomialOrbit J (lam J k) p (f J k)) ∧
    (∀ J, (𝓕).constantTerm J φ = ∑ k, f J k) ∧
    ∀ J, J ≠ (𝓕).top → ∀ k, StrictStepLabel hG hi hν g J (lam J k)

variable (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))

include D hK hρ in
/-- One extra place suffices to include the full group and is harmless also
for a vanishing proper constant term with an empty list. -/
theorem strictExpansion_of_proper {b p : ℕ} {φ : H → ℂ}
    (hφ : IsSquareIntegrableInducedForm K hKc rho hs hcalc
      ((𝓕).p (𝓕).top) ((𝓕).iU (𝓕).top) ((𝓕).l (𝓕).top) φ)
    (h : ∀ J : Idx, J ≠ (𝓕).top → StrictOrbitBound (𝓕) g J b p φ) :
    StrictExpansion hG hi hν g (b+1) p φ := by
  have hz (J : Idx) (lam : ComplexCharacterParameter F ((𝓕).P J)) :
      (𝓕).HasPolynomialOrbit J lam p 0 := by
    intro y
    exact ⟨0, Submodule.zero_mem _, fun x _ => by simp [StandardParabolicFamily.unnormalizedAction]⟩
  have hall (J : Idx) : ∃ (lam : Fin (b+1) → ComplexCharacterParameter F ((𝓕).P J))
      (f : Fin (b+1) → H → ℂ),
      (∀ k, (𝓕).HasPolynomialOrbit J (lam k) p (f k)) ∧
      (𝓕).constantTerm J φ = ∑ k, f k ∧
      (J ≠ (𝓕).top → ∀ k, StrictStepLabel hG hi hν g J (lam k)) := by
    by_cases hJ : J = (𝓕).top
    · subst J
      refine ⟨fun _ => 0, Fin.cons φ (fun _ => 0), ?_, ?_, fun hn => (hn rfl).elim⟩
      · intro k
        cases k using Fin.cases with
        | zero =>
          rw [Fin.cons_zero]
          apply (𝓕).hasPolynomialOrbit_of_degree_le _ (Nat.zero_le p)
          apply (𝓕).hasPolynomialOrbit_zero_of_positive_mul
          apply (𝓕).positive_mul_of_splitCentre_mul
          intro a ha x
          have he := hφ.2.1 a ha x
          rw [(𝓕).halfModulusParameter_top_eq_zero] at he
          exact he
        | succ k => rw [Fin.cons_succ]; exact hz _ _
      · simp [Fin.sum_univ_succ, (𝓕).constantTerm_top]
    obtain ⟨lam, f, hf, hsum, hl⟩ := h J hJ
    obtain ⟨c, hc⟩ := exists_strictStepLabel hG hi hν D hK hρ g J
    refine ⟨Fin.cons c lam, Fin.cons 0 f, ?_, ?_, ?_⟩
    · intro k
      cases k using Fin.cases with
      | zero => rw [Fin.cons_zero, Fin.cons_zero]; exact hz _ _
      | succ k => rw [Fin.cons_succ, Fin.cons_succ]; exact hf k
    · simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_add] using hsum
    · intro _ k
      cases k using Fin.cases with
      | zero => rw [Fin.cons_zero]; exact hc
      | succ k => rw [Fin.cons_succ]; exact fun α hα x hx he => hl α hα x hx he k
  choose lam f hf hs' hl using hall
  exact ⟨lam, f, hf, hs', hl⟩

include D hK hρ in
/-- Countable strict orbit families have varying constant terms along a
common positive direction. -/
theorem StrictOrbitFamily.varying [Countable I] {e : I → E}
    (h : StrictOrbitFamily (𝓕) g hcalc hr hrho L K hKc e) :
    ∃ v, (∀ β ∈ Δ, 0 < eval T β v) ∧ VaryingConstantTerms hG hi hν D K hs rho v e := by
  obtain ⟨R, k, b, p, u, B, hu, h⟩ := h
  have hex (j : I) : ∃ φ : H → ℂ,
      (𝓕).IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho (𝓕).top φ ∧
      (P₁ (e j) : Q → ℂ) =ᵐ[mQ] normOneRationalRestriction φ ∧
      StrictExpansion hG hi hν g (b+1) p φ := by
    obtain ⟨f, w, he, _, _, hφ, hproper⟩ := h j
    exact ⟨valAt R f, hφ.1, he, strictExpansion_of_proper hG hi hν D hK hρ hcalc g hKc hφ hproper⟩
  choose φ ha he hx using hex
  unfold StrictExpansion at hx
  choose lam f hf hsum hl using hx
  obtain ⟨v, hv, hv'⟩ := exists_separatingRay hG hi hν D hK hρ g lam hl
  exact ⟨v, hv, b+1, p, fun j => ⟨φ j, lam j, f j, ha j, he j, hf j, hsum j, hv' j⟩⟩

include D hK hρ atlas in
/-- A uniform bound on orbit lengths and degrees, strict step inequalities,
and uniform growth and convolution data imply finiteness. -/
theorem finite_of_strictOrbitFamily
    (hmax : IsMaximalCompactSubgroup F G K)
    (hKs : ∀ J : ArthurTruncation.StandardIndex hG hi ν,
      IsIwasawaCompact (Standard.parabolicHom i ν J.roots) K)
    (hpos : ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      IsSiegelAlgebraicSetup F G T i ν T₀ j → IsPositiveTorusCompatible F G T i ν T₀ j K)
    (ho : IsOpen (L : Set (FiniteAdelicGroupPoints F G)))
    (hc : IsCompact (L : Set (FiniteAdelicGroupPoints F G)))
    {e : I → E} (he : Orthonormal ℂ e)
    (h : StrictOrbitFamily (𝓕) g hcalc hr hrho L K hmax.1 e) : Finite I := by
  by_contra! hI
  let u := Infinite.natEmbedding I
  have h' : StrictOrbitFamily (𝓕) g hcalc hr hrho L K hmax.1 (e ∘ u) := by
    obtain ⟨R, k, b, p, f, B, hf, h⟩ := h
    exact ⟨R, k, b, p, f, B, hf, fun n => h (u n)⟩
  obtain ⟨v, hv, hdata⟩ := StrictOrbitFamily.varying hG hi hν D hK hρ hcalc hr hrho L g hmax.1 h'
  have hsys := StrictOrbitFamily.translationSystem (𝓕) g hcalc hr hrho L K hmax.1 h'
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ))
    (finite_of_boundedTranslationSystem hG hi hν D hK hρ atlas hcalc hr hrho L g hmax hKs hpos
      ho hc v hv (he.comp u u.injective) hdata hsys)

end Langlands.TraceFormula.Ordinary
