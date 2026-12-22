import Langlands.TraceFormula.GeometricKernel.ClassStability
import Langlands.TraceFormula.GeometricKernel.RadicalSemisimple
import Langlands.TraceFormula.GeometricKernel.StructureProof

/-! # Class stability from conjugacy of quasi-semisimple parts along the radical

`classStability_of_radicalSemisimpleConjugacy` derives `Adelic.ClassStabilityStatement`
from `RadicalSemisimpleConjugacyStatement`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global AdelicGroupPoints ArthurTruncation TwistedParabolic

section Classes

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The principal map from rational points to adelic points is injective. -/
theorem principal_injective [IsAffine G.X.left] : Function.Injective (principal F G) :=
  fun _ _ h => basePointEquiv.injective (rational_injective F G h)

/-- A principal point lies in the coarse class of `s` exactly when a twisted
conjugate of `s` is a quasi-semisimple part of the rational point. -/
theorem principal_mem_coarseClass_iff [IsAffine G.X.left] (θ : G ≅ G)
    (s d : rationalPoints G) :
    principal F G d ∈ coarseClass θ s ↔
      ∃ g : rationalPoints G, IsSemisimplePart θ d (g⁻¹ * s * rationalPoints.mapEquiv θ g) := by
  constructor
  · rintro ⟨d', g, h, hs⟩
    obtain rfl := principal_injective h
    exact ⟨g, hs⟩
  · rintro ⟨g, hs⟩
    exact ⟨d, g, rfl, hs⟩

/-- Two rational points whose quasi-semisimple parts are twisted conjugate lie in
the same coarse classes, when quasi-semisimple parts are unique. -/
theorem principal_mem_coarseClass_iff_of_conj [IsAffine G.X.left] (θ : G ≅ G)
    (huniq : ∀ x a a' : rationalPoints G,
      IsSemisimplePart θ x a → IsSemisimplePart θ x a' → a = a')
    {s₀ d d' s s' r : rationalPoints G} (hs : IsSemisimplePart θ d s)
    (hs' : IsSemisimplePart θ d' s') (hr : s' = r⁻¹ * s * rationalPoints.mapEquiv θ r) :
    principal F G d' ∈ coarseClass θ s₀ ↔ principal F G d ∈ coarseClass θ s₀ := by
  rw [principal_mem_coarseClass_iff, principal_mem_coarseClass_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g * r⁻¹, ?_⟩
    have h₁ : s' = g⁻¹ * s₀ * rationalPoints.mapEquiv θ g := huniq _ _ _ hs' hg
    have h₂ : s = r * s' * (rationalPoints.mapEquiv θ r)⁻¹ := by
      rw [hr]
      group
    have e : s = (g * r⁻¹)⁻¹ * s₀ * rationalPoints.mapEquiv θ (g * r⁻¹) := by
      rw [h₂, h₁, map_mul, map_inv]
      group
    rw [e] at hs
    exact hs
  · rintro ⟨g, hg⟩
    refine ⟨g * r, ?_⟩
    have h₁ : s = g⁻¹ * s₀ * rationalPoints.mapEquiv θ g := huniq _ _ _ hs hg
    have e : s' = (g * r)⁻¹ * s₀ * rationalPoints.mapEquiv θ (g * r) := by
      rw [hr, h₁, map_mul]
      group
    rw [e] at hs'
    exact hs'

end Classes

/-- `ClassStabilityStatement` follows from `RadicalSemisimpleConjugacyStatement`. -/
theorem classStability_of_radicalSemisimpleConjugacy
    (h : RadicalSemisimpleConjugacyStatement) : ClassStabilityStatement := by
  intro hJ F _ _ G _ _ hG T i _ hi ν hν θ hθ b hb I J o p hp r
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hJs : roots b.perm I ⊆ simpleRelativeRoots i ν := roots_subset b.perm I
  obtain ⟨-, -, hU⟩ := hb _ hJs
  rw [image_roots] at hU
  obtain ⟨s₀, -, ho⟩ := o.property
  obtain ⟨q, hq, rfl⟩ := (mem_parabolic_iff i ν J p).1 hp
  obtain ⟨q', hq', hr⟩ := (mem_lattice_iff i ν J r.val).1 r.property
  rw [← hr, adelicPointsIso_rational, ← ho]
  have hpd : principal F G (basePointEquiv.symm q) = rational F G q := by
    change rational F G (basePointEquiv (basePointEquiv.symm q)) = _
    rw [MulEquiv.apply_symm_apply]
  have hpn : principal F G (basePointEquiv.symm (q' ≫ θ.hom.hom.hom)) =
      rational F G (q' ≫ θ.hom.hom.hom) := by
    change rational F G (basePointEquiv (basePointEquiv.symm (q' ≫ θ.hom.hom.hom))) = _
    rw [MulEquiv.apply_symm_apply]
  rw [← hpd, ← hpn, ← map_mul]
  have hdP : basePointEquiv.symm q ∈ standardParabolicPoints i ν J :=
    (standardParabolic i ν J).comp_mem _ hq
  have hnU : basePointEquiv.symm (q' ≫ θ.hom.hom.hom) ∈ standardUnipotentPoints i ν J := by
    have h₁ := (comp_mem_radical_iff i ν J θ hU q').2 hq'
    rw [radical_eq] at h₁
    exact (standardUnipotent i ν J).comp_mem _ h₁
  obtain ⟨hE, -, -⟩ := hJ F G hG θ
  have huniq : ∀ x a a' : rationalPoints G,
      IsSemisimplePart θ x a → IsSemisimplePart θ x a' → a = a' :=
    fun x _ _ ha ha' => (hE x).unique ha ha'
  obtain ⟨s, hs⟩ := (hE (basePointEquiv.symm q)).exists
  obtain ⟨t, ht⟩ := (hE (basePointEquiv.symm q * basePointEquiv.symm (q' ≫ θ.hom.hom.hom))).exists
  obtain ⟨r₀, -, hr₀⟩ := h hJ F G hG T i hi ν hν θ hθ b hb I _ hdP _ hnU s t hs ht
  exact principal_mem_coarseClass_iff_of_conj θ huniq hs ht hr₀

end Langlands.TraceFormula.GeometricKernel.Adelic
