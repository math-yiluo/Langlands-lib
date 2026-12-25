import Langlands.TraceFormula.Ordinary.WeightedCharacter.AdaptedCompact
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSpecialPacketCompact
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRoundTripScalar
import Langlands.GroupScheme.Rational.CocharacterMaximalSplitTorusProof

/-! # Choosing compact subgroups for the two standard integrals -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.Plancherel Langlands.HarishChandraSchwartz
open Langlands.BruhatTits.SpecialCompact Langlands.BruhatTits.Iwasawa
open Langlands.Plancherel.DynamicOppositeStandardIntertwining
open Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u

set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}

private theorem adapted_of_products (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (ν : cocharacterLattice T) (hν : IsGenericCocharacter i ν)
    (K : OpenSubgroup (rationalPoints G)) (hK : SpecialCompactProperties F i ν K.toSubgroup)
    (hPK : DynamicParabolicProducts K.toSubgroup) : AdaptedAtTorus i K := by
  have product (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (g : rationalPoints G) :
      ∃ p : parabolic χ, ∃ k : K, g = (p : rationalPoints G) * (k : rationalPoints G) := by
    have h : g ∈ (parabolic χ : Set (rationalPoints G)) * (K : Set (rationalPoints G)) :=
      (hPK χ).1 ▸ Set.mem_univ g
    obtain ⟨p, hp, k, hk, hpk⟩ := h
    exact ⟨⟨p, hp⟩, ⟨k, hk⟩, hpk.symm⟩
  intro ξ
  let χ := CommGroupScheme.groupHom ξ ≫ i
  have hproj : ∀ (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
      (ζ : cocharacterLattice T), (CommGroupScheme.groupHom ζ ≫ i) = ψ →
      ∀ (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
        (p : parabolic ψ), (p : rationalPoints G) ∈ K →
        ((DynamicCommonLeviComposition.commonDecomposition χ ψ hψ).projection p :
          rationalPoints G) ∈ K := by
    intro ψ ζ hζ hψ
    subst ψ
    exact commonDecomposition_projection_mem_of_specialCompact hG hi hν hK χ ζ hψ
  exact ⟨⟨K, hK.2.1.1, product χ, product (Dynamic.inverseCocharacter χ),
    hproj χ ξ rfl rfl,
    hproj (Dynamic.inverseCocharacter χ) (-ξ) (groupHom_neg_comp_eq_oppositeCocharacter i ξ)
      (Dynamic.centralizer_inverseCocharacter χ)⟩, rfl⟩

private theorem common_compact (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (ν : cocharacterLattice T) (hν : IsGenericCocharacter i ν) :
    ∃ K : OpenSubgroup (rationalPoints G), WeakExpansion.IsSpecialVertexCompact ν hi K ∧
      ParabolicPointProductFamily i ν K.toSubgroup ∧ AdaptedAtTorus i K := by
  obtain ⟨K, _, hv, hp, _⟩ := hasSpecialPacketCompact hi ν hG hν
  refine ⟨K, hv, hp, adapted_of_products hG hi ν hν K ?_ hp.2.1⟩
  let : Mono i.hom.hom.left := hi.isSplitSubtorus.mono
  obtain ⟨_, _, _, _, _, _, hspecial, he⟩ := hv
  exact he ▸ hspecial

theorem adaptedCompact : AdaptedCompactStatement.{u} := by
  intro F _ _ _ _ G _ _ hG
  refine ⟨?_, fun {_ _} hi ν hν =>
    ⟨common_compact hG hi ν hν, adapted_of_products hG hi ν hν⟩⟩
  intro χ
  let := hG.smooth
  obtain ⟨T, i, ξ, hi, rfl⟩ := cocharacterMaximalSplitTorus F G χ
  obtain ⟨ν, hν⟩ := hi.isSplitSubtorus.1.exists_genericCocharacter i
  obtain ⟨_, _, _, h⟩ := common_compact hG hi ν hν
  exact ⟨(h ξ).choose⟩

end Langlands.TraceFormula.Ordinary.WeightedCharacter
