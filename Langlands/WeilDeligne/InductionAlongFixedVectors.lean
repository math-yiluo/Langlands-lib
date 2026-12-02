import Langlands.WeilDeligne.InductionAlong
import Langlands.LocalFactor.Ramification.InductionProof

/-!
# Fixed vectors of a representation induced along an injective homomorphism

Let `ι : H →* G` be injective with finite-index range and `A` a finite-dimensional
representation of `H`. For a normal subgroup `N` of `G`, the `N`-fixed vectors of the induced
representation `Ind A = induceAlong ι _ A` are determined by their values at representatives
of the double cosets `ι(H) \ G / N`, each value an arbitrary `ι⁻¹(N)`-fixed vector of `A`
(Mackey's formula for the invariants of a normal subgroup). Since `N` is normal,
`ι(H) g N = (ι(H) N) g`, so these double cosets are the right cosets `(ι(H) N) \ G`; inversion
puts them in bijection with the left cosets `G / ι(H) N`, whose number is the index. Hence

`dim (Ind A)^N = [G : ι(H) N] · dim A^{ι⁻¹ N}`.

This is `Langlands.InducedFixedVectors.fixedCoindEquiv` for the coinduced model of
`induceAlong`, with `G` not assumed finite.
-/

noncomputable section

universe uK uG uH uV

open Module

namespace Langlands.FiniteRepresentation

variable {k : Type uK} [Field k] {G : Type uG} {H : Type uH} [Group G] [Group H]

/-- Restriction along a homomorphism acts through it. -/
theorem restrict_representation_apply {H' : Type*} [Group H'] (φ : H' →* H)
    (A : FiniteRepresentation.{uK, uH, uV} k H) (h : H') :
    (restrict φ A).representation h = A.representation (φ h) :=
  rfl

/-- The fixed vectors of the restriction of `A` to the range of `ι` under the elements of a
subgroup `N` are the fixed vectors of `A` under `ι⁻¹ N`. -/
theorem fixedVectors_restrict_rangeInverse (ι : H →* G) (hι : Function.Injective ι)
    (A : FiniteRepresentation.{uK, uH, uV} k H) (N : Subgroup G) :
    (fixedVectors (restrict (InductionAlong.rangeInverse ι hι) A).representation
        (N.comap ι.range.subtype) : Submodule k A) =
      fixedVectors A.representation (N.comap ι) := by
  ext v
  constructor
  · intro hv
    refine InducedFixedVectors.mem_fixedVectors_iff.mpr fun h hh => ?_
    have h2 : A.representation (InductionAlong.rangeInverse ι hι ⟨ι h, h, rfl⟩) v = v :=
      InducedFixedVectors.mem_fixedVectors_iff.mp hv ⟨ι h, h, rfl⟩ (Subgroup.mem_comap.mpr hh)
    rwa [InductionAlong.rangeInverse_apply] at h2
  · intro hv
    refine InducedFixedVectors.mem_fixedVectors_iff.mpr fun s hs => ?_
    change A.representation (InductionAlong.rangeInverse ι hι s) v = v
    refine InducedFixedVectors.mem_fixedVectors_iff.mp hv _ ?_
    rw [Subgroup.mem_comap, InductionAlong.apply_rangeInverse]
    exact hs

/-- **Fixed vectors of an induced representation.** For a normal subgroup `N` of `G`,
`dim (Ind A)^N = [G : ι(H) N] · dim A^{ι⁻¹ N}`. -/
theorem finrank_fixedVectors_induceAlong (ι : H →* G) (hι : Function.Injective ι)
    [ι.range.FiniteIndex] (A : FiniteRepresentation.{uK, uH, uV} k H) (N : Subgroup G)
    [N.Normal] :
    finrank k (fixedVectors (induceAlong ι hι A).representation N) =
      (ι.range ⊔ N).index * finrank k (fixedVectors A.representation (N.comap ι)) := by
  classical
  have hfin : (ι.range.subtype.range ⊔ N).FiniteIndex := by
    rw [Subgroup.range_subtype]
    exact Subgroup.finiteIndex_of_le le_sup_left
  have : Finite (InducedFixedVectors.Cosets ι.range.subtype N) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel _).symm
  let : Fintype (InducedFixedVectors.Cosets ι.range.subtype N) := Fintype.ofFinite _
  have e := InducedFixedVectors.fixedCoindEquiv ι.range.subtype
    (restrict (InductionAlong.rangeInverse ι hι) A).representation N
  change finrank k (fixedVectors (Representation.coind ι.range.subtype
    (restrict (InductionAlong.rangeInverse ι hι) A).representation) N) = _
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcard : Fintype.card (InducedFixedVectors.Cosets ι.range.subtype N) =
      (ι.range.subtype.range ⊔ N).index := by
    rw [Subgroup.index, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel _)
  rw [hcard, Subgroup.range_subtype]
  congr 1
  exact congrArg (fun S : Submodule k A => finrank k S)
    (fixedVectors_restrict_rangeInverse ι hι A N)

end Langlands.FiniteRepresentation
