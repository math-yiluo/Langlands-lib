import Langlands.Endoscopy.Cover.PinnedFixedBruhat
import Langlands.GroupScheme.Rational.GaloisKostantSliceProof
import Langlands.GroupScheme.Torus.GaloisInvariantLatticesProof
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Absolute.CocharacterDescentLattice
import Langlands.GroupScheme.Absolute.RegularCocharacterBaseChange

/-! # Rationality of the strictly dominant cocharacter of a compatible pinning -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic.WeylRestriction

open GroupScheme Dynamic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

theorem dominant (p : SplitPinning G) :
    ∀ a ∈ p.base.support, 0 < latticePairing p.torus (p.rootDatum.root a) p.positiveCorootSum := by
  intro a ha
  rw [SplitPinning.latticePairing_positiveCorootSum, p.base.height_one_of_mem_support ha]
  norm_num

local instance affineExtension :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

variable (D : GaloisCompatiblePinningData k K G)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem fixed_sum (σ : K ≃ₐ[k] K) :
    cocharacterLattice.galoisRepresentation k K D.torus σ
        (cocharacterLattice.congr D.torusIso D.pinning.positiveCorootSum) =
      cocharacterLattice.congr D.torusIso D.pinning.positiveCorootSum := by
  classical
  unfold SplitPinning.positiveCorootSum
  rw [map_sum, map_sum]
  apply Finset.sum_equiv (D.rootIndexAction σ)
  · intro a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, D.isPos_rootIndexAction_iff]
  · intro a _
    exact (D.congr_coroot_rootIndexAction σ a).symm

set_option maxHeartbeats 1000000 in
/-- The strict dominant cocharacter descends and is fixed by every rational
 automorphism whose extension is pinned for the given pinning. -/
theorem positive [IsGalois k K] (e : D.pinning.Iso D.pinning) (a : G ≅ G)
    (he : e.groupIso = (GroupScheme.baseChange (algebraBaseMap k K)).mapIso a) :
    ∃ z : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G, z ≫ a.hom = z ∧
      baseChangeCocharacter (algebraBaseMap k K) z = D.pinning.positiveCorootGm := by
  have : IsAffineHom D.torus.X.hom := D.isAffineHom_torus
  obtain ⟨ν, hν⟩ := (galoisInvariantLattices k K D.torus).2.2
    ⟨cocharacterLattice.congr D.torusIso D.pinning.positiveCorootSum, fixed_sum D⟩
  have hν' : cocharacterLattice.baseChange (algebraBaseMap k K) D.torus ν =
      cocharacterLattice.congr D.torusIso D.pinning.positiveCorootSum := congrArg Subtype.val hν
  let z := CommGroupScheme.groupHom ν ≫ D.inclusion
  have hz : baseChangeCocharacter (algebraBaseMap k K) z = D.pinning.positiveCorootGm := by
    unfold z SplitPinning.positiveCorootGm
    rw [Dynamic.baseChangeCocharacter_comp, ← cocharacterLattice.groupHom_baseChange_dynamic,
      hν', D.inclusion_eq, ← Category.assoc]
    rfl
  refine ⟨z, ?_, hz⟩
  apply GaloisCocharacterDescent.baseChangeCocharacter_injective k K G
  change baseChangeCocharacter (algebraBaseMap k K) (z ≫ a.hom) =
    baseChangeCocharacter (algebraBaseMap k K) z
  rw [Dynamic.baseChangeCocharacter_comp, hz]
  have h := e.positiveCorootGm_comp
  rw [he] at h
  exact h

end Langlands.Stabilization.TwistedElliptic.WeylRestriction
