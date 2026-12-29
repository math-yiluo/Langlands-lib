import Langlands.Stabilization.TwistedElliptic.PinnedCorootDescent
import Langlands.GroupScheme.Rational.SimpleCorootGaloisTransport
import Langlands.GroupScheme.Absolute.CocharacterAveraging
import Langlands.GroupScheme.Torus.GaloisInvariantLatticesProof
import Langlands.GroupScheme.Reductive.DominantMultipleRootData
import Langlands.GroupScheme.Reductive.GaloisPinningMaximalSplit

/-! # Galois invariance of the pinned positive coroot sum -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

namespace PinnedCorootDescent

set_option backward.isDefEq.respectTransparency false

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (D : GaloisCompatiblePinningData k K G)

private theorem simple_pairing {H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom H.X.hom] (p : SplitPinning H) (a : p.base.support) :
    latticePairing p.torus (p.rootDatum.root a) p.positiveCorootSum = 2 := by
  let := Fintype.ofFinite p.rootIndex
  let := p.isReduced
  rw [SplitPinning.positiveCorootSum, map_sum, ← p.isRootDatum.1]
  exact SplitExistence.posCorootSum_root p.base a.property

private theorem invariant (σ : K ≃ₐ[k] K) :
    cocharacterLattice.galoisRepresentation k K D.torus σ
      (cocharacterLattice.congr D.torusIso D.pinning.positiveCorootSum) =
        cocharacterLattice.congr D.torusIso D.pinning.positiveCorootSum := by
  classical
  let p := D.pinning
  let e := cocharacterLattice.congr D.torusIso
  let f := cocharacterLattice.galoisRepresentation k K D.torus σ
  let g := (e.symm.toAddMonoidHom.comp (f.toAddMonoidHom.comp e.toAddMonoidHom))
  have hs (a : p.base.support) : g (p.rootDatum.coroot a) =
      p.rootDatum.coroot (D.action σ a) := by
    change e.symm (f (e _)) = _
    exact e.symm_apply_eq.mpr (D.action_coroot σ a).symm
  have hspan (i : p.rootIndex) : g (p.rootDatum.coroot i) ∈ p.rootDatum.corootSpan ℤ := by
    obtain ⟨c, -, -, hc⟩ := p.base.flip.exists_root_eq_sum_int i
    change g (p.rootDatum.flip.root i) ∈ _
    rw [hc, map_sum]
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [map_zsmul]
    refine Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨_, (hs ⟨j, hj⟩).symm⟩
  have h : g p.positiveCorootSum = p.positiveCorootSum := by
    apply sub_eq_zero.mp
    apply RootDatum.DominantMultiple.eq_zero_of_mem_corootSpan p.rootDatum p.base
    · rw [SplitPinning.positiveCorootSum, map_sum]
      exact Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => hspan i)
        (Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩)
    · intro i hi
      rw [p.isRootDatum.1, map_sub, simple_pairing p ⟨i, hi⟩, sub_eq_zero]
      obtain ⟨a, ha⟩ := (D.action σ).surjective ⟨i, hi⟩
      have he : e (g p.positiveCorootSum) = f (e p.positiveCorootSum) :=
        e.apply_symm_apply _
      rw [← latticePairing_congr D.torusIso, show i = (D.action σ a).val by rw [ha],
        D.action_root, he, latticePairing_galoisRepresentation, latticePairing_congr]
      exact simple_pairing p a
  exact (e.symm_apply_eq.mp h)

end PinnedCorootDescent

theorem pinnedCorootDescent : PinnedCorootDescentStatement.{u} := by
  intro k K _ _ _ _ G _ D
  have hT : IsTorus D.torus.toGrp :=
    ⟨K, inferInstance, inferInstance, IsSplitTorus.of_iso
      (CommGroupScheme.groupIso D.torusIso).symm D.pinning.isSplitTorus⟩
  let : IsAffine D.torus.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  let : IsAffineHom D.torus.X.hom := inferInstance
  obtain ⟨nu, hnu⟩ := (galoisInvariantLattices k K D.torus).2.2
    ⟨_, PinnedCorootDescent.invariant D⟩
  exact ⟨nu, congrArg Subtype.val hnu⟩

end Langlands.Stabilization.TwistedElliptic
