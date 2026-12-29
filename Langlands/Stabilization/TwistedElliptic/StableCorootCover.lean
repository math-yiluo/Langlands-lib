import Langlands.GroupScheme.SimplyConnected.DerivedCoverPinning
import Langlands.GroupScheme.Reductive.RootDatumTorusTransport
import Langlands.GroupScheme.Reductive.RootDatumUniquenessProof
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Reductive.RootPinningFromSplitTorus
import Langlands.GroupScheme.CentralIsogeny.CorootCompatibility
import Langlands.LinearAlgebra.RootDatumBaseExists

/-! # Reflections arising from the simply connected derived cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.StableCoroot

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k : Type u} [Field k]
  {C D H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom C.X.hom] [IsAffineHom H.X.hom]
  {π : C ⟶ D} {d : D ⟶ H} (h : IsSimplyConnectedDerivedCover d π)
  {A S : CommGroupScheme (Spec (CommRingCat.of k))}
  {s : A.toGrp ⟶ C} (hs : IsMaximalTorus s)
  {J : Type u} {Q : RootDatum J (characterLattice A) (cocharacterLattice A)}
  (hQ : IsRootDatumOf s Q)

include h hs hQ

/-- A coroot on any compatible maximal torus of the derived cover maps
to a coroot of the given pinning, independently of the choice of indices. -/
theorem cover_coroot (p : SplitPinning H) (f : A ⟶ p.torus)
    (hf : s ≫ π ≫ d = CommGroupScheme.groupHom f ≫ p.inclusion) (j : J) :
    ∃ a, Q.coroot j ≫ f = p.rootDatum.coroot a := by
  let b := p.derivedCoverChoice d π h
  let l : A.toGrp ⟶ b.scTorus.toGrp := pullback.lift s (CommGroupScheme.groupHom f) hf
  have hl : l ≫ b.scInclusion = s := pullback.lift_fst _ _ _
  have hl' : l ≫ CommGroupScheme.groupHom b.scToTorus = CommGroupScheme.groupHom f :=
    pullback.lift_snd _ _ _
  let : IsIso l := hs.2.2 _ b.scInclusion l b.scPreimage_isTorus
    (isClosedSubgroup_subgroupIntersectionFst _ p.isMaximalTorus.2.1) hl
  let e : A ≅ b.scTorus := CommGroupScheme.isoOfGroupIso (asIso l)
  have he : e.hom ≫ b.scToTorus = f := Additive.ofMul.injective hl'
  obtain ⟨q⟩ := p.nonempty_derivedCoverPinning d π h
  let u := e ≪≫ q.torusIso.symm
  have hu : s ≫ (Iso.refl C).hom = CommGroupScheme.groupHom u.hom ≫ q.pinning.inclusion := by
    rw [Iso.refl_hom, Category.comp_id, ← q.inclusion_eq, ← Category.assoc]
    change s = CommGroupScheme.groupHom ((e.hom ≫ q.torusIso.inv) ≫ q.torusIso.hom) ≫ b.scInclusion
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hl.symm
  have hQ' := hQ.torusTransport u (Iso.refl C) hu
  obtain ⟨r, -, hr⟩ := rootDatumUniqueness k C q.pinning.isConnectedReductive q.pinning.torus
    q.pinning.isSplitTorus q.pinning.inclusion q.pinning.isMaximalTorus _ _ _ _ hQ' q.pinning.isRootDatum
  have hr' : q.pinning.rootDatum.coroot (r j) = Q.coroot j ≫ u.hom := congrFun hr j
  refine ⟨q.indexEquiv (r j), ?_⟩
  rw [← q.coroot_eq, hr', Category.assoc]
  change Q.coroot j ≫ f = Q.coroot j ≫ (e.hom ≫ q.torusIso.inv) ≫ q.torusIso.hom ≫ b.scToTorus
  rw [Category.assoc, Iso.inv_hom_id_assoc, he]

/-- For a split maximal torus in the target, each such image occurs with
a root and an actual normalizing point realizing its reflection. -/
theorem cover_reflection {i : S.toGrp ⟶ H} (hi : IsMaximalTorus i) (hS : IsSplitTorus S.toGrp)
    (f : A ⟶ S) (hf : s ≫ π ≫ d = CommGroupScheme.groupHom f ≫ i) (j : J) :
    ∃ α ∈ roots i, ∃ hα : latticePairing S α (Q.coroot j ≫ f) = 2,
      ∃ n, IsNormalizingPoint i n (latticeReflectionIso α (Q.coroot j ≫ f) hα) := by
  obtain ⟨K, hK, P, hP, hred⟩ := rootDatumExistence k H h.isConnectedReductive S hS i hi
  let B := Langlands.LinearAlgebra.RootDatumBase.base P
  let p : SplitPinning H :=
    { isConnectedReductive := h.isConnectedReductive
      torus := S
      inclusion := i
      isSplitTorus := hS
      isMaximalTorus := hi
      rootIndex := K
      finiteRootIndex := hK
      rootDatum := P
      isRootDatum := hP
      isReduced := hred
      base := B
      pinning := RootPinning.ofSplitMaximalTorus h.isConnectedReductive hS i hi P hP B }
  obtain ⟨a, ha⟩ := cover_coroot h hs hQ p f hf j
  change Q.coroot j ≫ f = P.coroot a at ha
  rw [ha]
  refine ⟨P.root a, ?_, by rw [← hP.1]; exact P.root_coroot_two a, ?_⟩
  · rw [← hP.2.1]
    exact Set.mem_range_self a
  · exact hP.exists_normalizing_latticeReflectionIso i hS a

end Langlands.Stabilization.TwistedElliptic.StableCoroot
