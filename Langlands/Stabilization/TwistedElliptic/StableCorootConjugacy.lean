import Langlands.Stabilization.TwistedElliptic.StableCorootLength
import Langlands.Stabilization.TwistedElliptic.MarkedLattice
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.ConjugacyLength
import Langlands.GroupScheme.Rational.MaximalSplitGeneratedWeyl
import Langlands.GroupScheme.Torus.MaximalSplitComparison

/-! # Recognizing norm coroots by conjugacy in the ambient group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableCoroot

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {A : CommGroupScheme (Spec (CommRingCat.of k))}
  {t : A.toGrp ⟶ G} {J : Type u} [Fintype J]
  {P : RootDatum J (characterLattice A) (cocharacterLattice A)}

/-- Conjugate cocharacters in a split maximal torus have the same squared
length for the sum of squares of the absolute roots. -/
theorem length_eq (hG : IsConnectedReductive G) (ht : IsMaximalTorus t)
    (hs : IsSplitTorus A.toGrp) (hP : IsRootDatumOf t P)
    {z z' : cocharacterLattice A}
    (hc : HomConjugate (CommGroupScheme.groupHom z ≫ t) (CommGroupScheme.groupHom z' ≫ t)) :
    P.CorootForm z' z' = P.CorootForm z z := by
  classical
  have : IsClosedImmersion t.hom.hom.left := ht.2.1
  obtain ⟨w, rfl⟩ := exists_weylCocharacterAction_eq_of_homConjugate hG
    (ht.isMaximalSplitTorus hs) hc
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  rw [relativeWeylCocharacterAction_mk]
  let σ := normalizingAut t n
  have hn := isNormalizingPoint_normalizingAut t n
  have hm (i : J) : ∃ j, P.root j = characterAut σ (P.root i) := by
    change characterAut σ (P.root i) ∈ Set.range P.root
    rw [hP.2.1]
    apply (MaximalSplitSubgroup.mem_roots_iff_of_isNormalizingPoint hn _).mpr
    rw [← hP.2.1]
    exact Set.mem_range_self i
  choose f hf using hm
  have hi : Function.Injective f := fun i j h => P.root.injective ((characterAut σ).injective
    (by rw [← hf, ← hf, h]))
  rw [P.corootForm_apply_apply, P.corootForm_apply_apply]
  symm
  refine Fintype.sum_equiv (Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩) _ _ ?_
  intro j
  symm
  change P.toLinearMap (P.root (f j)) (cocharacterAut σ z) *
    P.toLinearMap (P.root (f j)) (cocharacterAut σ z) =
    P.toLinearMap (P.root j) z * P.toLinearMap (P.root j) z
  rw [hf, hP.1, latticePairing_characterAut_cocharacterAut]

end StableCoroot

namespace EndoscopicTorus

variable {F : Type u} [Field F] [CharZero F] {L : QuasiSplitChart F}
  {T : EndoscopicTorus L} (d : T.Geom)

/-- It suffices to find a root taking value two on the proposed coroot
and a conjugacy implementing the reflection on its norm coroot. -/
theorem Geom.coroot_of_conjugate (v : Adelic.X T.Usc) (a : d.J)
    (ha : d.P.toLinearMap (d.P.root a) (toTorusX v) = 2)
    (hc : let t := (GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.t
          HomConjugate (CommGroupScheme.groupHom (d.twist.Nc a) ≫ t)
            (CommGroupScheme.groupHom (d.twist.Nc a - d.twist.S a • toTorusX v) ≫ t)) :
    ∃ b : T.OrbitRoot, v = b.normCoroot ∨ (b.toRoot.Short ∧ v = b.normCoroot + b.normCoroot) := by
  let := isAffineHom_overClosure (L := L)
  have hl := StableCoroot.length_eq L.reductiveClosure T.geom_maximal T.geom_split d.isRootDatum hc
  refine ⟨d.orbitOf a, ?_⟩
  have hn : toTorusX (d.orbitOf a).normCoroot = d.twist.Nc a := d.toTorusX_normsOf a
  rcases d.twist.coroot_of_length a (toTorusX v) (MarkedIndex.mem_span d v)
      (MarkedIndex.Frame.fixed v) ha hl with h | ⟨hs,h⟩
  · exact Or.inl (toTorusX_injective (h.trans hn.symm))
  · refine Or.inr ⟨(d.short_orbitOf a).mpr hs, toTorusX_injective ?_⟩
    rw [map_add, hn, h]

end EndoscopicTorus

end Langlands.Stabilization.TwistedElliptic
