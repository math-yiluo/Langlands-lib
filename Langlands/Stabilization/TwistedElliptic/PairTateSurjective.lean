import Langlands.Stabilization.TwistedElliptic.PairTateKernel
import Langlands.GaloisCohomology.Global.BrauerSequence.HigherDegrees.DegreeThree

/-! # Surjectivity onto the torsion coinvariants of a cocharacter cokernel -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.Stabilization.TwistedElliptic.TorusClass

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global Representation Multiplicative
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

universe u

attribute [local instance] level_numberField levelFintype

variable {F : Type} [Field F] [NumberField F]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))} {f : S.toGrp ⟶ T.toGrp}
  (hS : IsTorus S.toGrp) (hT : IsTorus T.toGrp)
  {M : Type u} [AddCommGroup M] {ρ : Representation ℤ (Gal F) M}
  (Q : LatticePresentation f ρ)
  (E : Level F) (hs : SplitsAt S E) (ht : SplitsAt T E)

namespace AtLevel

section Degree

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open GaloisCohomology AdelicFunctoriality CompletionPadic
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

/-- Enlarge a splitting level by a degree divisible by any prescribed
positive integer. -/
theorem larger_degree (n : ℕ) (hn : n ≠ 0) :
    ∃ (L : Level F) (h : E.1 ≤ L.1),
      letI : Algebra E L := (IntermediateField.inclusion h).toAlgebra
      n ∣ Module.finrank E L := by
  obtain ⟨v⟩ := nonempty_heightOneSpectrum F
  have hpos : 0 < Module.finrank F E := Module.finrank_pos
  obtain ⟨L, hL, hgal, hEL, hdvd⟩ := exists_le_localDegreesDvd E.1 v
    (Module.finrank F E * n) (Nat.mul_ne_zero hpos.ne' hn)
  refine ⟨.mk L, hEL, ?_⟩
  let : Algebra E L := (IntermediateField.inclusion hEL).toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : NumberField L := NumberField.of_module_finite F L
  have := (placeAbove L v).2
  have h := (hdvd (placeAbove L v).1).trans (localDegree_dvd v (placeAbove L v).1)
  rw [← Module.finrank_mul_finrank F E L] at h
  exact Nat.dvd_of_mul_dvd_mul_left hpos h

end Degree

omit [NumberField F] in
theorem norm_nsmul (n : ℕ) (x : latRep F T E) : norm E (n • x) = n • norm E x := by
  simp only [norm, map_nsmul, Finset.smul_sum]

include hs in
/-- Lift the norm of a target cocharacter after multiplying by an
annihilator of its coordinate. -/
theorem lift_multiple (x : latRep F T E) (n : ℕ) (hn : n • value E ht Q x = 0) :
    ∃ s : latRep F S E, (∀ g, (latRep F S E).ρ g s = s) ∧ post f E s = n • norm E x := by
  rw [← map_nsmul] at hn
  obtain ⟨u, hu⟩ := (value_eq_zero_iff Q E hs ht _).mp hn
  refine ⟨norm E u, norm_invariant E u, ?_⟩
  rw [post_norm, ← norm_congr E hu, norm_nsmul]

include hs in
theorem realize_torsion (x : latRep F T E) (n : ℕ) (hn : n ≠ 0) (hx : n • value E ht Q x = 0) :
    ∃ (L : Level F) (_ : SplitsAt S L) (k : SplitsAt T L) (s : latRep F S L) (y : latRep F T L),
      (∀ g, (latRep F S L).ρ g s = s) ∧ post f L s = norm L y ∧ value L k Q y = value E ht Q x := by
  obtain ⟨L, hEL, hdvd⟩ := larger_degree E n hn
  let : Algebra E L := (IntermediateField.inclusion hEL).toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E L (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hsL := hs.baseChange_fieldTower F E L S.toGrp
  have htL := ht.baseChange_fieldTower F E L T.toGrp
  have hmul : Module.finrank E L • value E ht Q x = 0 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, mul_comm, mul_smul, hx, smul_zero]
  obtain ⟨s, hi, hn'⟩ := lift_multiple Q E hs ht x (Module.finrank E L) hmul
  refine ⟨L, hsL, htL, latInclusion F S E L s, latInclusion F T E L x,
    fixed_lat E hs L s hi, ?_, ?_⟩
  · rw [post_lat f E L htL, hn', map_nsmul, norm_lat E ht L]
  · exact congrArg (fun y => Coinvariants.mk ρ (Q.proj y))
      (Endoscopy.Cover.towerExtension_towerExtension F E L (AlgebraicClosure F) T x)

end AtLevel

open AtLevel

namespace LatticePresentation

theorem toTorsion_surjective : Function.Surjective (Q.toTorsion hS hT) := by
  intro m
  obtain ⟨E, -, hs, ht⟩ := split_both hS hT ⊥
  obtain ⟨a, ha⟩ := Coinvariants.mk_surjective ρ m.toAdd.val
  obtain ⟨b, rfl⟩ := Q.onto a
  obtain ⟨x, rfl⟩ := (cocharacterLattice.towerExtension_bijective F E (AlgebraicClosure F) T ht).surjective b
  have hv : value E ht Q x = m.toAdd.val := ha
  obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff m.toAdd.val).mp m.toAdd.property
  have hx : (n.val.natAbs) • value E ht Q x = 0 := by
    rw [hv, natAbs_nsmul_eq_zero]
    exact hn
  obtain ⟨L, hSL, hTL, s, y, hi, he, hy⟩ := realize_torsion Q E hs ht x n.val.natAbs
    (Int.natAbs_pos.mpr (nonZeroDivisors.coe_ne_zero n)).ne' hx
  obtain ⟨d, hd⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (arithmeticClasses F L)
  refine ⟨(pair f).classOf (total f L hSL hTL d.toCocycle₂ s y hi he), toAdd.injective (Subtype.ext ?_)⟩
  exact (Q.toTorsion_total hS hT L hSL hTL d hd s y hi he).trans (hy.trans hv)

/-- The adelic comparison is an isomorphism for an injection of cocharacter lattices. -/
def torsionEquiv (hf : Function.Injective (cocharacterMap f)) :
    (pair f).H0 ≃* Multiplicative (TorsionCoinvariants ρ) :=
  MulEquiv.ofBijective (Q.toTorsion hS hT)
    ⟨Q.toTorsion_injective hS hT hf, Q.toTorsion_surjective hS hT⟩

theorem torsionEquiv_apply (hf : Function.Injective (cocharacterMap f)) (z : (pair f).H0) :
    Q.torsionEquiv hS hT hf z = Q.toTorsion hS hT z := rfl

end LatticePresentation

end Langlands.Stabilization.TwistedElliptic.TorusClass
