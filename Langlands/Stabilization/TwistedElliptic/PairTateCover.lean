import Langlands.Stabilization.TwistedElliptic.PairTateSurjective

/-! # The image of a covering torus in the shifted pair -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped TensorProduct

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

attribute [local instance] level_numberField levelFintype pairC

variable {F : Type} [Field F] [NumberField F]
  {U S T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : U.toGrp ⟶ S.toGrp) (f : S.toGrp ⟶ T.toGrp)

/-- The geometric cocharacters form a complex, and every Galois-fixed
cocharacter in the middle kernel lifts after multiplication by a positive integer. -/
def CoversKernel : Prop :=
  (∀ x, cocharacterMap f (cocharacterMap i x) = 0) ∧
    ∀ s, (∀ σ, geometricAction F S σ s = s) → cocharacterMap f s = 0 →
      ∃ n : ℕ, n ≠ 0 ∧ ∃ y, cocharacterMap i y = n • s

variable {i f} (h : CoversKernel i f) (φ : (single U).Map (pair f))
  (ha : ∀ a, φ.a a = coeffMap i a)
  (E : Level F) (hu : SplitsAt U E) (hs : SplitsAt S E) (ht : SplitsAt T E)
  (c : RelativeIdeleCocycle F E) (hc : c.cohomologyClass = arithmeticClasses F E)

namespace AtLevel

omit [NumberField F] in
include h ht in
theorem post_cover_zero (u : latRep F U E) : post f E (post i E u) = 0 := by
  apply (cocharacterLattice.towerExtension_bijective F E (AlgebraicClosure F) T ht).injective
  change extend (T := T) E (post f E (post i E u)) = extend (T := T) E 0
  rw [extend_post, extend_post, h.1, map_zero]

omit [NumberField F] in
theorem fixed_post (i : U.toGrp ⟶ S.toGrp) (u : latRep F U E)
    (hi : ∀ g, (latRep F U E).ρ g u = u) (g : Gal(E/F)) :
    (latRep F S E).ρ g (post i E u) = post i E u :=
  (cocharacterLattice.galoisRepresentation_postcompose F E
    (G := U) (H := S) (Additive.ofMul i) g u).trans (congrArg (post i E) (hi g))

include h ha in
theorem cover_twoClass (u : latRep F U E) (hi : ∀ g, (latRep F U E).ρ g u = u) :
    φ.onH0 (twoClass E hu c.toCocycle₂ u hi) = sourceClass f E hs ht c (post i E u)
      (fixed_post E i u hi) (post_cover_zero h E ht u) := by
  change (pair f).classOf (φ.cycles (singleCycle E hu c.toCocycle₂ u hi)) = _
  unfold sourceClass
  refine congrArg (pair f).classOf (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _))))
  · funext p
    exact (ha _).trans (two_map i E hu hs c.toCocycle₂ u p)
  · funext σ
    change φ.b 1 = one E ht c.toCocycle₂ 0 σ
    simp [one, Tate.normZeroCochain]

include hs in
omit [NumberField F] in
theorem fixed_extend (s : latRep F S E) (hi : ∀ g, (latRep F S E).ρ g s = s) (σ : Gal F) :
    geometricAction F S σ (extend (T := S) E s) = extend (T := S) E s := by
  exact (cocharacterLattice.towerExtension_galois F E (AlgebraicClosure F) S hs
    (σ.restrictNormal E) σ (fun x => (σ.restrictNormal_commutes E x).symm) s).symm.trans
      (congrArg (extend (T := S) E) (hi _))

omit [NumberField F] in
include h hu hs in
/-- A lift of a multiple can be taken invariant at the same level,
at the expense of a further factor equal to the group order. -/
theorem fixed_lift_multiple (s : latRep F S E) (hi : ∀ g, (latRep F S E).ρ g s = s)
    (hz : post f E s = 0) : ∃ n : ℕ, n ≠ 0 ∧ ∃ u : latRep F U E,
      (∀ g, (latRep F U E).ρ g u = u) ∧ post i E u = n • s := by
  have hz' : cocharacterMap f (extend (T := S) E s) = 0 := by rw [← extend_post, hz, map_zero]
  obtain ⟨n, hn, y, hy⟩ := h.2 _ (fixed_extend E hs s hi) hz'
  obtain ⟨u, rfl⟩ := (cocharacterLattice.towerExtension_bijective F E (AlgebraicClosure F) U hu).surjective y
  have hu' : post i E u = n • s := by
    apply (cocharacterLattice.towerExtension_bijective F E (AlgebraicClosure F) S hs).injective
    change extend (T := S) E (post i E u) = extend (T := S) E (n • s)
    rw [extend_post, map_nsmul]
    exact hy
  refine ⟨n * Fintype.card Gal(E/F), Nat.mul_ne_zero hn Fintype.card_ne_zero,
    norm E u, norm_invariant E u, ?_⟩
  rw [post_norm, hu', norm_nsmul, mul_smul]
  simp only [norm, hi, Finset.sum_const, Finset.card_univ]

include h ha hc hu in
theorem sourceClass_mem_cover (s : latRep F S E) (hi : ∀ g, (latRep F S E).ρ g s = s)
    (hz : post f E s = 0) : sourceClass f E hs ht c s hi hz ∈ φ.onH0.range := by
  obtain ⟨n, hn, u, hj, he⟩ := fixed_lift_multiple h E hu hs s hi hz
  obtain ⟨L, hEL, hdvd⟩ := larger_degree E n hn
  let : Algebra E L := (IntermediateField.inclusion hEL).toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E L (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have huL := hu.baseChange_fieldTower F E L U.toGrp
  have hsL := hs.baseChange_fieldTower F E L S.toGrp
  have htL := ht.baseChange_fieldTower F E L T.toGrp
  obtain ⟨d, hd⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (arithmeticClasses F L)
  obtain ⟨k, hk⟩ := hdvd
  let y : latRep F U L := k • latInclusion F U E L u
  have hy (g : Gal(L/F)) : (latRep F U L).ρ g y = y := by
    unfold y
    rw [map_nsmul, fixed_lat E hu L u hj]
  have hp : post i L y = Module.finrank E L • latInclusion F S E L s := by
    unfold y
    rw [map_nsmul, post_lat i E L hsL, he, map_nsmul, hk, mul_comm, mul_smul]
  refine ⟨twoClass L huL d.toCocycle₂ y hy, ?_⟩
  rw [cover_twoClass h φ ha L huL hsL htL d y hy]
  have hn' : post f E s = norm E (0 : latRep F T E) := by rw [hz]; simp [norm]
  have hinf := total_inflate f E hs ht L hsL htL c d hc hd s 0 hi hn'
  unfold sourceClass
  simpa only [hp, map_zero] using hinf

end AtLevel

open AtLevel

namespace LatticePresentation

variable (hU : IsTorus U.toGrp) (hS : IsTorus S.toGrp) (hT : IsTorus T.toGrp)
  {M : Type u} [AddCommGroup M] {ρ : Representation ℤ (Gal F) M}
  (Q : LatticePresentation f ρ)

include h ha hU in
/-- The kernel of the torsion coordinate is the image of degree two of
the covering torus. -/
theorem toTorsion_eq_one_iff_cover (z : (pair f).H0) :
    Q.toTorsion hS hT z = 1 ↔ z ∈ φ.onH0.range := by
  constructor
  · intro hz
    obtain ⟨D, -, huD⟩ := split_larger F U hU ⊥
    obtain ⟨L, hL, hSL, hTL, d, hd, s, hi, he, rfl⟩ := (Q.toTorsion_eq_one_iff hS hT z D).mp hz
    let : Algebra D L := (IntermediateField.inclusion
      ((FiniteGaloisIntermediateField.le_iff _ _).mp hL)).toAlgebra
    have : IsScalarTower F D L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact sourceClass_mem_cover h φ ha L (huD.baseChange_fieldTower F D L U.toGrp)
      hSL hTL d hd s hi he
  · rintro ⟨y, rfl⟩
    obtain ⟨D, hD⟩ := twoClass_exhaust hU y
    obtain ⟨K, hK, huK⟩ := split_larger F U hU D
    obtain ⟨L, hL, hSL, hTL⟩ := split_both hS hT K
    have hKL := (FiniteGaloisIntermediateField.le_iff _ _).mp hL
    let : Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
    have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have huL := huK.baseChange_fieldTower F K L U.toGrp
    obtain ⟨d, hd⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (arithmeticClasses F L)
    obtain ⟨u, hi, rfl⟩ := hD L (hK.trans hKL) huL d hd
    rw [cover_twoClass h φ ha L huL hSL hTL d u hi]
    exact toTorsion_sourceClass hS hT Q L hSL hTL d hd _ _ _

end LatticePresentation

end Langlands.Stabilization.TwistedElliptic.TorusClass
