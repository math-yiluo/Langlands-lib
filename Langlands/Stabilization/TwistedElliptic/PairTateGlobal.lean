import Langlands.Stabilization.TwistedElliptic.PairTateCoordinates

/-! # The global map from adelic pair classes to torsion coinvariants -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.Stabilization.TwistedElliptic.TorusClass

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global Representation Multiplicative
open _root_.Langlands.Global AtLevel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

universe u

attribute [local instance] level_numberField levelFintype

variable {F : Type} [Field F] [NumberField F]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))} (f : S.toGrp ⟶ T.toGrp)
  (hS : IsTorus S.toGrp) (hT : IsTorus T.toGrp)

abbrev SplitsAt (T : CommGroupScheme (Spec (CommRingCat.of F))) (E : Level F) : Prop :=
  IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp

include hS hT in
theorem split_both (D : Level F) : ∃ E : Level F, D ≤ E ∧ SplitsAt S E ∧ SplitsAt T E := by
  obtain ⟨K, hDK, hk⟩ := split_larger F S hS D
  obtain ⟨E, hKE, ht⟩ := split_larger F T hT K
  let : Algebra K E := (IntermediateField.inclusion hKE).toAlgebra
  have : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨E, (FiniteGaloisIntermediateField.le_iff _ _).mpr (hDK.trans hKE),
    hk.baseChange_fieldTower F K E S.toGrp, ht⟩

include hS hT in
/-- Choose a representative above a prescribed finite level. -/
theorem exists_total (z : (pair f).H0) (D : Level F) :
    ∃ E : Level F, D ≤ E ∧ ∃ (hs : SplitsAt S E) (ht : SplitsAt T E) (c : RelativeIdeleCocycle F E),
      c.cohomologyClass = arithmeticClasses F E ∧ ∃ p : Multiplicative (admissible f E),
        totalClass f E hs ht c.toCocycle₂ p = z := by
  obtain ⟨K, hK⟩ := compare_exhaust f hS hT z
  obtain ⟨E, hE, hs, ht⟩ := split_both hS hT (D ⊔ K)
  obtain ⟨c, hc⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (arithmeticClasses F E)
  obtain ⟨q, hq⟩ := hK E ((FiniteGaloisIntermediateField.le_iff _ _).mp (le_sup_right.trans hE))
    hs ht c hc
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨E, le_sup_left.trans hE, hs, ht, c, hc, p, hq⟩

namespace LatticePresentation

variable {f} {M : Type u} [AddCommGroup M] {ρ : Representation ℤ (Gal F) M}
  (Q : LatticePresentation f ρ)

/-- At all sufficiently large splitting levels, one representative realizes
both the adelic class and the specified torsion coordinate. -/
def Represents (z : (pair f).H0) (m : Multiplicative (TorsionCoinvariants ρ)) : Prop :=
  ∃ D : Level F, ∀ E : Level F, D ≤ E → ∀ (hs : SplitsAt S E) (ht : SplitsAt T E)
    (c : RelativeIdeleCocycle F E), c.cohomologyClass = arithmeticClasses F E →
    ∃ p : Multiplicative (admissible f E),
      totalClass f E hs ht c.toCocycle₂ p = z ∧ coordinate E ht Q p = m

variable (E : Level F) (hs : SplitsAt S E) (ht : SplitsAt T E)
  (c : RelativeIdeleCocycle F E) (hc : c.cohomologyClass = arithmeticClasses F E)

include hc in
theorem represents_total (p : Multiplicative (admissible f E)) :
    Q.Represents (totalClass f E hs ht c.toCocycle₂ p) (coordinate E ht Q p) := by
  refine ⟨E, fun L h hSL hTL d hd => ?_⟩
  have hEL := (FiniteGaloisIntermediateField.le_iff _ _).mp h
  let : Algebra E L := (IntermediateField.inclusion hEL).toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E L (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact exists_inflated E hs ht Q L hSL hTL c d hc hd p

variable {Q} {z w : (pair f).H0} {m n : Multiplicative (TorsionCoinvariants ρ)}

theorem Represents.mul (hm : Q.Represents z m) (hn : Q.Represents w n) :
    Q.Represents (z * w) (m * n) := by
  obtain ⟨D, hD⟩ := hm
  obtain ⟨K, hK⟩ := hn
  refine ⟨D ⊔ K, fun L hL hSL hTL d hd => ?_⟩
  obtain ⟨p, hp, hp'⟩ := hD L (le_sup_left.trans hL) hSL hTL d hd
  obtain ⟨q, hq, hq'⟩ := hK L (le_sup_right.trans hL) hSL hTL d hd
  exact ⟨p * q, by rw [map_mul, hp, hq], by rw [map_mul, hp', hq']⟩

include hS hT in
theorem Represents.unique (hm : Q.Represents z m) (hn : Q.Represents z n) : m = n := by
  obtain ⟨D, hD⟩ := hm
  obtain ⟨K, hK⟩ := hn
  obtain ⟨L, hL, hSL, hTL⟩ := split_both hS hT (D ⊔ K)
  obtain ⟨d, hd⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (arithmeticClasses F L)
  obtain ⟨p, hp, hp'⟩ := hD L (le_sup_left.trans hL) hSL hTL d hd
  obtain ⟨q, hq, hq'⟩ := hK L (le_sup_right.trans hL) hSL hTL d hd
  have he : (QuotientGroup.mk p : latticeQuotient f L) = QuotientGroup.mk q :=
    compare_injective f hS hT L hSL hTL d hd (hp.trans hq.symm)
  have h := coordinate_relation L hTL Q (p / q) (QuotientGroup.eq_iff_div_mem.mp he)
  rwa [map_div, hp', hq', div_eq_one] at h

variable (Q)

include hS hT in
theorem exists_coordinate (z : (pair f).H0) : ∃ m, Q.Represents z m := by
  obtain ⟨L, -, hSL, hTL, d, hd, p, rfl⟩ := exists_total f hS hT z ⊥
  exact ⟨_, Q.represents_total L hSL hTL d hd p⟩

/-- The canonical map to the torsion coinvariants of the cocharacter cokernel. -/
def toTorsion : (pair f).H0 →* Multiplicative (TorsionCoinvariants ρ) :=
  MonoidHom.mk' (fun z => (Q.exists_coordinate hS hT z).choose) (by
    intro x y
    exact Represents.unique hS hT (Q.exists_coordinate hS hT (x * y)).choose_spec
      ((Q.exists_coordinate hS hT x).choose_spec.mul (Q.exists_coordinate hS hT y).choose_spec))

include hc in
theorem toTorsion_totalClass (p : Multiplicative (admissible f E)) :
    Q.toTorsion hS hT (totalClass f E hs ht c.toCocycle₂ p) = coordinate E ht Q p :=
  Represents.unique hS hT (Q.exists_coordinate hS hT _).choose_spec
    (Q.represents_total E hs ht c hc p)

include hc in
theorem toTorsion_total (s : latRep F S E) (x : latRep F T E)
    (hi : ∀ g, (latRep F S E).ρ g s = s) (hn : post f E s = norm E x) :
    (Q.toTorsion hS hT ((pair f).classOf (total f E hs ht c.toCocycle₂ s x hi hn))).toAdd.val =
      Coinvariants.mk ρ (Q.proj (extend (T := T) E x)) := by
  let p : admissible f E := ⟨(s, x), hi, hn⟩
  exact (congrArg (fun y : Multiplicative (TorsionCoinvariants ρ) => y.toAdd.val)
    (Q.toTorsion_totalClass hS hT E hs ht c hc (ofAdd p))).trans (coordinate_val E ht Q (ofAdd p))

end LatticePresentation

end Langlands.Stabilization.TwistedElliptic.TorusClass
