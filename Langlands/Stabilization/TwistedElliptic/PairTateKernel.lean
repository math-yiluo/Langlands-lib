import Langlands.Stabilization.TwistedElliptic.PairTateGlobal
import Langlands.Endoscopy.Weighted.OrdinaryKernelProof

/-! # The kernel of the global torsion coordinate -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.Stabilization.TwistedElliptic.TorusClass

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global Representation Multiplicative
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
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
  (c : RelativeIdeleCocycle F E) (hc : c.cohomologyClass = arithmeticClasses F E)

namespace AtLevel

omit [NumberField F] in
theorem norm_congr {x y : latRep F T E} (h : coinv (T := T) E x = coinv (T := T) E y) :
    norm E x = norm E y := by
  let τ := integralAction (latRep F T E)
  have he := congrArg (Coinvariants.lift τ τ.norm τ.norm_comp_self) h
  change τ.norm x = τ.norm y at he
  simp only [Representation.norm, LinearMap.sum_apply] at he
  exact he

include hs in
/-- The kernel of the projected coordinate at a splitting level is the
image of the source in coinvariants. -/
theorem value_eq_zero_iff (x : latRep F T E) : value E ht Q x = 0 ↔
    ∃ u : latRep F S E, coinv (T := T) E x = coinv (T := T) E (post f E u) := by
  constructor
  · intro h
    have h' : Coinvariants.map _ _ Q.proj (geomCoinv E ht (coinv (T := T) E x)) = 0 := h
    obtain ⟨y, hy, he⟩ := (Weighted.GeometricLie.coinvariants_map_eq_zero_iff Q.proj Q.onto _).mp h'
    obtain ⟨v, rfl⟩ := (Q.exact_iff y).mp hy
    obtain ⟨u, rfl⟩ := (cocharacterLattice.towerExtension_bijective F E (AlgebraicClosure F) S hs).surjective v
    refine ⟨u, (geomCoinv E ht).injective ?_⟩
    rw [← he, geomCoinv_mk, extend_post]
  · rintro ⟨u, hu⟩
    exact (value_congr E ht Q hu).trans (value_post E ht Q u)

variable (f) in
/-- A Tate representative supported on the source. -/
def sourceClass (s : latRep F S E) (hi : ∀ g, (latRep F S E).ρ g s = s)
    (hz : post f E s = 0) : (pair f).H0 :=
  (pair f).classOf (total f E hs ht c.toCocycle₂ s 0 hi (by rw [hz]; simp [norm]))

include hT hc in
theorem sourceClass_zero (f : S.toGrp ⟶ T.toGrp) :
    sourceClass f E hs ht c 0 (fun _ => map_zero _) (map_zero _) = 1 := by
  unfold sourceClass
  exact total_of_mk_zero f E hs ht hT c hc 0 _ (map_zero _)

include hc in
theorem toTorsion_sourceClass (s : latRep F S E) (hi : ∀ g, (latRep F S E).ρ g s = s)
    (hz : post f E s = 0) : Q.toTorsion hS hT (sourceClass f E hs ht c s hi hz) = 1 := by
  apply toAdd.injective
  apply Subtype.ext
  unfold sourceClass
  rw [Q.toTorsion_total hS hT E hs ht c hc, map_zero, map_zero, map_zero]
  rfl

include hT hc in
theorem source_of_value_zero (s : latRep F S E) (x : latRep F T E)
    (hi : ∀ g, (latRep F S E).ρ g s = s) (hn : post f E s = norm E x)
    (hx : value E ht Q x = 0) :
    ∃ (t : latRep F S E) (hj : ∀ g, (latRep F S E).ρ g t = t) (hz : post f E t = 0),
      sourceClass f E hs ht c t hj hz =
        (pair f).classOf (total f E hs ht c.toCocycle₂ s x hi hn) := by
  obtain ⟨u, hu⟩ := (value_eq_zero_iff Q E hs ht x).mp hx
  let t := s - norm E u
  have hj (g : Gal(E/F)) : (latRep F S E).ρ g t = t := by
    rw [show t = s - norm E u from rfl, map_sub, hi, norm_invariant]
  have hz : post f E t = 0 := by
    rw [show t = s - norm E u from rfl, map_sub, hn, post_norm, norm_congr E hu, sub_self]
  have hn' : post f E t = norm E (0 : latRep F T E) := by rw [hz]; simp [norm]
  have hu' : post f E (norm E u) = norm E x := (post_norm f E u).trans (norm_congr E hu).symm
  have he := congrArg (pair f).classOf (total_add f E hs ht c.toCocycle₂ t (norm E u) 0 x
    hj hn' (norm_invariant E u) hu')
  rw [map_mul, total_relation f E hs ht hT c hc u x hu' hu, mul_one] at he
  refine ⟨t, hj, hz, he.symm.trans ?_⟩
  simp only [t, sub_add_cancel, zero_add]

end AtLevel

open AtLevel

namespace LatticePresentation

/-- A class has zero torsion coordinate exactly when it admits a
source representative above the prescribed lower bound. -/
theorem toTorsion_eq_one_iff (z : (pair f).H0) (D : Level F) :
    Q.toTorsion hS hT z = 1 ↔
      ∃ E : Level F, D ≤ E ∧ ∃ (hs : SplitsAt S E) (ht : SplitsAt T E) (c : RelativeIdeleCocycle F E),
        c.cohomologyClass = arithmeticClasses F E ∧
        ∃ (s : latRep F S E) (hi : ∀ g, (latRep F S E).ρ g s = s) (hz : post f E s = 0),
          sourceClass f E hs ht c s hi hz = z := by
  constructor
  · intro he
    obtain ⟨L, hL, hSL, hTL, d, hd, p, rfl⟩ := exists_total f hS hT z D
    rw [Q.toTorsion_totalClass hS hT L hSL hTL d hd] at he
    refine ⟨L, hL, hSL, hTL, d, hd, ?_⟩
    exact source_of_value_zero hT Q L hSL hTL d hd p.toAdd.val.1 p.toAdd.val.2
      p.toAdd.property.1 p.toAdd.property.2 (congrArg (fun y => y.toAdd.val) he)
  · rintro ⟨L, -, hSL, hTL, d, hd, s, hi, hz, rfl⟩
    exact toTorsion_sourceClass hS hT Q L hSL hTL d hd s hi hz

/-- There is no source obstruction when the map of geometric cocharacters
is injective. -/
theorem toTorsion_injective (hf : Function.Injective (cocharacterMap f)) :
    Function.Injective (Q.toTorsion hS hT) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  obtain ⟨L, -, hSL, hTL, d, hd, s, hi, he, rfl⟩ := (Q.toTorsion_eq_one_iff hS hT z ⊥).mp hz
  have h : s = 0 := by
    apply (cocharacterLattice.towerExtension_bijective F L (AlgebraicClosure F) S hSL).injective
    apply hf
    change cocharacterMap f (extend (T := S) L s) = cocharacterMap f (extend (T := S) L 0)
    rw [← extend_post, he, map_zero, map_zero, map_zero]
  subst s
  exact sourceClass_zero hT L hSL hTL d hd f

end LatticePresentation

end Langlands.Stabilization.TwistedElliptic.TorusClass
