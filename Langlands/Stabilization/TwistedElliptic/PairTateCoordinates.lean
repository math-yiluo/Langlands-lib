import Langlands.Stabilization.TwistedElliptic.PairTateExact

/-! # Coinvariant coordinates of an adelic Tate representative -/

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
  {S T : CommGroupScheme (Spec (CommRingCat.of F))} (f : S.toGrp ⟶ T.toGrp)
  {M : Type u} [AddCommGroup M] (ρ : Representation ℤ (Gal F) M)

/-- Integral presentation of a Galois module as the cokernel of a map of
geometric cocharacter lattices. The map on lattices may have a kernel. -/
structure LatticePresentation where
  proj : IntertwiningMap (geometricAction F T) ρ
  onto : Function.Surjective proj
  exact_iff : ∀ x, proj x = 0 ↔ ∃ y, cocharacterMap f y = x

namespace AtLevel

variable (E : Level F)
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj S).toGrp)
  (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)

abbrev extend := cocharacterLattice.towerExtension F E (AlgebraicClosure F) T

/-- Change from finite to absolute coinvariants, including their free part. -/
def geomCoinv : Coinvariants (integralAction (latRep F T E)) ≃ₗ[ℤ]
    Coinvariants (geometricAction F T) :=
  coinvariantsTransport (integralAction (latRep F T E)) (geometricAction F T)
    (AlgEquiv.restrictNormalHom E) (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F))
    (AddEquiv.ofBijective (extend (T := T) E)
      (cocharacterLattice.towerExtension_bijective F E (AlgebraicClosure F) T ht))
    (fun σ => cocharacterLattice.towerExtension_galois F E (AlgebraicClosure F) T ht
      (σ.restrictNormal E) σ (fun x => (σ.restrictNormal_commutes E x).symm))

theorem geomCoinv_mk (x : latRep F T E) :
    geomCoinv E ht (coinv (T := T) E x) = Coinvariants.mk (geometricAction F T)
      (extend (T := T) E x) := rfl

omit [NumberField F] in
theorem extend_post (s : latRep F S E) : extend (T := T) E (post f E s) =
    cocharacterMap f (extend (T := S) E s) :=
  TorusShaLattice.towerExtension_comp E.1 S (D := T) (Additive.ofMul f) s

omit [NumberField F] in
theorem coinv_norm (x : latRep F T E) : coinv (T := T) E (norm E x) =
    Fintype.card Gal(E/F) • coinv (T := T) E x := by
  change coinv (T := T) E (∑ g, (integralAction (latRep F T E)) g x) = _
  simp only [coinv, map_sum, Coinvariants.mk_self_apply, Finset.sum_const, Finset.card_univ]

variable {f ρ} (Q : LatticePresentation f ρ)

/-- Project the target cocharacter in geometric coinvariants. -/
def value : latRep F T E →+ Coinvariants ρ :=
  (Coinvariants.map _ _ Q.proj).toAddMonoidHom.comp
    ((geomCoinv E ht).toLinearMap.toAddMonoidHom.comp (coinv (T := T) E).toAddMonoidHom)

theorem value_eq (x : latRep F T E) : value E ht Q x =
    Coinvariants.mk ρ (Q.proj (extend (T := T) E x)) := rfl

theorem value_congr {x y : latRep F T E} (h : coinv (T := T) E x = coinv (T := T) E y) :
    value E ht Q x = value E ht Q y :=
  congrArg (Coinvariants.map _ _ Q.proj) (congrArg (geomCoinv E ht) h)

theorem value_post (s : latRep F S E) : value E ht Q (post f E s) = 0 := by
  rw [value_eq, (Q.exact_iff _).mpr ⟨_, (extend_post f E s).symm⟩, map_zero]

theorem value_torsion (s : latRep F S E) (x : latRep F T E) (hn : post f E s = norm E x) :
    value E ht Q x ∈ Submodule.torsion ℤ (Coinvariants ρ) := by
  refine (Submodule.mem_torsion_iff _).mpr
    ⟨⟨(Fintype.card Gal(E/F) : ℤ), mem_nonZeroDivisors_of_ne_zero
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)⟩, ?_⟩
  rw [Submonoid.smul_def]
  change ((Fintype.card Gal(E/F) : ℕ) : ℤ) • value E ht Q x = 0
  rw [natCast_zsmul, ← map_nsmul]
  refine (value_congr E ht Q ?_).trans (value_post E ht Q s)
  rw [map_nsmul, hn, coinv_norm]

/-- Take the torsion coinvariant of the second coordinate. -/
def coordinate : Multiplicative (admissible f E) →* Multiplicative (TorsionCoinvariants ρ) :=
  MonoidHom.mk' (fun p => ofAdd ⟨value E ht Q p.toAdd.val.2,
    value_torsion E ht Q p.toAdd.val.1 p.toAdd.val.2 p.toAdd.property.2⟩) (by
      intro p q
      apply toAdd.injective
      exact Subtype.ext (map_add (value E ht Q) p.toAdd.val.2 q.toAdd.val.2))

theorem coordinate_val (p : Multiplicative (admissible f E)) :
    (coordinate E ht Q p).toAdd.val = Coinvariants.mk ρ (Q.proj (extend (T := T) E p.toAdd.val.2)) :=
  rfl

theorem coordinate_relation (p : Multiplicative (admissible f E)) (hp : p ∈ relations f E) :
    coordinate E ht Q p = 1 := by
  obtain ⟨s, -, hx⟩ := hp
  apply toAdd.injective
  exact Subtype.ext ((value_congr E ht Q hx).trans (value_post E ht Q s))

variable (L : Level F) [Algebra E L] [IsScalarTower F E L] [IsScalarTower E L (AlgebraicClosure F)]
  (hsL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp)
  (htL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp)

include hs ht htL in
theorem exists_inflated (c : RelativeIdeleCocycle F E) (d : RelativeIdeleCocycle F L)
    (hc : c.cohomologyClass = arithmeticClasses F E) (hd : d.cohomologyClass = arithmeticClasses F L)
    (p : Multiplicative (admissible f E)) :
    ∃ q : Multiplicative (admissible f L),
      totalClass f L hsL htL d.toCocycle₂ q = totalClass f E hs ht c.toCocycle₂ p ∧
      coordinate L htL Q q = coordinate E ht Q p := by
  let s := p.toAdd.val.1
  let x := p.toAdd.val.2
  have hi : ∀ g, (latRep F S E).ρ g s = s := p.toAdd.property.1
  have hn : post f E s = norm E x := p.toAdd.property.2
  let q : admissible f L := ⟨(Module.finrank E L • latInclusion F S E L s, latInclusion F T E L x),
    fun g => by change (latRep F S L).ρ g (_ • latInclusion F S E L s) = _
                rw [map_nsmul, fixed_lat E hs L s hi],
    post_norm_lat f E ht L htL s x hn⟩
  refine ⟨ofAdd q, total_inflate f E hs ht L hsL htL c d hc hd s x hi hn, ?_⟩
  apply toAdd.injective
  apply Subtype.ext
  rw [coordinate_val, coordinate_val]
  exact congrArg (fun y => Coinvariants.mk ρ (Q.proj y))
    (Endoscopy.Cover.towerExtension_towerExtension F E L (AlgebraicClosure F) T x)

end AtLevel

end Langlands.Stabilization.TwistedElliptic.TorusClass
