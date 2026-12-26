import Langlands.Stabilization.TwistedElliptic.PairTateCocycle

/-! # Relations in the finite-level Tate construction for a pair of tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField groupCohomology
open scoped MonoidalCategory TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.TorusClass

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

namespace AtLevel

attribute [local instance] level_numberField levelFintype

variable {F : Type} [Field F] [NumberField F]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))} (f : S.toGrp ⟶ T.toGrp)
  (E : Level F)
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj S).toGrp)
  (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
  (a : cocycles₂ (classRep F E))

attribute [local instance] pairC

theorem two_add (s u : latRep F S E) : two E hs a (s + u) = two E hs a s * two E hs a u := by
  funext p
  simp only [two, TensorProduct.tmul_add, map_add, toMul_add, Pi.mul_apply]

theorem one_add (x y : latRep F T E) : one E ht a (x + y) = one E ht a x * one E ht a y := by
  funext σ
  simp only [one, Tate.normZeroCochain, map_add, TensorProduct.tmul_add, Finset.sum_add_distrib,
    toMul_add, Pi.mul_apply]

omit [NumberField F] in
theorem norm_add (x y : latRep F T E) : norm E (x + y) = norm E x + norm E y := by
  simp only [norm, map_add, Finset.sum_add_distrib]

omit [NumberField F] in
theorem norm_sub (x y : latRep F T E) : norm E (x - y) = norm E x - norm E y := by
  simp only [norm, map_sub, Finset.sum_sub_distrib]

theorem total_add (s u : latRep F S E) (x y : latRep F T E)
    (hi : ∀ g, (latRep F S E).ρ g s = s) (hn : post f E s = norm E x)
    (hj : ∀ g, (latRep F S E).ρ g u = u) (hm : post f E u = norm E y) :
    total f E hs ht a (s + u) (x + y) (fun g => by rw [map_add, hi, hj])
      (by rw [map_add, hn, hm, norm_add]) =
      total f E hs ht a s x hi hn * total f E hs ht a u y hj hm := by
  exact Subtype.ext (Prod.ext (two_add E hs a s u)
    (Prod.ext (one_add E ht a x y) (Subsingleton.elim _ _)))

variable (hT : IsTorus T.toGrp) (c : RelativeIdeleCocycle F E)
  (hc : c.cohomologyClass = arithmeticClasses F E)

include hc in
/-- The zero source coordinate recovers the edge of the torus Tate isomorphism. -/
theorem total_zero_left (x : latRep F T E) (hn : post f E 0 = norm E x)
    (ξ : levelTorsion F T E)
    (hx : Representation.Coinvariants.mk (integralAction (latRep F T E)) x = ξ.val) :
    (pair f).classOf (total f E hs ht c.toCocycle₂ 0 x (fun _ => map_zero _) hn) =
      edge f (tate hT (Multiplicative.ofAdd (levelTransport F T E ht ξ))) := by
  choose b hb using fun p => QuotientGroup.mk_surjective (c p)
  obtain ⟨-, z, hz, hzξ, hzσ⟩ := levelDuality_witness F T E ht c hc b hb ξ x hx
  rw [tate_at, ← hzξ, edge_mk]
  apply congrArg (pair f).classOf
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _)))
  · change two E hs c.toCocycle₂ 0 = 1
    funext p
    simp only [two, TensorProduct.tmul_zero, map_zero, toMul_zero, Pi.one_apply]
  · change one E ht c.toCocycle₂ x = z.val
    funext σ
    rw [one, evalTensor_normZeroCochain F T E ht c b hb, hzσ]
    rfl

include hc hT in
/-- A cocharacter zero in the coinvariants gives the trivial class at source zero. -/
theorem total_of_mk_zero (x : latRep F T E) (hn : post f E 0 = norm E x)
    (hx : Representation.Coinvariants.mk (integralAction (latRep F T E)) x = 0) :
    (pair f).classOf (total f E hs ht c.toCocycle₂ 0 x (fun _ => map_zero _) hn) = 1 := by
  rw [total_zero_left f E hs ht hT c hc x hn 0 hx, map_zero, ofAdd_zero, map_one, map_one]

/-- Pairs of cocharacters satisfying the invariance and norm conditions. -/
def admissible : AddSubgroup (latRep F S E × latRep F T E) where
  carrier := {p | (∀ g, (latRep F S E).ρ g p.1 = p.1) ∧ post f E p.1 = norm E p.2}
  zero_mem' := ⟨fun _ => map_zero _, by simp [norm]⟩
  add_mem' := by
    rintro ⟨s,x⟩ ⟨u,y⟩ ⟨hi,hn⟩ ⟨hj,hm⟩
    exact ⟨fun g => (map_add _ s u).trans (congrArg₂ (· + ·) (hi g) (hj g)),
      (map_add _ s u).trans ((congrArg₂ (· + ·) hn hm).trans (norm_add E x y).symm)⟩
  neg_mem' := by
    rintro ⟨s,x⟩ ⟨hi,hn⟩
    refine ⟨fun g => (map_neg _ s).trans (congrArg Neg.neg (hi g)), ?_⟩
    change post f E (-s) = norm E (-x)
    rw [map_neg, show post f E s = norm E x from hn]
    simp only [norm, map_neg, Finset.sum_neg_distrib]

/-- The homomorphism before taking the quotient by the two relations. -/
def totalClass : Multiplicative (admissible f E) →* (pair f).H0 :=
  MonoidHom.mk' (fun p => (pair f).classOf
    (total f E hs ht a p.toAdd.val.1 p.toAdd.val.2 p.toAdd.property.1 p.toAdd.property.2)) (by
      intro p q
      exact (congrArg (pair f).classOf (total_add f E hs ht a _ _ _ _
        p.toAdd.property.1 p.toAdd.property.2 q.toAdd.property.1 q.toAdd.property.2)).trans
          (map_mul _ _ _))

abbrev coinv := Representation.Coinvariants.mk (integralAction (latRep F T E))

include hc hT in
/-- The norm relation also holds when the second coordinate is changed
by an element of the augmentation submodule. -/
theorem total_relation (s : latRep F S E) (x : latRep F T E)
    (hn : post f E (norm E s) = norm E x)
    (hx : coinv (T := T) E x = coinv (T := T) E (post f E s)) :
    (pair f).classOf (total f E hs ht c.toCocycle₂ (norm E s) x (norm_invariant E s) hn) = 1 := by
  let y : latRep F T E := post f E s
  have hy : post f E (norm E s) = norm E y := post_norm f E s
  have hn' : post f E 0 = norm E (x - y) := by
    rw [map_zero, norm_sub, ← hn, hy, sub_self]
  have hx' : coinv (T := T) E (x - y) = 0 := by rw [map_sub, hx]; exact sub_self _
  have hadd := congrArg (pair f).classOf
    (total_add f E hs ht c.toCocycle₂ 0 (norm E s) (x - y) y
      (fun _ => map_zero _) hn' (norm_invariant E s) hy)
  rw [map_mul, total_of_mk_zero f E hs ht hT c hc _ hn' hx', one_mul] at hadd
  replace hadd := hadd.trans (total_norm f E hs ht c.toCocycle₂ s)
  simpa only [zero_add, sub_add_cancel] using hadd

/-- The norm pairs and the changes by augmentation in the target.
The multiplicative tag lets the quotient map directly to adelic cohomology. -/
def relations : Subgroup (Multiplicative (admissible f E)) where
  carrier := {p | ∃ s : latRep F S E, p.toAdd.val.1 = norm E s ∧
    coinv (T := T) E p.toAdd.val.2 = coinv (T := T) E (post f E s)}
  one_mem' := by
    refine ⟨0, ?_, ?_⟩
    · change 0 = norm E (0 : latRep F S E)
      simp [norm]
    · rw [map_zero]; rfl
  mul_mem' := by
    rintro p q ⟨s, hs₁, hs₂⟩ ⟨u, hu₁, hu₂⟩
    refine ⟨s + u, ?_, ?_⟩
    · exact (congrArg₂ (· + ·) hs₁ hu₁).trans (norm_add E s u).symm
    · change coinv (T := T) E (p.toAdd.val.2 + q.toAdd.val.2) = _
      rw [map_add, hs₂, hu₂, map_add, map_add]
  inv_mem' := by
    rintro p ⟨s, hs₁, hs₂⟩
    refine ⟨-s, ?_, ?_⟩
    · change -p.toAdd.val.1 = norm E (-s)
      rw [hs₁]
      simp only [norm, map_neg, Finset.sum_neg_distrib]
    · change coinv (T := T) E (-p.toAdd.val.2) = _
      rw [map_neg, hs₂, map_neg, map_neg]

abbrev latticeQuotient := Multiplicative (admissible f E) ⧸ relations f E

/-- The finite-level Tate homomorphism on the lattice quotient. -/
def compare (hT : IsTorus T.toGrp) (hc : c.cohomologyClass = arithmeticClasses F E) :
    latticeQuotient f E →* (pair f).H0 :=
  QuotientGroup.lift _ (totalClass f E hs ht c.toCocycle₂) (by
    rintro p ⟨s, h, hx⟩
    have h' : post f E (norm E s) = norm E p.toAdd.val.2 :=
      (congrArg (post f E) h.symm).trans p.toAdd.property.2
    change (pair f).classOf (total f E hs ht c.toCocycle₂ p.toAdd.val.1 p.toAdd.val.2
      p.toAdd.property.1 p.toAdd.property.2) = 1
    simpa only [h] using (show (pair f).classOf (total f E hs ht c.toCocycle₂
      (norm E s) p.toAdd.val.2 (norm_invariant E s) h') = 1 from
        total_relation f E hs ht hT c hc s _ h' hx))

end AtLevel

end Langlands.Stabilization.TwistedElliptic.TorusClass
