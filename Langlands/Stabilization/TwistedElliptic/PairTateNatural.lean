import Langlands.Stabilization.TwistedElliptic.PairTateGlobal
import Langlands.Stabilization.TwistedElliptic.EndoscopicRestriction

/-! # Naturality of the adelic coordinate under a change of target torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.Stabilization.TwistedElliptic.TorusClass

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global Representation Multiplicative
open _root_.Langlands.Global Adelic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

universe u v

attribute [local instance] level_numberField levelFintype pairC

variable {F : Type} [Field F] [NumberField F]
  {S T U : CommGroupScheme (Spec (CommRingCat.of F))}
  (f : S.toGrp ⟶ T.toGrp) (v : T.toGrp ⟶ U.toGrp)

/-- Change the target by `v`, leaving the source unchanged. -/
def postMap : (pair f).Map (pair (f ≫ v)) where
  a := MonoidHom.id _
  b := classMap v
  c := 1
  actA _ _ := rfl
  actB := classMap_action v
  actC _ _ := rfl
  squareF x := classMap_comp f v x
  squareG _ := Subsingleton.elim _ _

namespace AtLevel

variable (E : Level F) (hs : SplitsAt S E) (ht : SplitsAt T E) (hu : SplitsAt U E)
  (c : RelativeIdeleCocycle F E)

omit [NumberField F] in
theorem post_comp (s : latRep F S E) : post (f ≫ v) E s = post v E (post f E s) := by
  let B := CommGroupScheme.baseChange (algebraBaseMap F E)
  change s ≫ B.map ((Additive.ofMul f : S ⟶ T) ≫ (Additive.ofMul v : T ⟶ U)) =
    (s ≫ B.map (Additive.ofMul f : S ⟶ T)) ≫ B.map (Additive.ofMul v : T ⟶ U)
  rw [Functor.map_comp, Category.assoc]

omit [NumberField F] in
theorem post_norm_comp (s : latRep F S E) (x : latRep F T E) (hn : post f E s = norm E x) :
    post (f ≫ v) E s = norm E (post v E x) := by
  rw [post_comp, hn, post_norm]

theorem postMap_total (s : latRep F S E) (x : latRep F T E)
    (hi : ∀ g, (latRep F S E).ρ g s = s) (hn : post f E s = norm E x) :
    (postMap f v).onH0 ((pair f).classOf (total f E hs ht c.toCocycle₂ s x hi hn)) =
    (pair (f ≫ v)).classOf (total (f ≫ v) E hs hu c.toCocycle₂ s (post v E x) hi
      (post_norm_comp f v E s x hn)) := by
  change (pair (f ≫ v)).classOf ((postMap f v).cycles _) = _
  exact congrArg (pair (f ≫ v)).classOf
    (Subtype.ext (Prod.ext rfl (Prod.ext (funext (one_map v E ht hu c.toCocycle₂ x))
      (Subsingleton.elim _ _))))

end AtLevel

namespace LatticePresentation

open AtLevel

variable {f v} (hS : IsTorus S.toGrp) (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
  {M : Type u} [AddCommGroup M] {ρ : Representation ℤ (Gal F) M}
  {N : Type v} [AddCommGroup N] {τ : Representation ℤ (Gal F) N}
  (P : LatticePresentation f ρ) (Q : LatticePresentation (f ≫ v) τ)
  (d : IntertwiningMap ρ τ) (hd : ∀ x, Q.proj (cocharacterMap v x) = d (P.proj x))

include hd in
theorem toTorsion_post_at (E : Level F) (hs : SplitsAt S E) (ht : SplitsAt T E) (hu : SplitsAt U E)
    (c : RelativeIdeleCocycle F E) (hc : c.cohomologyClass = arithmeticClasses F E)
    (p : Multiplicative (admissible f E)) :
    Q.toTorsion hS hU ((postMap f v).onH0 (totalClass f E hs ht c.toCocycle₂ p)) =
      torsionMap d (P.toTorsion hS hT (totalClass f E hs ht c.toCocycle₂ p)) := by
  let s := p.toAdd.val.1
  let x := p.toAdd.val.2
  have hi : ∀ g, (latRep F S E).ρ g s = s := p.toAdd.property.1
  have hn : post f E s = AtLevel.norm E x := p.toAdd.property.2
  let z := (pair f).classOf (total f E hs ht c.toCocycle₂ s x hi hn)
  apply toAdd.injective
  apply Subtype.ext
  change (Q.toTorsion hS hU ((postMap f v).onH0 z)).toAdd.val =
    Coinvariants.map ρ τ d (P.toTorsion hS hT z).toAdd.val
  unfold z
  rw [postMap_total f v E hs ht hu, Q.toTorsion_total hS hU E hs hu c hc,
    P.toTorsion_total hS hT E hs ht c hc, Coinvariants.map_mk, extend_post, hd]

include hd in
/-- Naturality of the torsion coordinate for an intertwiner of the
presented cokernels induced by postcomposition. -/
theorem toTorsion_post (z : (pair f).H0) :
    Q.toTorsion hS hU ((postMap f v).onH0 z) = torsionMap d (P.toTorsion hS hT z) := by
  obtain ⟨D, -, hD⟩ := split_larger F U hU ⊥
  obtain ⟨E, hE, hs, ht, c, hc, p, rfl⟩ := exists_total f hS hT z D
  let : Algebra D E := (IntermediateField.inclusion
    ((FiniteGaloisIntermediateField.le_iff _ _).mp hE)).toAlgebra
  have : IsScalarTower F D E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact toTorsion_post_at hS hT hU P Q d hd E hs ht (hD.baseChange_fieldTower F D E U.toGrp) c hc p

end LatticePresentation

end Langlands.Stabilization.TwistedElliptic.TorusClass
