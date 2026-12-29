import Langlands.Stabilization.TwistedElliptic.ShaRelative
import Langlands.GroupScheme.Products

/-! # Localization of nonabelian degree-one classes on a product -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type} [Field F] (G H : GroupScheme (Spec (CommRingCat.of F)))

namespace GaloisH1

/-- The projection coordinates on affine points. -/
def affineProduct (A : CommAlgCat F) :
    (G ⊗ H).affinePoints A ≃* G.affinePoints A × H.affinePoints A :=
  productPointsEquiv G H _

theorem affine_ext {A : CommAlgCat F} {x y : (G ⊗ H).affinePoints A}
    (hx : (G ⊗ H).affinePointsTarget (fst G H) A x =
      (G ⊗ H).affinePointsTarget (fst G H) A y)
    (hy : (G ⊗ H).affinePointsTarget (snd G H) A x =
      (G ⊗ H).affinePointsTarget (snd G H) A y) : x = y :=
  (affineProduct G H A).injective (Prod.ext hx hy)

local notation "K" => CommAlgCat.of F (AlgebraicClosure F)

theorem geometric_ext {x y : Geom (G ⊗ H)}
    (hx : onPoints (fst G H) x = onPoints (fst G H) y)
    (hy : onPoints (snd G H) x = onPoints (snd G H) y) : x = y :=
  affine_ext G H (A := K) hx hy

theorem proj_fst (x : Geom G) (y : Geom H) :
    onPoints (fst G H) ((affineProduct G H K).symm (x, y)) = x :=
  congrArg Prod.fst ((affineProduct G H K).apply_symm_apply (x, y))

theorem proj_snd (x : Geom G) (y : Geom H) :
    onPoints (snd G H) ((affineProduct G H K).symm (x, y)) = y :=
  congrArg Prod.snd ((affineProduct G H K).apply_symm_apply (x, y))

/-- A pair of locally constant cocycles gives a cocycle on the product. -/
def pair (z : GaloisZ1 G) (t : GaloisZ1 H) : GaloisZ1 (G ⊗ H) :=
  ⟨⟨fun σ => (affineProduct G H K).symm (z.val.val σ, t.val.val σ), fun σ τ => by
      apply geometric_ext G H
      · rw [map_mul, onPoints_smul, proj_fst, proj_fst, proj_fst, z.val.property]
      · rw [map_mul, onPoints_smul, proj_snd, proj_snd, proj_snd, t.val.property]⟩,
    (z.property.prodMk t.property).comp (affineProduct G H K).symm⟩

theorem push_pair_fst (z : GaloisZ1 G) (t : GaloisZ1 H) :
    push (fst G H) (pair G H z t) = z :=
  Subtype.ext (Subtype.ext (funext fun _ => proj_fst G H _ _))

theorem push_pair_snd (z : GaloisZ1 G) (t : GaloisZ1 H) :
    push (snd G H) (pair G H z t) = t :=
  Subtype.ext (Subtype.ext (funext fun _ => proj_snd G H _ _))

theorem product_ext {c d : GaloisH1 (G ⊗ H)}
    (h₁ : map (fst G H) c = map (fst G H) d)
    (h₂ : map (snd G H) c = map (snd G H) d) : c = d := by
  obtain ⟨z, rfl⟩ := Quotient.exists_rep c
  obtain ⟨t, rfl⟩ := Quotient.exists_rep d
  change (Quotient.mk _ (push (fst G H) z) : GaloisH1 G) = Quotient.mk _ (push (fst G H) t) at h₁
  change (Quotient.mk _ (push (snd G H) z) : GaloisH1 H) = Quotient.mk _ (push (snd G H) t) at h₂
  obtain ⟨x, hx⟩ := Quotient.exact h₁
  obtain ⟨y, hy⟩ := Quotient.exact h₂
  apply Quotient.sound
  refine ⟨(affineProduct G H K).symm (x, y), fun σ => ?_⟩
  apply geometric_ext G H
  · rw [map_mul, map_mul, map_inv, onPoints_smul, proj_fst]
    exact hx σ
  · rw [map_mul, map_mul, map_inv, onPoints_smul, proj_snd]
    exact hy σ

end GaloisH1

namespace ShaOne

open GaloisH1

variable [NumberField F]

local notation "A" => CommAlgCat.of F (GeomAdeles F)

private theorem projected {P Q : GroupScheme (Spec (CommRingCat.of F))}
    (f : P ⟶ Q) (z : GaloisZ1 P) (x : P.affinePoints A) (σ : Gal F)
    (h : diagonal Q ((push f z).val.val σ) =
      P.affinePointsTarget f A x * (action Q σ (P.affinePointsTarget f A x))⁻¹) :
    P.affinePointsTarget f A (diagonal P (z.val.val σ)) =
      P.affinePointsTarget f A (x * (action P σ x)⁻¹) := by
  have hd : P.affinePointsTarget f A (diagonal P (z.val.val σ)) =
      diagonal Q ((push f z).val.val σ) := Category.assoc _ (z.val.val σ) f.hom.hom
  have ha : P.affinePointsTarget f A (action P σ x) =
      action Q σ (P.affinePointsTarget f A x) := Category.assoc _ x f.hom.hom
  rw [hd, h, map_mul, map_inv, ha]

theorem pair_locallyTrivial (z : GaloisZ1 G) (t : GaloisZ1 H)
    (x : G.affinePoints A) (y : H.affinePoints A)
    (hx : ∀ σ : Gal F, diagonal G (z.val.val σ) = x * (action G σ x)⁻¹)
    (hy : ∀ σ : Gal F, diagonal H (t.val.val σ) = y * (action H σ y)⁻¹) :
    IsLocallyTrivial (G := G ⊗ H) (Quotient.mk _ (pair G H z t)) := by
  let w := (affineProduct G H A).symm (x, y)
  have hw₁ : (G ⊗ H).affinePointsTarget (fst G H) A w = x :=
    congrArg Prod.fst ((affineProduct G H A).apply_symm_apply (x, y))
  have hw₂ : (G ⊗ H).affinePointsTarget (snd G H) A w = y :=
    congrArg Prod.snd ((affineProduct G H A).apply_symm_apply (x, y))
  refine ⟨pair G H z t, w, rfl, fun σ => ?_⟩
  apply affine_ext G H («A» := A)
  · apply projected (fst G H) (pair G H z t) w σ
    rw [push_pair_fst, hw₁, hx]
  · apply projected (snd G H) (pair G H z t) w σ
    rw [push_pair_snd, hw₂, hy]

/-- Product projections identify the adelic localization kernel with the
product of the two kernels. -/
def productEquiv : ShaOne (G ⊗ H) ≃ ShaOne G × ShaOne H :=
  Equiv.ofBijective (fun c => (ShaOne.map (fst G H) c, ShaOne.map (snd G H) c)) (by
    constructor
    · intro c d h
      exact Subtype.ext (product_ext G H (c := c.val) (d := d.val)
        (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h))
    · rintro ⟨c, d⟩
      obtain ⟨z, x, hz, hx⟩ := c.property
      obtain ⟨t, y, ht, hy⟩ := d.property
      refine ⟨⟨_, pair_locallyTrivial G H z t x y hx hy⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
      · change Quotient.mk _ (push (fst G H) (pair G H z t)) = c.val
        rw [push_pair_fst, hz]
      · change Quotient.mk _ (push (snd G H) (pair G H z t)) = d.val
        rw [push_pair_snd, ht])

theorem card_product :
    Nat.card (ShaOne (G ⊗ H)) = Nat.card (ShaOne G) * Nat.card (ShaOne H) := by
  rw [Nat.card_congr (productEquiv G H), Nat.card_prod]

end ShaOne

end Langlands.Stabilization.TwistedElliptic
