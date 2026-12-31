import Langlands.Stabilization.TwistedElliptic.CentralRationalIndices
import Langlands.Stabilization.TwistedElliptic.CentralCharacterIndex
import Langlands.Stabilization.TwistedElliptic.CentralBoundary
import Langlands.Stabilization.TwistedElliptic.ConnectedShaFinitenessProof

/-! # The rational lifting index as a localization kernel -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global AdelicGroupPoints GaloisH1

namespace CentralSequence

private theorem relIndex_card {G C : Type*} [Group G] (P S : Subgroup G) (R : S → C → Prop)
    (hS : ∀ a, ∃ c, R a c) (hC : ∀ c, ∃ a, R a c)
    (he : ∀ a b c d, R a c → R b d → (c = d ↔ a.val⁻¹ * b.val ∈ P)) :
    P.relIndex S = Nat.card C := by
  choose f hf using hS
  have h (a b : S) : f a = f b ↔ QuotientGroup.leftRel (P.subgroupOf S) a b := by
    rw [QuotientGroup.leftRel_apply]
    exact he _ _ _ _ (hf a) (hf b)
  let g : S ⧸ P.subgroupOf S → C := Quotient.lift f fun a b => (h a b).mpr
  have hi : Function.Injective g := by
    intro a b
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y => exact fun e => Quotient.sound ((h x y).mp e)
  have hs : Function.Surjective g := by
    intro c
    obtain ⟨a, ha⟩ := hC c
    exact ⟨Quotient.mk _ a, (he _ _ _ _ (hf a) ha).mpr (by simp)⟩
  exact Nat.card_congr (Equiv.ofBijective g ⟨hi, hs⟩)

variable {F : Type u} [Field F] [NumberField F]
  {B H : GroupScheme (Spec (CommRingCat.of F))}
  {K : CommGroupScheme (Spec (CommRingCat.of F))} {k : K.toGrp ⟶ B} {π : B ⟶ H}

local notation "geo" => GaloisPoint.extend F (AlgebraicClosure F)
local notation "p" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F B H π)

private theorem principal_mem_iff [IsAffine H.X.left] (r s : RationalGroupPoints F H) :
    (∃ b : RationalGroupPoints F B, onPoints π (geo B b) = (geo H r)⁻¹ * geo H s) ↔
    (rational F H r)⁻¹ * rational F H s ∈ (rationalSubgroup F B).map p := by
  have hn (b : RationalGroupPoints F B) :
      (p) (rational F B b) = rational F H (B.affinePointsTarget π _ b) :=
    (DFunLike.congr_fun (rational_naturality F B π) b).symm
  rw [← map_inv, ← map_mul, ← map_inv, ← map_mul]
  constructor
  · rintro ⟨b, hb⟩
    rw [Boundary.onPoints_geo] at hb
    refine ⟨_, ⟨b, rfl⟩, ?_⟩
    rw [hn, GaloisPoint.extend_injective F (AlgebraicClosure F) H hb]
  · rintro ⟨_, ⟨b, rfl⟩, hb⟩
    rw [hn] at hb
    exact ⟨b, by rw [Boundary.onPoints_geo, rational_injective F H hb]⟩

/-- The relative index of the principal image counts the neutral fibre of `k` on
locally trivial Galois classes. -/
theorem liftingIndex_eq_card (h : CentralSequence k π) (hB : IsConnectedReductive B)
    (hH : IsConnectedReductive H) : liftingIndex π =
      Nat.card {c : ShaOne K.toGrp // GaloisH1.map k c.val = neutral B} := by
  have := hB.smooth
  have := hB.isAffineHom
  have := hH.isAffineHom
  have : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  let C := {c : ShaOne K.toGrp // GaloisH1.map k c.val = neutral B}
  let S := rationalSubgroup F H ⊓ (p).range
  let R (a : S) (c : C) : Prop :=
    ∃ (r : RationalGroupPoints F H) (x : Geom B) (z : GaloisZ1 K.toGrp),
      rational F H r = a.val ∧ onPoints π x = geo H r ∧ Quotient.mk _ z = c.val.val ∧
      ∀ σ : Gal F, onPoints k (z.val.val σ) = x * (σ • x)⁻¹
  refine relIndex_card _ S R ?_ ?_ ?_
  · intro a
    obtain ⟨r, hr⟩ := a.property.1
    obtain ⟨x, hx⟩ := Boundary.surjective h (geo H r)
    obtain ⟨z, hz⟩ := Boundary.cocycle h hx
    obtain ⟨t, ht⟩ := (Boundary.local_iff h hx hz).mp (hr.symm ▸ a.property.2)
    exact ⟨⟨⟨Quotient.mk _ z, z, t, rfl, ht⟩, (Boundary.neutral_iff z).mpr ⟨x, hz⟩⟩,
      r, x, z, hr, hx, rfl, hz⟩
  · intro c
    obtain ⟨z, t, he, ht⟩ := c.val.property
    have hn := c.property
    rw [← he] at hn
    obtain ⟨x, hx⟩ := (Boundary.neutral_iff z).mp hn
    obtain ⟨r, hr⟩ := Boundary.descend h hx
    exact ⟨⟨rational F H r, ⟨r, rfl⟩, (Boundary.local_iff h hr hx).mpr ⟨t, ht⟩⟩,
      r, x, z, rfl, hr, he, hx⟩
  · rintro a b c d ⟨r, x, z, ha, hr, hc, hx⟩ ⟨s, y, w, hb, hs, hd, hy⟩
    rw [Subtype.ext_iff, Subtype.ext_iff, ← hc, ← hd, Boundary.eq_iff h hx hy, hr, hs,
      ← ha, ← hb, principal_mem_iff]

end CentralSequence

open CentralSequence

/-- Finiteness of both rational indices and the cohomological formula for the lifting index. -/
theorem centralRationalIndices : CentralRationalIndicesStatement.{u} := by
  intro F _ _ B H K k π h hK hB hH
  have he := liftingIndex_eq_card h hB hH
  refine ⟨characterIndex_pos h hK hB, ?_, he⟩
  rw [he]
  have := connectedShaFiniteness hK
  have hn : Nonempty {c : ShaOne K.toGrp // GaloisH1.map k c.val = neutral B} := by
    exact ⟨⟨⟨neutral K.toGrp, ⟨⟨fun _ => 1, fun _ _ => by simp⟩, IsLocallyConstant.const 1⟩,
    1, rfl, fun _ => by simp⟩, by
      apply Quotient.sound
      refine ⟨1, fun σ => ?_⟩
      change 1 = (1 : Geom B)⁻¹ * onPoints k 1 * σ • (1 : Geom B)
      simp⟩⟩
  exact Nat.card_pos

end Langlands.Stabilization.TwistedElliptic
