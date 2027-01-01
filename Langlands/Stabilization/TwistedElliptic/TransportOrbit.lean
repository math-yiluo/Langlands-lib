import Langlands.Stabilization.TwistedElliptic.TransportRatios

/-! # The orbit of the character under geometric self-transports -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Stabilization.TwistedElliptic.EllipticEndoscopy

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization
  Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization EndoscopicTorus MatrixPairing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F} (A : EllipticEndoscopy L)

private theorem self_functorial : A.I.Functorial A.I :=
  (endoscopicTransport A.I A.good).2 A.I A.good

/-- Geometric actions preserving the pre-index, before imposing character invariance. -/
def preAut : Subgroup (MulAut A.I.T.Target) where
  carrier := {w | A.I.Related A.I w}
  one_mem' := ((endoscopicTransport A.I A.good).1 1 A.I.Weyl.one_mem).1
  mul_mem' := by
    intro w v hw hv
    obtain ⟨d,hd⟩ := A.self_functorial.1 w hw
    obtain ⟨e,he⟩ := A.self_functorial.1 v hv
    exact (A.self_functorial.2.2 A.I A.good v w e d ⟨hv,he⟩ ⟨hw,hd⟩).1
  inv_mem' := by
    intro w hw
    obtain ⟨d,hd⟩ := A.self_functorial.1 w hw
    exact (A.self_functorial.2.1 w d ⟨hw,hd⟩).1

theorem preAut_finite : Finite A.preAut := by
  have hle : A.preAut ≤ A.I.T.weyl := fun _ h => h.1
  let _ := (endoscopicWeyl A.I.T A.geometric A.orbits).1.1
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective _)

theorem aut_le_preAut : A.Aut ≤ A.preAut := by
  intro w hw
  obtain ⟨_,hc,_⟩ := (A.mem_aut endoscopicTransport w).mp hw
  exact hc.1

/-- The canonical transport of the pre-index class group. -/
def preAction (w : A.preAut) : A.I.Space ≃ₜ* A.I.Space :=
  (A.self_functorial.1 w.val w.property).choose

theorem preAction_spec (w : A.preAut) : A.I.Transports A.I w.val (A.preAction w) :=
  ⟨w.property,(A.self_functorial.1 w.val w.property).choose_spec⟩

local notation "ρ" => ratio (A := A) (A' := A)

theorem ratio_eq_iff (d e : A.I.Space ≃ₜ* A.I.Space) :
    ρ d = ρ e ↔ ∀ z, A.D.character (d.symm (e z)) = A.D.character z := by
  have hc (t : A.E.torus.R.ClassH0) :
      ρ d t = ρ e t ↔ A.D.character (d.symm (toPre A.D.torus t)) =
        A.D.character (e.symm (toPre A.D.torus t)) := by
    change _ / A.E.character t = _ / A.E.character t ↔ _
    exact div_left_inj
  constructor
  · intro he z
    obtain ⟨t,ht⟩ := toPre_surjective A.D.torus adelicCoefficient
      (preCharacter _ A.D.torus.torus A.D.anisotropic).1 (e z)
    have hz := (hc t).mp (DFunLike.congr_fun he t)
    rwa [ht,e.symm_apply_apply] at hz
  · intro h
    refine DFunLike.ext _ _ fun t => (hc t).mpr ?_
    have hz := h (e.symm (toPre A.D.torus t))
    rwa [e.apply_symm_apply] at hz

/-- The stabilizer of the transported character is the original geometric
self-equivalence group. -/
theorem preAction_ratio_eq (w v : A.preAut) :
    ρ (A.preAction w) = ρ (A.preAction v) ↔ w.val⁻¹ * v.val ∈ A.Aut := by
  have hf := A.self_functorial
  have hc : A.I.Transports A.I (w.val⁻¹ * v.val) ((A.preAction v).trans (A.preAction w).symm) :=
    hf.2.2 A.I A.good _ _ _ _ (A.preAction_spec v) (hf.2.1 _ _ (A.preAction_spec w))
  rw [A.ratio_eq_iff,A.mem_aut endoscopicTransport]
  constructor
  · exact fun h => ⟨_,hc,h⟩
  · rintro ⟨d,hd,hχ⟩
    rw [PreIndex.canonical_unique A.I A.I hd.2 hc.2] at hχ
    exact hχ

/-- Cosets of the character stabilizer parametrize the geometric ratios. -/
def transportOrbitEquiv : (A.preAut ⧸ A.Aut.subgroupOf A.preAut) ≃ transportRatios A := by
  let f : A.preAut → transportRatios A := fun w =>
    ⟨ρ (A.preAction w),w.val,_,A.preAction_spec w,rfl⟩
  have hf (w v : A.preAut) : f w = f v ↔
      (QuotientGroup.mk w : A.preAut ⧸ A.Aut.subgroupOf A.preAut) = QuotientGroup.mk v := by
    rw [Subtype.ext_iff,QuotientGroup.eq]
    exact A.preAction_ratio_eq w v
  let g : (A.preAut ⧸ A.Aut.subgroupOf A.preAut) → transportRatios A :=
    Quotient.lift f fun w v h => (hf w v).mpr (Quotient.sound h)
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | _ w =>
      induction b using Quotient.inductionOn with
      | _ v => exact (hf w v).mp
  · rintro ⟨_,w,d,hd,rfl⟩
    let u : A.preAut := ⟨w,hd.1⟩
    exact ⟨QuotientGroup.mk u,Subtype.ext (congrArg (ρ)
      (PreIndex.canonical_unique A.I A.I (A.preAction_spec u).2 hd.2))⟩

theorem transportRatios_finite : (transportRatios A).Finite := by
  let _ := A.preAut_finite
  exact Finite.of_equiv _ A.transportOrbitEquiv

theorem card_transportRatios : Nat.card (transportRatios A) * Nat.card A.Aut = Nat.card A.preAut := by
  have he := Nat.card_congr (Subgroup.subgroupOfEquivOfLe A.aut_le_preAut).toEquiv
  rw [← Nat.card_congr A.transportOrbitEquiv,← he,← Subgroup.index_eq_card,
    Subgroup.index_mul_card]

theorem card_aut_outer : Nat.card A.Aut = A.outerIndex * Nat.card A.I.Weyl := by
  have he : Nat.card A.inner = Nat.card A.I.Weyl :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (A.weyl_le endoscopicTransport)).toEquiv
  rw [← he,outerIndex,Subgroup.index_mul_card]

end Langlands.Stabilization.TwistedElliptic.EllipticEndoscopy
