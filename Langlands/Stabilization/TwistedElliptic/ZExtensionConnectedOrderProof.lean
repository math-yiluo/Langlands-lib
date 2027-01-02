import Langlands.Stabilization.TwistedElliptic.ZExtensionConnectedOrder
import Langlands.Stabilization.TwistedElliptic.CentralOrderTools
import Langlands.Stabilization.TwistedElliptic.CentralAmbientPairProof
import Langlands.Stabilization.TwistedElliptic.InducedCentralLiftingProof
import Langlands.Stabilization.TwistedElliptic.TorusTamagawaIndexProof
import Langlands.Stabilization.TwistedElliptic.CocenterAmbient

/-! # Connected orders for z-extensions -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic CoeffComplex TorusClassOrder CentralSequence

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

namespace CentralSequence

variable {F : Type u} [Field F] [NumberField F]
    {K Q : CommGroupScheme (Spec (CommRingCat.of F))}

private theorem subsingleton_first (hK : IsInducedTorus K) :
    Subsingleton (H1 (classAction K)) := by
  suffices h : ∀ x : H1 (classAction K), x = 1 from ⟨fun a b => (h a).trans (h b).symm⟩
  intro x
  obtain ⟨c,rfl⟩ := QuotientGroup.mk_surjective x
  have hc (σ τ : Gal F) : c.val.2.1 (σ * τ) = c.val.2.1 σ * classAction K σ (c.val.2.1 τ) := by
    have e : classAction K σ (c.val.2.1 τ) * c.val.2.1 σ = 1 * c.val.2.1 (σ * τ) :=
      c.property.2.2.2.1 σ τ
    rw [one_mul] at e
    exact e.symm.trans (mul_comm _ _)
  obtain ⟨v,hv⟩ := (inducedTorusVanishing K hK).2 c.val.2.1 c.property.2.1 hc
  apply (QuotientGroup.eq_one_iff c).mpr
  refine ⟨(1,v⁻¹), Prod.ext (Subsingleton.elim _ _)
    (Prod.ext (funext fun σ => ?_) (Subsingleton.elim _ _))⟩
  change 1 * classAction K σ v⁻¹ / v⁻¹ = c.val.2.1 σ
  rw [map_inv, one_mul, div_inv_eq_mul, mul_comm, hv]

private theorem pair_order (hK : IsInducedTorus K) (hQ : IsTorus Q.toGrp)
    (f : K.toGrp ⟶ Q.toGrp) (hl : 0 < characterIndex f) :
    Nat.card (pair f).H0 = Nat.card (H1 (classAction Q)) * characterIndex f := by
  have : Subsingleton (H1 (pair f).α) := subsingleton_first hK
  have hx : Nat.card (H1 (pair f).α) = 1 := Nat.card_eq_one_iff_unique.mpr ⟨this, ⟨1⟩⟩
  have hy : Nat.card (pair f).firstOnOne.onH0.ker = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩
  have hz : Nat.card (pair f).firstOnTwo.onH0.ker = characterIndex f :=
    torusClassTwoKernel F K Q hK.isTorus hQ f hl
  have he := (pair f).pair_card
  rw [hx, hy, hz, one_mul, one_mul] at he
  exact he

end CentralSequence

/-- The only change of connected order in a z-extension is the character index. -/
theorem zExtensionConnectedOrder : ZExtensionConnectedOrderStatement.{u} := by
  intro F _ _ B H K k π h y z hy hz
  have hB := h.source_reductive
  have hH := h.target_reductive
  have hK := h.induced.isTorus
  have he : CentralSequence k π :=
    ⟨h.closed, (isCentral_iff_range_le_center k).mp h.central, h.quotient⟩
  obtain ⟨D,i,hi,hD⟩ := h.derived_simplyConnected
  obtain ⟨Q,q,_,hq,hQ,-⟩ := cocenterQuotientExistence F B D i hB hi
  have hQ' := hQ.isConnectedReductive_of_fieldSplitting
  obtain ⟨w,_,hw⟩ := exists_order hQ'
  have hyw := CocenterIntegration.order_eq hi hD hq hB hQ hQ' hy hw
  have hw' := TorusClassOrder.order Q hQ hw
  have hs : Nat.card (ShaOne B) = Nat.card (ShaOne H) := Nat.card_congr
    (Equiv.ofBijective _ (inducedCentralLifting k π h.induced he hB hH).2.2)
  have hs' := CocenterIntegration.card_sha hi hD hq hB hQ
  have hl := characterIndex_cocenter k hB hQ hi hq
  have hl' : 0 < characterIndex (k ≫ q) := by
    rw [hl]
    exact (centralRationalIndices k π he hK.isConnectedReductive_of_fieldSplitting hB hH).1
  have := hH.smooth
  have := hH.isAffineHom
  obtain ⟨R,rfl⟩ := hz
  rw [centralAmbientPair k π i q hK he hB hi hD hQ hq R, pair_order h.induced hQ _ hl',
    hl, ← hs, hs', hyw, hw', Nat.cast_mul, div_mul_eq_mul_div]

end Langlands.Stabilization.TwistedElliptic
