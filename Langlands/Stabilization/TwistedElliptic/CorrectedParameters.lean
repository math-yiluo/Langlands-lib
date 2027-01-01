import Langlands.Stabilization.TwistedElliptic.CorrectedEllipticStabilization
import Langlands.Stabilization.TwistedElliptic.ParameterSelection

/-! # Ordinary parameter of an additional endoscopic class -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer GaloisH1 Adelic OrbitalAverage

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Corrected

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
  {hG : IsConnectedReductive G} {ω : Character G} {J : MW.Frame L}
  {ha : EndoscopicAutomorphismStatement.{u}} {B : EllipticEndoscopy L}
  {Q : Set (EllipticEndoscopy L)}

theorem covered_iff_mem_tripleLabels (p : EllipticPoint hG θ) (X : LPair D)
    (hx : X.IsPrenorm p.val) : Covered J X ↔ MW.ellipticLabel D J p ∈ MW.tripleLabels D J := by
  rw [MW.ellipticLabel_eq D J p X hx]
  rfl

theorem sufficient_iff : Sufficient hG D J ↔
    ∀ p : EllipticPoint hG θ, MW.ellipticLabel D J p ∈ MW.tripleLabels D J := by
  constructor
  · intro h p
    obtain ⟨X, hx⟩ := prenormExistence hG θ L D p.val p.property.1
    exact (covered_iff_mem_tripleLabels p X hx).mp (h p X hx)
  · intro h p X hx
    exact (covered_iff_mem_tripleLabels p X hx).mpr (h p)

theorem Lift.covered_iff (v : Lift (hG := hG) D ω) : Covered J v.a.X ↔
    ∃ U : AdmissibleTriple D, D.SpecialPrenorm v.p.val U.pair.base.point :=
  (covered_iff_mem_tripleLabels v.p v.a.X v.a.prenorm).trans (MW.mem_tripleLabels_iff D J v.p)

/-- The label of an additional class, with the proof that it lies in the
complement. Independence of the chosen lift follows from `Indexing.label_eq`. -/
def extraLabel (z : Extra hG D ω J B ha) : ↥((MW.tripleLabels D J)ᶜ) :=
  let v := z.property.choose
  ⟨MW.ellipticLabel D J v.p, fun h => z.property.choose_spec.1
    ((covered_iff_mem_tripleLabels v.p v.a.X v.a.prenorm).mpr h)⟩

namespace Indexing

variable (H : Indexing hG D ω J Q ha) (b : Q)
include H

theorem stable (v w : Lift (hG := hG) D ω) (z : b.val.Classes D ha)
    (hv : v.Links b.val z.out) (hw : w.Links b.val z.out) :
    StablyConjugate hG θ v.p.val w.p.val := by
  apply (MW.ellipticLabel_eq_iff D J _ _).mp
  rw [MW.ellipticLabel_eq D J v.p v.a.X v.a.prenorm,
    MW.ellipticLabel_eq D J w.p w.a.X w.a.prenorm]
  exact H.unique b v w z hv hw

theorem label_eq (z : Extra hG D ω J b.val ha) (v : Lift (hG := hG) D ω)
    (hv : v.Links b.val z.val.out) : (extraLabel z).val = MW.ellipticLabel D J v.p :=
  (MW.ellipticLabel_eq_iff D J _ _).mpr
    (H.stable b z.property.choose v z.val z.property.choose_spec.2 hv)

theorem additional_iff (v : Lift (hG := hG) D ω) (z : b.val.Classes D ha)
    (hv : v.Links b.val z.out) : Additional hG D ω J b.val z.out ↔
      MW.ellipticLabel D J v.p ∉ MW.tripleLabels D J := by
  constructor
  · intro hz
    let a : Extra hG D ω J b.val ha := ⟨z, hz⟩
    rw [← H.label_eq b a v hv]
    exact (extraLabel a).property
  · exact fun h => ⟨v, mt (covered_iff_mem_tripleLabels v.p v.a.X v.a.prenorm).mp h, hv⟩

/-- Every matching character supplied by the realization clause at an omitted
parameter links to an additional class with exactly that parameter. -/
theorem realize_omitted (p : EllipticPoint hG θ)
    (hp : MW.ellipticLabel D J p ∉ MW.tripleLabels D J) :
    ∃ (R : Kappa.Resolution p) (T : EndoscopicTorus L) (_ : Marking D p R T),
    ∀ κ : Kappa.Matching p R ω, ∃ (A : EllipticEndoscopy L) (a : Marking D p R A.E.torus)
      (hr : ∀ t, κ.val (a.toRational t) = A.E.character t) (hm : A.Matches D ω),
      ∃ (c : Q) (z : Extra hG D ω J c.val ha),
        (Lift.mk p R κ A a hr hm).Links c.val z.val.out ∧
        (extraLabel z).val = MW.ellipticLabel D J p := by
  obtain ⟨R, T, a₀, h⟩ := H.realize p
  refine ⟨R, T, a₀, fun κ => ?_⟩
  obtain ⟨A, a, hr, hm, c, z, hl⟩ := h κ
  let v := Lift.mk p R κ A a hr hm
  let y : Extra hG D ω J c.val ha := ⟨z, (H.additional_iff c v z hl).mpr hp⟩
  exact ⟨A, a, hr, hm, c, y, hl, H.label_eq c y v hl⟩

end Indexing

/-- Regrouping the additional terms retains the class indices and the chosen
orbital data before summing over omitted labels. -/
theorem Measures.hasSum_extraLabel (m : Measures hG D ω J B ha) (g : B.FunctionSpace D)
    (hs : Summable (m.term g)) :
    HasSum (fun t : ↥((MW.tripleLabels D J)ᶜ) =>
      ∑' z : {z : Extra hG D ω J B ha // extraLabel z = t}, m.term g z.val)
      (∑' z, m.term g z) := hs.hasSum.tsum_fiberwise extraLabel

end Corrected
end Langlands.Stabilization.TwistedElliptic
