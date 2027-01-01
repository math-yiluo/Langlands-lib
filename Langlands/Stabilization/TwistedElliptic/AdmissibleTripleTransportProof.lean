import Langlands.Stabilization.TwistedElliptic.AdmissibleTripleTransport
import Langlands.Stabilization.TwistedElliptic.EndoscopicPairTransportProof

/-! # Extending a pair along a prescribed stable identification -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace AdmissibleTriple

theorem inputs_iff : Inputs.{u} ↔ TransportInputs.{u} ∧ EllipticTorusIdentificationStatement.{u} := by
  constructor
  · intro h
    exact ⟨⟨h.pairs,h.adelic,h.duality,h.roots,h.preTorus,h.preCharacter,h.space,h.restriction,
      h.enlargement,h.measure⟩, endoscopicPair_iff_identification.mp h.torus⟩
  · rintro ⟨h,hi⟩
    exact ⟨h.pairs,endoscopicPair_iff_identification.mpr hi,h.adelic,h.duality,h.roots,
      h.preTorus,h.preCharacter,h.space,h.restriction,h.enlargement,h.measure⟩

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}

/-- Any extension up to pair equivalence already supplies an identified torus. -/
theorem identified_of_equivalent (U : AdmissibleTriple D) {P : AdmissiblePair D}
    (h : P.Equivalent U.pair) : P.base.HasIdentifiedTorus := by
  obtain ⟨y,C,hC,_⟩ := h
  exact ⟨U.A.E.torus,U.pair.base.point,y,U.A.D.elliptic,hC.1,U.alignment.contains⟩

/-- Build the marked endoscopy on the same torus and with the restricted character. -/
private theorem aligned (hG : IsConnectedReductive G) (H : TransportInputs.{u})
    (P : AdmissiblePair D) (hP : P.base.Elliptic) (T : EndoscopicTorus L) (ht : T.Elliptic)
    (a : T.Alignment P.base) : ∃ U : AdmissibleTriple D, U.pair = P ∧ U.A.E.torus = T := by
  have hc := (((H.restriction hG D P.base hP).1 T ht a.contains).2 a).1
  obtain ⟨ψ,hψ,_⟩ := a.restrict_exists hc P.character
  obtain ⟨x,hx⟩ := a.contains
  obtain ⟨_,hg,hd⟩ := endoscopicPairTransport L
  have hq := T.rational_of_descent D (hg T) x ((hd hG D P.base).2 T x hx)
  let E : EndoscopicPair L := ⟨T,ψ⟩
  obtain ⟨d⟩ := E.descent_exists ht H.adelic H.duality H.roots H.preTorus H.preCharacter
  obtain ⟨ho,hk⟩ := H.roots T
  obtain ⟨K⟩ := (H.space T d.κ (hg T) ho (hk d.κ)).1
  exact ⟨⟨P,hP,⟨E,d,hg T,ho,hk d.κ,K⟩,a,hψ,T.conorm x,⟨x,hx,rfl⟩,hq⟩,rfl,rfl⟩

/-- Transport the original character directly to a resolution aligned with
`T`, keeping the specified identifying element `y`. -/
theorem exists_of_identification (hG : IsConnectedReductive G) (H : TransportInputs.{u})
    (P : AdmissiblePair D) (hP : P.base.Elliptic) (T : EndoscopicTorus L) (r y : Geom L.group)
    (ht : T.Elliptic) (hi : D.Identifies P.base.point r y) (hr : r ∈ T.incl.range) :
    ∃ U : AdmissibleTriple D, P.Carries U.pair y ∧ U.pair.base.point = r ∧ U.A.E.torus = T := by
  have hs : D.IsSpecialPoint r := by
    obtain ⟨_,B,_,hb,_,hs,_⟩ := hi.2
    exact ⟨B,hb,hs⟩
  obtain ⟨X,rfl⟩ := SpecialData.exists_of_special hG H.enlargement H.measure r hs
  have hx : X.Elliptic := by
    have h := (H.pairs hG D P.base).2 X y
    obtain ⟨C,hC⟩ := h.1 hi
    exact (h.2 C hC).1.mp hP
  obtain ⟨Y,he,⟨a⟩⟩ := ((H.restriction hG D X hx).1 T ht hr).1
  have hi' : D.Identifies P.base.point Y.point y := by rw [he]; exact hi
  obtain ⟨ν,hν⟩ := P.base.carries_exists hG H.pairs Y y hi' P.character
  have hp : P.Carries (Y.pair ν) y := hν
  have hy := (AdmissiblePair.elliptic_iff hG H.pairs (show P.Equivalent (Y.pair ν) from ⟨y,hp⟩)).mp hP
  obtain ⟨U,hu,ht'⟩ := aligned hG H (Y.pair ν) hy T ht a
  refine ⟨U,?_,?_,ht'⟩
  · rw [hu]; exact hp
  · rw [hu]; exact he

theorem extension_iff (hG : IsConnectedReductive G) (H : TransportInputs.{u})
    (P : AdmissiblePair D) (hP : P.base.Elliptic) :
    (∃ U : AdmissibleTriple D, P.Equivalent U.pair) ↔ P.base.HasIdentifiedTorus := by
  constructor
  · rintro ⟨U,hU⟩
    exact U.identified_of_equivalent hU
  · rintro ⟨T,r,y,ht,hi,hr⟩
    obtain ⟨U,hU,_,_⟩ := exists_of_identification hG H P hP T r y ht hi hr
    exact ⟨U,y,hU⟩

end AdmissibleTriple

theorem admissibleTripleTransport : AdmissibleTripleTransportStatement.{u} := by
  refine ⟨AdmissibleTriple.inputs_iff,?_⟩
  intro F _ _ L G hG θ D H P hP
  have h := AdmissibleTriple.extension_iff hG H P hP
  exact ⟨AdmissibleTriple.exists_of_identification hG H P hP,h,
    fun hc => h.mpr (P.base.hasIdentifiedTorus_of_commutative hG hP hc)⟩

end Langlands.Stabilization.TwistedElliptic
