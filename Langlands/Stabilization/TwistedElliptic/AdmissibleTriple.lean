import Langlands.Stabilization.TwistedElliptic.EndoscopicAutomorphism
import Langlands.Stabilization.TwistedElliptic.EndoscopicRestriction

/-! # Elliptic admissible triples and their conorms -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}

/-- Labesse IV.3.3 with auxiliary data on the same ambient torus and a marked conorm. -/
structure AdmissibleTriple (D : TwistedInnerForm θ L) where
  pair : AdmissiblePair D
  elliptic : pair.base.Elliptic
  A : EllipticEndoscopy L
  alignment : A.E.torus.Alignment pair.base
  restricts : alignment.Restricts pair.character A.E.character
  c : A.I.T.Target
  represents : A.E.torus.Represents pair.base.point c
  rational : A.E.torus.Rational D c

namespace AdmissibleTriple

/-- Statements used to construct triples from elliptic admissible pairs. -/
structure Inputs : Prop where
  pairs : SpecialPairsStatement.{u}
  torus : EndoscopicPairStatement.{u}
  adelic : AdelicCoefficientStatement.{u}
  duality : GeometricCharacterStatement.{u}
  roots : EndoscopicRootsStatement.{u}
  preTorus : PreTorusStatement.{u}
  preCharacter : PreCharacterStatement.{u}
  space : EndoscopicSpaceStatement.{u}
  restriction : EndoscopicRestrictionStatement.{u}
  enlargement : ConnectedEnlargementStatement.{u}
  measure : SpecialMeasureStatement.{u}

variable (U V : AdmissibleTriple D)

def point : U.A.M.FPoints D := ⟨U.A.M.incl U.c,(U.A.M.rational_incl D U.c).mpr U.rational⟩

theorem conorm : U.A.M.Conorm D U.pair.base.point U.point := ⟨U.c,U.represents,rfl⟩

theorem matches_iff (hG : IsConnectedReductive G) (hb : SpecialBracketStatement.{u})
    (hr : EndoscopicRestrictionStatement.{u}) (ω : Character G) :
    U.pair.Matches ω ↔ U.A.Matches D ω := by
  have h := ((hr hG D U.pair.base U.elliptic).1 U.A.E.torus U.A.D.elliptic
    U.alignment.contains).2 U.alignment
  exact U.alignment.matches_iff hG hb h.2.2 U.restricts ω

private theorem realized (H : Inputs.{u}) (E : EndoscopicPair L) (h : E.Elliptic) :
    ∃ A : EllipticEndoscopy L, A.E = E :=
  EllipticEndoscopy.exists_of_pair E h H.torus H.adelic H.duality H.roots H.preTorus
    H.preCharacter H.space

set_option maxHeartbeats 1500000 in
private theorem extend_aligned (hG : IsConnectedReductive G) (H : Inputs.{u})
    (P : AdmissiblePair D) (hP : P.base.Elliptic) (T : EndoscopicTorus L) (ht : T.Elliptic)
    (a : T.Alignment P.base) : ∃ U : AdmissibleTriple D, U.pair = P ∧ U.A.E.torus = T := by
  have hc := (((H.restriction hG D P.base hP).1 T ht a.contains).2 a).1
  obtain ⟨ψ,hψ,_⟩ := a.restrict_exists hc P.character
  obtain ⟨x,hx⟩ := a.contains
  have hr : T.Represents P.base.point (T.conorm x) := ⟨x,hx,rfl⟩
  have hq := T.rational_of_special H.torus hG P.base hr
  have aux : ∀ E : EndoscopicPair L, E = ⟨T,ψ⟩ → ∀ A : EllipticEndoscopy L, A.E = E →
      ∃ U : AdmissibleTriple D, U.pair = P ∧ U.A.E.torus = T := by
    rintro E rfl ⟨E',d,hg,ho,hs,K⟩ hE
    change E' = ⟨T,ψ⟩ at hE
    subst E'
    exact ⟨⟨P,hP,⟨_,d,hg,ho,hs,K⟩,a,hψ,T.conorm x,hr,hq⟩,rfl,rfl⟩
  obtain ⟨A,hA⟩ := realized H ⟨T,ψ⟩ ht
  exact aux _ rfl A hA

set_option maxHeartbeats 1500000 in
/-- Keep the point and transport its character by the identity while adapting the resolution. -/
theorem exists_with_torus (hG : IsConnectedReductive G) (H : Inputs.{u})
    (P : AdmissiblePair D) (hP : P.base.Elliptic) (T : EndoscopicTorus L) (ht : T.Elliptic)
    (hq : P.base.point ∈ T.incl.range) : ∃ U : AdmissibleTriple D,
      P.Carries U.pair 1 ∧ U.pair.base.point = P.base.point ∧ U.A.E.torus = T := by
  obtain ⟨Y,he,⟨a⟩⟩ := ((H.restriction hG D P.base hP).1 T ht hq).1
  have hi : D.Identifies P.base.point Y.point 1 := by
    rw [he]
    exact (H.pairs hG D P.base).1.1
  obtain ⟨ν,hν⟩ := P.base.carries_exists hG H.pairs Y 1 hi P.character
  have hp : P.Carries (Y.pair ν) 1 := hν
  have hy := (AdmissiblePair.elliptic_iff hG H.pairs (show P.Equivalent (Y.pair ν) from ⟨1,hp⟩)).mp hP
  obtain ⟨U,hu,ht'⟩ := extend_aligned hG H (Y.pair ν) hy T ht a
  refine ⟨U,?_,?_,ht'⟩
  · rw [hu]; exact hp
  · rw [hu]; exact he

set_option maxHeartbeats 1500000 in
/-- Choose a representative in an elliptic torus and carry the character with it. -/
theorem exists_of_pair (hG : IsConnectedReductive G) (H : Inputs.{u})
    (P : AdmissiblePair D) (hP : P.base.Elliptic) :
    ∃ U : AdmissibleTriple D, P.Equivalent U.pair := by
  obtain ⟨T,r,y,ht,hi,hr⟩ := ((H.torus L).2.2 hG D P.base).1 hP
  have hs : D.IsSpecialPoint r := by
    obtain ⟨_,B,_,hb,_,hs,_⟩ := hi.2
    exact ⟨B,hb,hs⟩
  obtain ⟨Y,rfl⟩ := SpecialData.exists_of_special hG H.enlargement H.measure r hs
  obtain ⟨ν,hν⟩ := P.base.carries_exists hG H.pairs Y y hi P.character
  have hp : P.Carries (Y.pair ν) y := hν
  have hy := (AdmissiblePair.elliptic_iff hG H.pairs (show P.Equivalent (Y.pair ν) from ⟨y,hp⟩)).mp hP
  obtain ⟨U,hu,_⟩ := exists_with_torus hG H (Y.pair ν) hy T ht hr
  exact ⟨U,y * 1,AdmissiblePair.carries_mul hG H.pairs hp hu⟩

/-- The same geometric conjugator carries the point with its character and the torus.
The torus convention uses conjugation on the left, while the pair uses it on the right. -/
def Carries (x : Geom L.group) (w : U.A.I.TorusMap V.A.I) : Prop :=
  U.pair.Carries V.pair x ∧ U.A.I.T.Carries V.A.I.T x⁻¹ w ∧ U.A.Carries V.A w

def Equivalent : Prop := ∃ x w, U.Carries V x w

/-- The comparison of marked tori has discrepancy in the stable centralizer. -/
def StableMarking (w : U.A.I.TorusMap V.A.I) (e : U.A.M.group ≅ V.A.M.group) : Prop :=
  w U.c = V.c ∧ ∃ y : Geom V.A.M.group,
    (∀ a, onPoints e.hom (U.A.M.incl a) = y * V.A.M.incl (w a) * y⁻¹) ∧
    ∀ σ : Gal F, y⁻¹ * (σ • y) ∈ V.A.stableGroup V.point.val

/-- Conorm comparison using an isomorphism attached to an endoscopic equivalence. -/
def Corresponds : Prop := ∃ w, U.A.Carries V.A w ∧
  ∃ e, U.A.Compatible V.A w e ∧ V.A.Stable V.point.val (onPoints e.hom U.point.val)

end AdmissibleTriple

/-- Geometric comparison for IV.3.4 and the reverse identification used to index V.4.2. -/
def AdmissibleTripleStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} (_hG : IsConnectedReductive G) {θ : G ≅ G}
    {D : TwistedInnerForm θ L} (U V : AdmissibleTriple D),
    (U.pair.Equivalent V.pair → U.Equivalent V) ∧
    (∀ x w, U.Carries V x w → ∀ e, U.A.Compatible V.A w e → U.StableMarking V w e) ∧
    (U.Corresponds V → U.pair.Equivalent V.pair)

namespace AdmissibleTriple

variable {U V : AdmissibleTriple D}

theorem StableMarking.stable {w : U.A.I.TorusMap V.A.I} {e : U.A.M.group ≅ V.A.M.group}
    (h : U.StableMarking V w e) : V.A.Stable V.point.val (onPoints e.hom U.point.val) := by
  obtain ⟨hw,y,hy,hσ⟩ := h
  refine ⟨y⁻¹,?_,fun σ => ?_⟩
  · rw [inv_inv]
    exact ((hy U.c).trans (congrArg (fun c => y * V.A.M.incl c * y⁻¹) hw)).symm
  · rw [smul_inv',inv_inv]
    exact hσ σ

theorem equivalent_iff (hG : IsConnectedReductive G) (ht : AdmissibleTripleStatement.{u}) :
    U.Equivalent V ↔ U.pair.Equivalent V.pair := by
  refine ⟨?_,(ht hG U V).1⟩
  rintro ⟨x,w,h⟩
  exact ⟨x,h.1⟩

theorem equivalence (hG : IsConnectedReductive G) (ht : AdmissibleTripleStatement.{u})
    (hp : SpecialPairsStatement.{u}) (D : TwistedInnerForm θ L) :
    Equivalence (Equivalent (D := D)) := by
  have he := AdmissiblePair.equivalence hG hp D
  constructor
  · exact fun U => (equivalent_iff hG ht).mpr (he.refl U.pair)
  · exact fun h => (equivalent_iff hG ht).mpr (he.symm ((equivalent_iff hG ht).mp h))
  · exact fun h k => (equivalent_iff hG ht).mpr
      (he.trans ((equivalent_iff hG ht).mp h) ((equivalent_iff hG ht).mp k))

theorem corresponds_iff (hG : IsConnectedReductive G) (ht : AdmissibleTripleStatement.{u})
    (hs : EndoscopicEquivalenceStatement.{u}) : U.Corresponds V ↔ U.pair.Equivalent V.pair := by
  refine ⟨(ht hG U V).2.2, fun h => ?_⟩
  obtain ⟨x,w,hw⟩ := (ht hG U V).1 h
  obtain ⟨e,he⟩ := (hs U.A).1 V.A w hw.2.2
  exact ⟨w,hw.2.2,e,he,((ht hG U V).2.1 x w hw e he).stable⟩

theorem compare (hG : IsConnectedReductive G) (ht : AdmissibleTripleStatement.{u})
    (hs : EndoscopicEquivalenceStatement.{u}) (h : U.pair.Equivalent V.pair) :
    ∃ e : U.A.M.group ≅ V.A.M.group, U.A.M.PreservesTwist D V.A.M e ∧
      V.A.Stable V.point.val (onPoints e.hom U.point.val) := by
  obtain ⟨w,hw,e,he,hp⟩ := (corresponds_iff hG ht hs).mpr h
  exact ⟨e,he.preserves D hw,hp⟩

end AdmissibleTriple

end Langlands.Stabilization.TwistedElliptic
