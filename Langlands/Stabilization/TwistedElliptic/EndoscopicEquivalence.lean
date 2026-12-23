import Langlands.Stabilization.TwistedElliptic.EndoscopicTransport

/-! # Equivalence of elliptic endoscopic pairs -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}

/-- An elliptic pair with its descended character and a marked endoscopic group. -/
structure EllipticEndoscopy (L : QuasiSplitChart F) where
  E : EndoscopicPair L
  D : E.Descent
  geometric : E.torus.Geometric
  orbits : E.torus.OrbitProperties
  system : E.torus.SystemProperties D.κ
  H : E.torus.Realization D.κ

namespace EllipticEndoscopy

variable (A B : EllipticEndoscopy L)

def I : PreIndex L := ⟨A.E.torus, A.D.κ, A.D.torus⟩

theorem good : A.I.Good := ⟨A.D.elliptic,A.geometric,A.orbits,A.system⟩

def M : A.E.Attachment := ⟨A.D.elliptic,A.geometric,A.D.κ,A.D.induces,A.H⟩

theorem exists_of_pair (E : EndoscopicPair L) (hE : E.Elliptic)
    (ht : EndoscopicPairStatement.{u}) (hd : AdelicCoefficientStatement.{u})
    (hc : GeometricCharacterStatement.{u}) (hr : EndoscopicRootsStatement.{u})
    (hp : PreTorusStatement.{u}) (ha : PreCharacterStatement.{u})
    (hs : EndoscopicSpaceStatement.{u}) : ∃ A : EllipticEndoscopy L, A.E = E := by
  obtain ⟨D⟩ := E.descent_exists hE hd hc hr hp ha
  have hg := (ht L).2.1 E.torus
  obtain ⟨ho,hk⟩ := hr E.torus
  obtain ⟨H⟩ := (hs E.torus D.κ hg ho (hk D.κ)).1
  exact ⟨⟨E,D,hg,ho,hk D.κ,H⟩,rfl⟩

/-- Transport both the root pairs and the character of the adelic class group. -/
def Carries (w : A.I.TorusMap B.I) : Prop :=
  ∃ C, A.I.Transports B.I w C ∧ ∀ z, B.D.character (C z) = A.D.character z

/-- Labesse IV.3.1. -/
def Equivalent : Prop := ∃ w, A.Carries B w

theorem carries_weyl (ht : EndoscopicTransportStatement.{u}) (w : MulAut A.I.T.Target)
    (hw : w ∈ A.I.Weyl) : A.Carries A w :=
  ⟨_,(ht A.I A.good).1 w hw,fun _ => rfl⟩

variable {A B} {K : EllipticEndoscopy L} {w : A.I.TorusMap B.I} {v : B.I.TorusMap K.I}

theorem Carries.symm (h : A.Carries B w) (ht : EndoscopicTransportStatement.{u}) :
    B.Carries A w.symm := by
  obtain ⟨C,hC,hχ⟩ := h
  refine ⟨_,((ht A.I A.good).2 B.I B.good).2.1 w C hC,fun z => ?_⟩
  exact (hχ (C.symm z)).symm.trans (congrArg B.D.character (C.apply_symm_apply z))

theorem Carries.trans (h : A.Carries B w) (k : B.Carries K v)
    (ht : EndoscopicTransportStatement.{u}) : A.Carries K (w.trans v) := by
  obtain ⟨C,hC,hχ⟩ := h
  obtain ⟨D,hD,hψ⟩ := k
  exact ⟨_,((ht A.I A.good).2 B.I B.good).2.2 K.I K.good w v C D hC hD,
    fun z => (hψ (C z)).trans (hχ z)⟩

theorem equivalence (ht : EndoscopicTransportStatement.{u}) :
    Equivalence (Equivalent (L := L)) := by
  constructor
  · exact fun A => ⟨1,A.carries_weyl ht 1 A.I.Weyl.one_mem⟩
  · rintro A B ⟨w,h⟩
    exact ⟨_,h.symm ht⟩
  · rintro A B K ⟨w,h⟩ ⟨v,k⟩
    exact ⟨_,h.trans k ht⟩

theorem Carries.geometric (h : A.Carries B w) : ∃ x, A.I.T.Carries B.I.T x w := by
  obtain ⟨_,hC,_⟩ := h
  exact hC.1.1

variable (A B)

/-- The torus map induced by an isomorphism up to geometric conjugacy. -/
def Compatible (w : A.I.TorusMap B.I) (e : A.M.group ≅ B.M.group) : Prop :=
  ∃ y : Geom B.M.group, ∀ a, onPoints e.hom (A.M.incl a) = y * B.M.incl (w a) * y⁻¹

/-- The maximal torus is elliptic if every rational cocharacter has central image. -/
def EllipticTorus {U : CommGroupScheme (Spec (CommRingCat.of F))} (i : U.toGrp ⟶ A.M.group) :
    Prop := IsMaximalTorus i ∧ ∀ c : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ U.toGrp,
      ∀ t, IsCentralPoint (onPoints (c ≫ i) t)

/-- Realization of a prescribed elliptic torus in the same equivalence class. -/
def Occurs {U : CommGroupScheme (Spec (CommRingCat.of F))} (i : U.toGrp ⟶ A.M.group) : Prop :=
  ∃ (B : EllipticEndoscopy L) (w : B.I.TorusMap A.I), B.Carries A w ∧
    ∃ (e : B.M.group ≅ A.M.group), B.Compatible A w e ∧
      ∃ f : B.E.torus.coinv.toGrp ≅ U.toGrp, B.H.i ≫ e.hom = f.hom ≫ i

end EllipticEndoscopy

/-- Labesse IV.3.2, including the comparison of marked tori up to conjugacy. -/
def EndoscopicEquivalenceStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (A : EllipticEndoscopy L),
    (∀ (B : EllipticEndoscopy L) (w : A.I.TorusMap B.I),
      A.Carries B w → ∃ e, A.Compatible B w e) ∧
    ∀ (U : CommGroupScheme (Spec (CommRingCat.of F))) (i : U.toGrp ⟶ A.M.group),
      A.EllipticTorus i → A.Occurs i

namespace EllipticEndoscopy

variable {A B : EllipticEndoscopy L} {w : A.I.TorusMap B.I} {e : A.M.group ≅ B.M.group}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} (D : TwistedInnerForm θ L)

theorem Compatible.preserves (he : A.Compatible B w e) (hw : A.Carries B w) :
    A.M.PreservesTwist D B.M e := by
  obtain ⟨x,hx⟩ := hw.geometric
  obtain ⟨y,hy⟩ := he
  intro σ
  have h := (hy (A.E.torus.centralTwist D σ)).trans
    (congrArg (fun b => y * B.M.incl b * y⁻¹) (hx.centralTwist D A.geometric B.geometric σ))
  change onPoints e.hom (A.M.z D σ) = y * B.M.z D σ * y⁻¹ at h
  rw [← (commute_of_mem_center (B.M.z_central D σ) y).eq, mul_inv_cancel_right] at h
  exact h

theorem Equivalent.compare (h : A.Equivalent B) (hs : EndoscopicEquivalenceStatement.{u}) :
    ∃ e : A.M.group ≅ B.M.group, A.M.PreservesTwist D B.M e := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨e,he⟩ := (hs A).1 B w hw
  exact ⟨e,he.preserves D hw⟩

end EllipticEndoscopy

end Langlands.Stabilization.TwistedElliptic
