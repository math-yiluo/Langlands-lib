import Langlands.Stabilization.TwistedElliptic.EndoscopicWeyl
import Langlands.Stabilization.TwistedElliptic.PreCharacter

/-! # Transport for the pre-endoscopic complex -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot TorusResolution Adelic EndoscopicTorus

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}

/-- A torus, a geometric character and the associated pre-endoscopic torus. -/
structure PreIndex (L : QuasiSplitChart F) where
  T : EndoscopicTorus L
  κ : T.DualPoint
  P : T.PreTorus κ

namespace PreIndex

variable (I J : PreIndex L)

def Good : Prop := I.T.Elliptic ∧ I.T.Geometric ∧ I.T.OrbitProperties ∧ I.T.SystemProperties I.κ

abbrev Space := (preClasses I.P).H0

abbrev Weyl := I.T.endoWeyl I.κ

abbrev TorusMap := I.T.Target ≃* J.T.Target

/-- `w σ(w)⁻¹` on the target torus. -/
def discrepancy (w : I.TorusMap J) (σ : Gal F) : MulAut J.T.Target :=
  (J.T.gal σ)⁻¹ |>.trans w.symm |>.trans (I.T.gal σ) |>.trans w

/-- The isomorphism is algebraic on the geometric quotient tori and carries
both members of each root and coroot pair. -/
def MatchesRoots (w : I.TorusMap J) : Prop :=
  ∃ e : geometric I.T.coinv ≅ geometric J.T.coinv,
    (∀ a, atGeom (CommGroupScheme.groupHom e.hom) a = w a) ∧
    ∀ p, p ∈ I.T.endoPairs I.κ ↔ (e.inv ≫ p.1, p.2 ≫ e.hom) ∈ J.T.endoPairs J.κ

/-- The geometric part of IV.3.1, with the direction of conjugation reversed. -/
def Related (w : I.TorusMap J) : Prop :=
  (∃ x, I.T.Carries J.T x w) ∧ I.MatchesRoots J w ∧ ∀ σ, I.discrepancy J w σ ∈ J.Weyl

/-- The geometric lifts on the tori in the three-term complexes. -/
structure Lift (w : I.TorusMap J) where
  x : Geom L.group
  carries : I.T.Carries J.T x w
  t : overClosure I.T.R.T.toGrp ≅ overClosure J.T.R.T.toGrp
  a : overClosure I.P.A.toGrp ≅ overClosure J.P.A.toGrp
  b : overClosure I.T.R.Tsc.toGrp ≅ overClosure J.T.R.Tsc.toGrp
  c : overClosure I.T.R.V.toGrp ≅ overClosure J.T.R.V.toGrp
  ambient : ∀ z, J.T.incl (geomIso t z) = x * I.T.incl z * x⁻¹
  target : ∀ z, J.T.conorm (geomIso t z) = w (I.T.conorm z)
  cover : ∀ z, onPoints J.T.R.r (geomIso b z) = geomIso t (onPoints I.T.R.r z)
  pre : ∀ z, onPoints (J.P.i ≫ J.T.j) (geomIso a z) = geomIso b (onPoints (I.P.i ≫ I.T.j) z)
  quotient : ∀ z, onPoints J.T.R.v (geomIso t z) = geomIso c (onPoints I.T.R.v z)

namespace Lift

variable {I J} {w : I.TorusMap J} (A : I.Lift J w)

/-- Split the lifted Weyl displacement into the pre-endoscopic coroot contribution
and a map through the quotient by the fixed subgroup. -/
structure Correction where
  Z : Gal F → (overClosure I.T.R.T.toGrp ⟶ overClosure J.P.A.toGrp)
  V : Gal F → (overClosure I.T.R.V.toGrp ⟶ overClosure J.T.R.Tsc.toGrp)
  W : Gal F → Gal F → (overClosure I.T.R.V.toGrp ⟶ overClosure J.P.A.toGrp)
  lcZ : IsLocallyConstant Z
  lcV : IsLocallyConstant V
  lcW : IsLocallyConstant fun p : Gal F × Gal F => W p.1 p.2
  center : ∀ σ z, onPoints I.T.R.v z = 1 → IsCentralPoint (I.T.incl z) → atGeom (Z σ) z = 1
  displacement : ∀ σ z, σ • geomIso A.t z / geomIso A.t (σ • z) =
    onPoints J.T.R.r (onPoints (J.P.i ≫ J.T.j) (atGeom (Z σ) (σ • z)) *
      atGeom (V σ) (σ • onPoints I.T.R.v z))
  second : ∀ σ τ z, onPoints (J.P.i ≫ J.T.j) (atGeom (W σ τ) ((σ * τ) • z)) =
    (σ • atGeom (V τ) (τ • z)) * atGeom (V σ) ((σ * τ) • z) /
      atGeom (V (σ * τ)) ((σ * τ) • z)

/-- The maps and homotopies of a cochain transport come from the specified
geometric maps, evaluated on representatives of adelic classes. -/
def Induces (B : A.Correction) (φ : (preClasses I.P).Transport (preClasses J.P)) : Prop :=
  (∀ z, φ.a (proj I.P.A z) = proj J.P.A (atWide A.a.hom z)) ∧
  (∀ z, φ.b (proj I.T.R.Tsc z) = proj J.T.R.Tsc (atWide A.b.hom z)) ∧
  (∀ z, φ.c (proj I.T.R.V z) = proj J.T.R.V (atWide A.c.hom z)) ∧
  (∀ σ z, φ.U σ (proj I.T.R.Tsc z) = proj J.P.A
    (atWide (B.Z σ) (wideMap I.T.R.r (action I.T.R.Tsc.toGrp σ z)))) ∧
  (∀ σ z, φ.V σ (proj I.T.R.V z) = proj J.T.R.Tsc (atWide (B.V σ) (action I.T.R.V.toGrp σ z))) ∧
  ∀ σ τ z, φ.W σ τ (proj I.T.R.V z) = proj J.P.A (atWide (B.W σ τ) (action I.T.R.V.toGrp (σ * τ) z))

end Lift

/-- Canonical identification including existence at each stage of the construction. -/
def Canonical (w : I.TorusMap J) (C : I.Space ≃ₜ* J.Space) : Prop :=
  Nonempty (I.Lift J w) ∧ ∀ A : I.Lift J w, Nonempty A.Correction ∧
    ∀ B : A.Correction, (∃ φ, A.Induces B φ) ∧ ∀ φ, A.Induces B φ → ∀ z, φ.onH0 z = C z

theorem canonical_unique {w : I.TorusMap J} {C C' : I.Space ≃ₜ* J.Space}
    (h : I.Canonical J w C) (h' : I.Canonical J w C') : C = C' := by
  obtain ⟨A⟩ := h.1
  obtain ⟨B⟩ := (h.2 A).1
  obtain ⟨φ,hφ⟩ := ((h.2 A).2 B).1
  ext z
  exact (((h.2 A).2 B).2 φ hφ z).symm.trans (((h'.2 A).2 B).2 φ hφ z)

/-- A geometric comparison equipped with its canonical isomorphism. -/
def Transports (w : I.TorusMap J) (C : I.Space ≃ₜ* J.Space) : Prop :=
  I.Related J w ∧ I.Canonical J w C

/-- The naturality requirements for the comparison of complexes. -/
def Functorial : Prop :=
  (∀ (w : I.TorusMap J), I.Related J w → ∃ C, I.Canonical J w C) ∧
  (∀ (w : I.TorusMap J) C, I.Transports J w C → J.Transports I w.symm C.symm) ∧
  ∀ (K : PreIndex L), K.Good → ∀ w v C D, I.Transports J w C → J.Transports K v D →
    I.Transports K (w.trans v) (C.trans D)

end PreIndex

/-- The abelianized identification used in Labesse IV.3.1. -/
def EndoscopicTransportStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (I : PreIndex L), I.Good →
    (∀ w ∈ I.Weyl, I.Transports I w (.refl _)) ∧ ∀ J : PreIndex L, J.Good → I.Functorial J

end Langlands.Stabilization.TwistedElliptic
