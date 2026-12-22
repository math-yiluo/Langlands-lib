import Langlands.Stabilization.TwistedElliptic.CochainTransport
import Langlands.Stabilization.TwistedElliptic.SpecialBracket

/-! # The canonical comparison for a rational special prenorm -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer GaloisH1

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G H I J : GroupScheme (Spec (CommRingCat.of F))}

namespace TorusResolution

/-- Evaluate a geometric group homomorphism over the algebraic closure. -/
def atGeom (h : overClosure G ⟶ overClosure H) (x : Geom G) : Geom H :=
  geomEquiv H (rationalPoints.map h ((geomEquiv G).symm x))

/-- Evaluate the same morphism over the geometric adele algebra. -/
def atWide (h : overClosure G ⟶ overClosure H) (x : WidePoints G) : WidePoints H :=
  Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H (GeomAdeles F)
    ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm x ≫ h.hom.hom)

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {i : I ⟶ G} {j : J ⟶ H} (R : TorusResolution i) (S : TorusResolution j)

/-- Adjust a given geometric map by the target stable subgroup to carry
one torus to the other, and lift to the two covering tori. -/
structure Alignment (e : Geom G → Geom H) where
  k : Geom J
  t : overClosure R.T.toGrp ≅ overClosure S.T.toGrp
  a : overClosure R.Ssc.toGrp ≅ overClosure S.Ssc.toGrp
  b : overClosure R.Tsc.toGrp ≅ overClosure S.Tsc.toGrp
  c : overClosure R.V.toGrp ≅ overClosure S.V.toGrp
  ambient : ∀ x, onPoints S.t (geomIso t x) = onPoints j k * e (onPoints R.t x) * (onPoints j k)⁻¹
  cover : ∀ x, onPoints S.r (geomIso b x) = geomIso t (onPoints R.r x)
  stable : ∀ x, onPoints S.f (geomIso a x) = geomIso b (onPoints R.f x)
  quotient : ∀ x, onPoints S.v (geomIso t x) = geomIso c (onPoints R.v x)

namespace Alignment

variable {R S} {e : Geom G → Geom H} (A : R.Alignment S e)

/-- Write the lift of the Galois discrepancy on `T` as a contribution
from the stable cover and a contribution factoring through `V`. -/
structure Correction where
  Z : Gal F → (overClosure R.T.toGrp ⟶ overClosure S.Ssc.toGrp)
  V : Gal F → (overClosure R.V.toGrp ⟶ overClosure S.Tsc.toGrp)
  W : Gal F → Gal F → (overClosure R.V.toGrp ⟶ overClosure S.Ssc.toGrp)
  lcZ : IsLocallyConstant Z
  lcV : IsLocallyConstant V
  lcW : IsLocallyConstant fun p : Gal F × Gal F => W p.1 p.2
  center : ∀ σ x, onPoints R.v x = 1 → IsCentralPoint (onPoints R.t x) → atGeom (Z σ) x = 1
  discrepancy : ∀ σ x, σ • geomIso A.t x / geomIso A.t (σ • x) =
    onPoints S.r (onPoints S.f (atGeom (Z σ) (σ • x)) * atGeom (V σ) (σ • onPoints R.v x))
  second : ∀ σ τ x, onPoints S.f (atGeom (W σ τ) ((σ * τ) • x)) =
    (σ • atGeom (V τ) (τ • x)) * atGeom (V σ) ((σ * τ) • x) /
      atGeom (V (σ * τ)) ((σ * τ) • x)

/-- All six maps of a transport on classes must agree on representatives
with the indicated geometric maps, with the Galois action applied first
for a semilinear correction. -/
def Induces (B : A.Correction) (φ : R.tori.classes.Transport S.tori.classes) : Prop :=
  (∀ x, φ.a (proj R.Ssc x) = proj S.Ssc (atWide A.a.hom x)) ∧
  (∀ x, φ.b (proj R.Tsc x) = proj S.Tsc (atWide A.b.hom x)) ∧
  (∀ x, φ.c (proj R.V x) = proj S.V (atWide A.c.hom x)) ∧
  (∀ σ x, φ.U σ (proj R.Tsc x) = proj S.Ssc
    (atWide (B.Z σ) (wideMap R.r (action R.Tsc.toGrp σ x)))) ∧
  (∀ σ x, φ.V σ (proj R.V x) = proj S.Tsc (atWide (B.V σ) (action R.V.toGrp σ x))) ∧
  ∀ σ τ x, φ.W σ τ (proj R.V x) = proj S.Ssc (atWide (B.W σ τ) (action R.V.toGrp (σ * τ) x))

end Alignment

/-- A single topological isomorphism is obtained for all choices. The
existence clauses rule out vacuous agreement. -/
def Canonical (e : Geom G → Geom H) (C : R.ClassH0 ≃ₜ* S.ClassH0) : Prop :=
  Nonempty (R.Alignment S e) ∧ ∀ A : R.Alignment S e, Nonempty A.Correction ∧
    ∀ B : A.Correction, (∃ φ, A.Induces B φ) ∧ ∀ φ, A.Induces B φ → ∀ z, φ.onH0 z = C z

theorem canonical_unique {e : Geom G → Geom H} {C C' : R.ClassH0 ≃ₜ* S.ClassH0}
    (h : R.Canonical S e C) (h' : R.Canonical S e C') : C = C' := by
  obtain ⟨A⟩ := h.1
  obtain ⟨B⟩ := (h.2 A).1
  obtain ⟨φ, hp⟩ := ((h.2 A).2 B).1
  ext z
  exact (((h.2 A).2 B).2 φ hp z).symm.trans (((h'.2 A).2 B).2 φ hp z)

end TorusResolution

variable {θ : G ≅ G} {L : QuasiSplitChart F} {q : Geom L.group}
  {M : StableModel L q} {R : TorusResolution M.i}

/-- The equality of split components for the descended special centralizer. -/
def StableModel.Elliptic (M : StableModel L q) : Prop :=
  ∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (a : A.toGrp ⟶ M.I),
    IsSplitComponent a ∧ IsTwistedSplitComponent L.twist (a ≫ M.i)

namespace Enlargement

variable (P : Enlargement M R) (D : TwistedInnerForm θ L) {hG : IsConnectedReductive G}
  {p : rationalPoints G} (T : TorusResolution (stableι hG θ p))

/-- The comparison on the ambient image and on the graph of the change
of base point `c ↦ w ψ(c)`. -/
def Compatible (w : Geom L.group) (C : T.ClassH0 ≃ₜ* R.ClassH0) : Prop :=
  (∀ g z z', T.HasAmbientAb g z → R.HasInnerAb D g z' →
    C (T.ambientToClasses z) = R.ambientToClasses z') ∧
  ∀ (c : AdelicCoset (stableι hG θ p)) (a : P.Space D) z,
    (∀ x, Quotient.mk _ x = a.val ↔ P.Corresponds D w c x) → T.HasAb c z →
    C (T.tori.projection.onH0 z) = P.classOf D a

end Enlargement

/-- Labesse IV.2.1 for a specified rational comparison, with the
compatibilities used in V.3.1 and the ellipticity test of V.1. -/
def RationalTransportStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} (M : StableModel L q)
    (p : rationalPoints G) (w : Geom L.group), D.translate w (geometricPoint p) = q →
    (∃ A : LPair D, A.point = q ∧ A.Special ∧ D.translatedCochain w = A.a) →
    IsQuasiSemisimple θ p ∧ (IsElliptic hG θ p ↔ M.Elliptic) ∧
    ∀ (T : TorusResolution (stableι hG θ p)) (R : TorusResolution M.i),
    ∃ C : T.ClassH0 ≃ₜ* R.ClassH0,
      T.Canonical R (fun g => w * geomIso D.groupIso g * w⁻¹) C ∧
      ∀ P : Enlargement M R, P.Compatible D T w C

end Langlands.Stabilization.TwistedElliptic
