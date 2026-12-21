import Langlands.Stabilization.TwistedElliptic.SpecialPrenorm
import Langlands.Stabilization.TwistedElliptic.AdelicCohomology
import Langlands.GroupScheme.Lie.BaseChange

/-! # Adelic prenorms and the connected enlargement of the stable centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}

/-- Geometric adelic points of an arbitrary group scheme. -/
abbrev WidePoints (H : GroupScheme (Spec (CommRingCat.of F))) :=
  Lie.AffinePoints H (GeomAdeles F)

/-- Apply a group scheme map to a geometric adelic point. -/
def wideMap (f : G ⟶ H) : WidePoints G →* WidePoints H :=
  G.affinePointsTarget f (CommAlgCat.of F (GeomAdeles F))

/-- The diagonal point in the original adelic chart. -/
def adelicPoint (p : rationalPoints G) : Lie.AffinePoints G 𝔸[F] :=
  Lie.affineMap G (Algebra.ofId F 𝔸[F]) (GaloisPointComparison.rationalCoeffEquiv F G p)

namespace TwistedInnerForm

variable (D : TwistedInnerForm θ L)

/-- Evaluate the geometric chart isomorphism over the adelic tensor algebra. -/
def phiAdelic (δ : Lie.AffinePoints G 𝔸[F]) : WidePoints L.group :=
  let e := Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)
  let e' := Lie.affineBaseChangeEquiv F (AlgebraicClosure F) L.group (GeomAdeles F)
  e' (e.symm (extend G δ) ≫ D.groupIso.hom.hom.hom) * diagonal L.group D.origin

/-- The conclusion of IV.2.2 uses conjugation in the original adelic group. -/
def HasGlobalPrenorm (δ : Lie.AffinePoints G 𝔸[F]) (q : Geom L.group) : Prop :=
  ∃ (p : rationalPoints G) (y : Lie.AffinePoints G 𝔸[F]),
    y⁻¹ * δ * G.affinePointsTarget θ.hom (CommAlgCat.of F 𝔸[F]) y = adelicPoint p ∧
      D.SpecialPrenorm p q

end TwistedInnerForm

/-- A closed descent of the actual geometric stable centralizer of `q θ*`. -/
structure StableModel (L : QuasiSplitChart F) (q : Geom L.group) where
  I : GroupScheme (Spec (CommRingCat.of F))
  i : I ⟶ L.group
  smooth : Smooth I.X.hom
  affine : IsAffineHom I.X.hom
  closed : IsClosedSubgroup i
  geometric : SubgroupFunctor.range ((GroupScheme.baseChange (toAlgebraicClosure F)).map i) =
    SubgroupFunctor.range (L.stableInclusion q)

attribute [instance] StableModel.smooth StableModel.affine

variable {q : Geom L.group}

/-- Labesse IV.2, adjoining a central torus to obtain a connected pair.
The enlarged maximal torus maps to the very same quotient `V = T/S`.
The original simply connected covers map into the enlargement through `j`. -/
structure Enlargement (M : StableModel L q) (R : TorusResolution M.i) where
  H : GroupScheme (Spec (CommRingCat.of F))
  reductive : IsConnectedReductive H
  Z : CommGroupScheme (Spec (CommRingCat.of F))
  torus : IsTorus Z.toGrp
  j : L.group ⟶ H
  z : Z.toGrp ⟶ H
  closedJ : IsClosedSubgroup j
  closedZ : IsClosedSubgroup z
  central : SubgroupFunctor.range z ≤ center H
  overlap : (SubgroupFunctor.range z).comap j = twistedCenter L.twist
  flat : Flat (subgroupMultiplication z j).left
  surjective : Surjective (subgroupMultiplication z j).left
  presentation : LocallyOfFinitePresentation (subgroupMultiplication z j).left
  twist : H ≅ H
  onGroup : j ≫ twist.hom = L.twist.hom ≫ j
  onCenter : z ≫ twist.hom = z
  I : GroupScheme (Spec (CommRingCat.of F))
  connected : IsConnectedReductive I
  i : I ⟶ H
  closedI : IsClosedSubgroup i
  contains : SubgroupFunctor.range z ≤ SubgroupFunctor.range i
  restrict : (SubgroupFunctor.range i).comap j = SubgroupFunctor.range M.i
  T : CommGroupScheme (Spec (CommRingCat.of F))
  t : T.toGrp ⟶ H
  maxT : IsMaximalTorus t
  incl : R.T.toGrp ⟶ T.toGrp
  incl_spec : incl ≫ t = R.t ≫ j
  restrictT : (SubgroupFunctor.range t).comap j = SubgroupFunctor.range R.t
  S : CommGroupScheme (Spec (CommRingCat.of F))
  s : S.toGrp ⟶ T.toGrp
  torusS : IsTorus S.toGrp
  closedS : IsClosedSubgroup s
  intersection : SubgroupFunctor.range s = (SubgroupFunctor.range i).comap t
  v : T.toGrp ⟶ R.V.toGrp
  quotient : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range s) v
  v_spec : incl ≫ v = R.v

namespace Enlargement

variable {M : StableModel L q} {R : TorusResolution M.i}
  (P : Enlargement M R) (D : TwistedInnerForm θ L)

/-- The cochain `x u_σ σ(x)⁻¹` in the enlarged group. -/
def discrepancy (x : WidePoints P.H) (σ : Gal F) : WidePoints P.H :=
  x * wideMap P.j (diagonal L.group (D.u σ)) * (action P.H σ x)⁻¹

/-- The two transporter requirements of IV.2 on pp. 513–514. The `Z_J` factor
is geometric, while the connected stable factor is geometric adelic. -/
def IsTransporter (δ : Lie.AffinePoints G 𝔸[F]) (x : WidePoints P.H) : Prop :=
  x * wideMap P.j (D.phiAdelic δ) * (wideMap P.twist.hom x)⁻¹ =
    wideMap P.j (diagonal L.group q) ∧
  ∃ (b : Gal F → Geom L.group) (c : Gal F → WidePoints P.I),
    IsLocallyConstant b ∧ IsLocallyConstant c ∧ (∀ σ, b σ ∈ L.centerJ q) ∧
    ∀ σ, P.discrepancy D x σ = wideMap P.j (diagonal L.group (b σ)) * wideMap P.i (c σ)

/-- A special prenorm locally everywhere, in the adelic formulation of IV.2. -/
def LocallyEverywhere (δ : Lie.AffinePoints G 𝔸[F]) : Prop :=
  D.IsSpecialPoint q ∧ ∃ x : WidePoints P.H, P.IsTransporter D δ x

end Enlargement

/-- Existence of a model over the ground field and of a connected enlargement
compatible with the three-torus complex, without rationality of `q`. -/
def ConnectedEnlargementStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L) (q : Geom L.group),
    D.IsSpecialPoint q → Nonempty (StableModel L q) ∧
      ∀ M : StableModel L q, Nonempty (TorusResolution M.i) ∧
        ∀ R : TorusResolution M.i, Nonempty (Enlargement M R)

end Langlands.Stabilization.TwistedElliptic
