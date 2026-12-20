import Langlands.Stabilization.TwistedElliptic.StableCentralizer
import Langlands.GroupScheme.SimplyConnected.DerivedCover
import Langlands.GroupScheme.Rational.RootSubgroupStructureStatement
import Langlands.GroupScheme.Rational.TorusNormalizer
import Langlands.GroupScheme.Dynamic.Functoriality

/-! # A complex of tori for the stable centralizer quotient

Labesse, *Stable twisted trace formula*, IV.1, pp. 509–510.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer Centralizer

universe u

/-- A cochain complex of tori in degrees `-2, -1, 0`. -/
structure ThreeTori (F : Type u) [Field F] where
  A : CommGroupScheme (Spec (CommRingCat.of F))
  B : CommGroupScheme (Spec (CommRingCat.of F))
  C : CommGroupScheme (Spec (CommRingCat.of F))
  torusA : IsTorus A.toGrp
  torusB : IsTorus B.toGrp
  torusC : IsTorus C.toGrp
  f : A.toGrp ⟶ B.toGrp
  g : B.toGrp ⟶ C.toGrp
  complex : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ A.toGrp.X),
    x ≫ f.hom.hom ≫ g.hom.hom = 1

variable {F : Type u} [Field F] {I G : GroupScheme (Spec (CommRingCat.of F))}

/-- The subgroup `S` of IV.1, viewed in `G`. Here `a` is the map from `Ssc`
through the simply connected cover of the derived group of `I°`. -/
def toralCentralizer (i : I ⟶ G) {A : GroupScheme (Spec (CommRingCat.of F))}
    (a : A ⟶ I) : SubgroupFunctor G :=
  SubgroupFunctor.range i ⊓ (SubgroupFunctor.range (a ≫ i)).centralizer

/-- The simply connected square, compatible tori and fppf quotient `V = T/S`.
The definition permits a disconnected `I`. -/
structure TorusResolution [Smooth I.X.hom] [IsAffineHom I.X.hom] (i : I ⟶ G) where
  closed : IsClosedSubgroup i
  DI : GroupScheme (Spec (CommRingCat.of F))
  CI : GroupScheme (Spec (CommRingCat.of F))
  DG : GroupScheme (Spec (CommRingCat.of F))
  CG : GroupScheme (Spec (CommRingCat.of F))
  dI : DI ⟶ identityComponent I
  πI : CI ⟶ DI
  dG : DG ⟶ G
  πG : CG ⟶ DG
  coverI : IsSimplyConnectedDerivedCover dI πI
  coverG : IsSimplyConnectedDerivedCover dG πG
  lift : CI ⟶ CG
  square : lift ≫ πG ≫ dG = πI ≫ dI ≫ identityComponentι I ≫ i
  Ssc : CommGroupScheme (Spec (CommRingCat.of F))
  s : Ssc.toGrp ⟶ CI
  maxSsc : IsMaximalTorus s
  T : CommGroupScheme (Spec (CommRingCat.of F))
  t : T.toGrp ⟶ G
  maxT : IsMaximalTorus t
  contains : toralCentralizer i (s ≫ πI ≫ dI ≫ identityComponentι I) ≤ SubgroupFunctor.range t
  centralizes : SubgroupFunctor.range t =
    (toralCentralizer i (s ≫ πI ≫ dI ≫ identityComponentι I)).centralizer
  Tsc : CommGroupScheme (Spec (CommRingCat.of F))
  tsc : Tsc.toGrp ⟶ CG
  maxTsc : IsMaximalTorus tsc
  preimage : SubgroupFunctor.range tsc = (SubgroupFunctor.range t).comap (πG ≫ dG)
  f : Ssc.toGrp ⟶ Tsc.toGrp
  f_spec : f ≫ tsc = s ≫ lift
  r : Tsc.toGrp ⟶ T.toGrp
  r_spec : r ≫ t = tsc ≫ πG ≫ dG
  V : CommGroupScheme (Spec (CommRingCat.of F))
  torusV : IsTorus V.toGrp
  v : T.toGrp ⟶ V.toGrp
  quotient : RelativeRoot.IsFppfQuotient
    ((toralCentralizer i (s ≫ πI ≫ dI ≫ identityComponentι I)).comap t) v
  complex : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ Ssc.toGrp.X),
    x ≫ f.hom.hom ≫ (r ≫ v).hom.hom = 1

namespace TorusResolution

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i)

/-- The diagonalizable subgroup in degree `-1` of the unreduced square. -/
def S : SubgroupFunctor G :=
  toralCentralizer i (R.s ≫ R.πI ≫ R.dI ≫ identityComponentι I)

/-- Eliminate `[S → S]` before taking points. -/
def tori : ThreeTori F :=
  ⟨R.Ssc, R.Tsc, R.V, R.maxSsc.1, R.maxTsc.1, R.torusV, R.f, R.r ≫ R.v, R.complex⟩

/-- Exactness of `1 → S → T → V → 1` on geometric points. -/
def GeometricExact : Prop :=
  ∀ (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K],
    let U := (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F K))
    (∀ y : U ⟶ R.V.toGrp.X, ∃ x : U ⟶ R.T.toGrp.X, x ≫ R.v.hom.hom = y) ∧
    (∀ x : U ⟶ R.T.toGrp.X, x ≫ R.v.hom.hom = 1 ↔ x ≫ R.t.hom.hom ∈ R.S.carrier U)

end TorusResolution

instance Centralizer.stableSmooth [CharZero F] (hG : IsConnectedReductive G)
    (θ : G ≅ G) (p : rationalPoints G) : Smooth (stable hG θ p).X.hom :=
  affineCartierSmooth F _ inferInstance inferInstance

/-- Existence of the IV.1 model with a stable maximal torus, and geometric
exactness of the quotient in every such model. -/
def TorusResolutionStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p →
    (∃ R : TorusResolution (stableι hG θ p),
      SubgroupFunctor.range (R.t ≫ (adjointAt θ p).hom) = SubgroupFunctor.range R.t) ∧
    (∀ R : TorusResolution (stableι hG θ p), R.GeometricExact)

end Langlands.Stabilization.TwistedElliptic
