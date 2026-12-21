import Langlands.Stabilization.TwistedElliptic.AdelicCohomology

/-! # Elliptic points and the cohomological factor d(L) -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer

universe u

variable {F : Type u} [Field F] {I G : GroupScheme (Spec (CommRingCat.of F))}

/-- A split component of the twisted centre, as a subgroup of the ambient group. -/
def IsTwistedSplitComponent (θ : G ≅ G) {A : CommGroupScheme (Spec (CommRingCat.of F))}
    (a : A.toGrp ⟶ G) : Prop :=
  IsSplitSubtorus a ∧ SubgroupFunctor.range a ≤ twistedCenter θ ∧
    ∀ (B : CommGroupScheme (Spec (CommRingCat.of F))) (b : B.toGrp ⟶ G),
      IsSplitSubtorus b → SubgroupFunctor.range b ≤ twistedCenter θ →
        SubgroupFunctor.range b ≤ SubgroupFunctor.range a

/-- The split centres agree in the sense of Labesse V.1, p. 523. -/
def IsElliptic [CharZero F] (hG : IsConnectedReductive G) (θ : G ≅ G)
    (p : rationalPoints G) : Prop :=
  IsQuasiSemisimple θ p ∧
    ∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (a : A.toGrp ⟶ stable hG θ p),
      IsSplitComponent a ∧ IsTwistedSplitComponent θ (a ≫ stableι hG θ p)

variable [NumberField F]

namespace TorusResolution

open Adelic

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i)

/-- The shifted complex for the stable group. Resolve `S` by `T → V` to
retain a complex of tori even when `S` is disconnected. -/
def shiftedStable : ThreeTori F where
  A := R.Ssc
  B := R.T
  C := R.V
  torusA := R.maxSsc.1
  torusB := R.maxT.1
  torusC := R.torusV
  f := R.f ≫ R.r
  g := R.v
  complex U x := by
    change x ≫ (R.f.hom.hom ≫ R.r.hom.hom) ≫ R.v.hom.hom = 1
    rw [Category.assoc]
    exact R.complex U x

/-- Adelic-class coefficients of `[Tsc → T → 1]`, in degrees `-2,-1,0`. -/
def shiftedAmbient : CoeffComplex (Gal F) where
  A := Classes R.Tsc
  B := Classes R.T
  C := PUnit.{u+1}
  α := classAction R.Tsc
  β := classAction R.T
  «γ» := 1
  f := classMap R.r
  g := 1
  naturalF := classMap_action R.r
  naturalG _ _ := Subsingleton.elim _ _
  complex _ := Subsingleton.elim _ _

/-- The map induced by `I → G` in shifted torus coordinates. -/
def shiftedInclusion : R.shiftedStable.classes.Map R.shiftedAmbient where
  a := classMap R.f
  b := MonoidHom.id _
  c := 1
  actA := classMap_action R.f
  actB _ _ := rfl
  actC _ _ := rfl
  squareF x := by
    change classMap (R.f ≫ R.r) x = classMap R.r (classMap R.f x)
    induction x using QuotientGroup.induction_on with
    | _ x => exact congrArg (proj R.T) (Category.assoc x R.f.hom.hom R.r.hom.hom).symm
  squareG _ := rfl

/-- `H¹ab(𝔸_F/F,I)` in the shifted resolution. -/
abbrev StableClassH1 := R.shiftedStable.classes.H0

/-- `H¹ab(𝔸_F/F,G)` in the shifted resolution. -/
abbrev AmbientClassH1 := R.shiftedAmbient.H0

/-- The cokernel in Labesse IV.1 immediately before Lemma IV.1.3. -/
abbrev DegreeOneCokernel := R.AmbientClassH1 ⧸ R.shiftedInclusion.onH0.range

/-- The cohomological factor `d(I,G)`. -/
def d : ℕ := Nat.card R.DegreeOneCokernel

end TorusResolution

/-- Labesse IV.1.3. Finiteness of the degree-one cokernel and equality
of its orders for all elliptic points and all choices of torus resolution. -/
def EllipticIndexStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p → ∀ R : TorusResolution (stableι hG θ p),
      Finite R.DegreeOneCokernel ∧
      (IsElliptic hG θ p → ∀ q : rationalPoints G, IsElliptic hG θ q →
        ∀ S : TorusResolution (stableι hG θ q), R.d = S.d)

end Langlands.Stabilization.TwistedElliptic
