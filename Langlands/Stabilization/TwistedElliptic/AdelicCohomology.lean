import Langlands.Stabilization.TwistedElliptic.StableConjugacy
import Langlands.Stabilization.TwistedElliptic.TorusResolution
import Langlands.Stabilization.TwistedElliptic.TotalZero
import Langlands.GroupScheme.AffinePoints
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Adelic and adelic-class coefficients for the abelianized quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

variable {F : Type u} [Field F] [NumberField F]

/-- The direct-limit adelic algebra of Labesse 1999, §1.4. -/
abbrev GeomAdeles (F : Type u) [Field F] [NumberField F] :=
  AlgebraicClosure F ⊗[F] 𝔸[F]

namespace Adelic

variable (G : GroupScheme (Spec (CommRingCat.of F)))

/-- The Galois action on the left tensor factor. -/
def sigma (σ : Gal F) : GeomAdeles F →ₐ[F] GeomAdeles F :=
  Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id F 𝔸[F])

/-- Extension from geometric points to geometric adelic points. -/
def diagonal : Geom G →* Lie.AffinePoints G (GeomAdeles F) :=
  Lie.affineMap G Algebra.TensorProduct.includeLeft

/-- Extension from adelic points to geometric adelic points. -/
def extend : Lie.AffinePoints G 𝔸[F] →* Lie.AffinePoints G (GeomAdeles F) :=
  Lie.affineMap G Algebra.TensorProduct.includeRight

/-- Change of adelic coefficients by the absolute Galois group. -/
def action : Gal F →* Monoid.End (Lie.AffinePoints G (GeomAdeles F)) where
  toFun σ := Lie.affineMap G (sigma σ)
  map_one' := by
    have h : sigma (1 : Gal F) = AlgHom.id F (GeomAdeles F) :=
      Algebra.TensorProduct.map_id
    apply MonoidHom.ext
    intro x
    rw [h]
    exact Lie.affineMap_id G x
  map_mul' σ τ := by
    have h : sigma (σ * τ) = (sigma σ).comp (sigma τ) :=
      Algebra.TensorProduct.map_comp σ.toAlgHom τ.toAlgHom
        (AlgHom.id F 𝔸[F]) (AlgHom.id F 𝔸[F])
    apply MonoidHom.ext
    intro x
    rw [h]
    exact Lie.affineMap_comp G (sigma τ) (sigma σ) x

theorem action_diagonal (σ : Gal F) (x : Geom G) :
    action G σ (diagonal G x) = diagonal G (Lie.affineMap G σ.toAlgHom x) := by
  change Lie.affineMap G (sigma σ) (Lie.affineMap G Algebra.TensorProduct.includeLeft x) =
    Lie.affineMap G Algebra.TensorProduct.includeLeft (Lie.affineMap G σ.toAlgHom x)
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp, sigma, Algebra.TensorProduct.map_comp_includeLeft]

theorem action_extend (σ : Gal F) (x : Lie.AffinePoints G 𝔸[F]) :
    action G σ (extend G x) = extend G x := by
  change Lie.affineMap G (sigma σ) (Lie.affineMap G Algebra.TensorProduct.includeRight x) =
    Lie.affineMap G Algebra.TensorProduct.includeRight x
  rw [← Lie.affineMap_comp, sigma, Algebra.TensorProduct.map_comp_includeRight]
  rfl

variable (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Points of a commutative group scheme on an affine test. -/
abbrev Points (R : Type u) [CommRing R] [Algebra F R] := Lie.AffinePoints T.toGrp R

instance pointsCommGroup (R : Type u) [CommRing R] [Algebra F R] :
    CommGroup (Points T R) := Hom.commGroup

/-- The adelic-class coefficient of a torus. -/
abbrev Classes := Points T (GeomAdeles F) ⧸ (diagonal T.toGrp).range

/-- The quotient homomorphism on coefficients. -/
def proj : Points T (GeomAdeles F) →* Classes T :=
  QuotientGroup.mk' (diagonal T.toGrp).range

/-- The action induced on adelic classes. -/
def classAction : Gal F →* Monoid.End (Classes T) where
  toFun σ := QuotientGroup.map _ _ (action T.toGrp σ) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨Lie.affineMap T.toGrp σ.toAlgHom x, (action_diagonal T.toGrp σ x).symm⟩)
  map_one' := by
    ext x
    induction x using QuotientGroup.induction_on with
    | _ x =>
      change proj T (action T.toGrp 1 x) = proj T x
      rw [map_one]
      rfl
  map_mul' σ τ := by
    ext x
    induction x using QuotientGroup.induction_on with
    | _ x =>
      change proj T (action T.toGrp (σ * τ) x) = proj T (action T.toGrp σ (action T.toGrp τ x))
      rw [map_mul]
      rfl

variable {T} {U : CommGroupScheme (Spec (CommRingCat.of F))} (f : T.toGrp ⟶ U.toGrp)

/-- A homomorphism on geometric adelic points. -/
def map : Points T (GeomAdeles F) →* Points U (GeomAdeles F) :=
  GroupScheme.affinePointsTarget T.toGrp f (CommAlgCat.of F (GeomAdeles F))

theorem map_action (σ : Gal F) (x : Points T (GeomAdeles F)) :
    map f (action T.toGrp σ x) = action U.toGrp σ (map f x) :=
  Category.assoc ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (sigma σ)).op) x f.hom.hom

/-- Functoriality of the adelic-class coefficient. -/
def classMap : Classes T →* Classes U :=
  QuotientGroup.map _ _ (map f) (by
    rintro _ ⟨x,rfl⟩
    refine ⟨x ≫ f.hom.hom, ?_⟩
    exact (Category.assoc ((algSpec (CommRingCat.of F)).map
      (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft :
        AlgebraicClosure F →ₐ[F] GeomAdeles F)).op) x f.hom.hom).symm)

theorem classMap_action (σ : Gal F) (x : Classes T) :
    classMap f (classAction T σ x) = classAction U σ (classMap f x) := by
  induction x using QuotientGroup.induction_on with
  | _ x => exact congrArg (proj U) (map_action f σ x)

end Adelic

namespace ThreeTori

open Adelic

variable (D : ThreeTori F)

/-- Take points over the geometric adelic algebra in all three degrees. -/
def adelic : CoeffComplex (Gal F) where
  A := Points D.A (GeomAdeles F)
  B := Points D.B (GeomAdeles F)
  C := Points D.C (GeomAdeles F)
  α := action D.A.toGrp
  β := action D.B.toGrp
  «γ» := action D.C.toGrp
  f := Adelic.map D.f
  g := Adelic.map D.g
  naturalF := map_action D.f
  naturalG := map_action D.g
  complex x := (Category.assoc _ _ _).trans (D.complex _ x)

/-- Take the quotient by geometric points in each degree. -/
def classes : CoeffComplex (Gal F) where
  A := Classes D.A
  B := Classes D.B
  C := Classes D.C
  α := classAction D.A
  β := classAction D.B
  «γ» := classAction D.C
  f := classMap D.f
  g := classMap D.g
  naturalF := classMap_action D.f
  naturalG := classMap_action D.g
  complex x := by
    induction x using QuotientGroup.induction_on with
    | _ x =>
      change proj D.C (D.adelic.g (D.adelic.f x)) = 1
      exact (congrArg (proj D.C) (D.adelic.complex x)).trans (map_one (proj D.C))

/-- The coefficient projection to adelic classes. -/
def projection : D.adelic.Map D.classes where
  a := proj D.A
  b := proj D.B
  c := proj D.C
  actA _ _ := rfl
  actB _ _ := rfl
  actC _ _ := rfl
  squareF _ := rfl
  squareG _ := rfl

/-- Classes contributed by adelic points of the degree-zero torus. -/
def adelicEdge : Points D.C 𝔸[F] →* D.adelic.H0 :=
  D.adelic.edge (extend D.C.toGrp) (action_extend D.C.toGrp)

/-- The same classes projected to adelic-class coefficients. -/
def classEdge : Points D.C 𝔸[F] →* D.classes.H0 :=
  D.projection.onH0.comp D.adelicEdge

end ThreeTori

namespace TorusResolution

open Adelic

variable {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} (R : TorusResolution i)

/-- The two-term complex `[Tsc → T]` on geometric adelic points, padded in degree `-2`. -/
def ambient : CoeffComplex (Gal F) where
  A := PUnit.{u+1}
  B := Points R.Tsc (GeomAdeles F)
  C := Points R.T (GeomAdeles F)
  α := 1
  β := action R.Tsc.toGrp
  «γ» := action R.T.toGrp
  f := 1
  g := Adelic.map R.r
  naturalF _ _ := (map_one _).symm
  naturalG := map_action R.r
  complex _ := map_one _

/-- The ambient group contributes via the identity on `Tsc` and `v` on `T`. -/
def fromAmbient : R.ambient.Map R.tori.adelic where
  a := 1
  b := MonoidHom.id _
  c := Adelic.map R.v
  actA _ _ := (map_one _).symm
  actB _ _ := rfl
  actC := map_action R.v
  squareF _ := (map_one _).symm
  squareG x := Category.assoc x R.r.hom.hom R.v.hom.hom

/-- `H⁰ab(𝔸_F, G)` computed in the ambient torus model. -/
abbrev AmbientH0 := R.ambient.H0

/-- `H⁰ab(𝔸_F, I \ G)` computed in the three-torus model. -/
abbrev AdelicH0 := R.tori.adelic.H0

/-- `H⁰ab(𝔸_F/F, I \ G)` computed with adelic-class coefficients. -/
abbrev ClassH0 := R.tori.classes.H0

/-- The map whose cokernel occurs in the Langlands obstruction. Its domain
uses adelic coefficients, even though the codomain uses adelic classes. -/
def ambientToClasses : R.AmbientH0 →* R.ClassH0 :=
  R.tori.projection.onH0.comp R.fromAmbient.onH0

/-- Labesse's `E(I,G;𝔸_F/F)`. -/
abbrev E := R.ClassH0 ⧸ R.ambientToClasses.range

end TorusResolution

/-- Discreteness of the geometric adelic coefficients for continuous cohomology. -/
def AdelicCoefficientStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F],
    (∀ D : ThreeTori F, D.adelic.DiscreteAction ∧ D.classes.DiscreteAction) ∧
    (∀ {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
      {i : I ⟶ G} (R : TorusResolution i), R.ambient.DiscreteAction)

end Langlands.Stabilization.TwistedElliptic
