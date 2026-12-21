import Langlands.Stabilization.TwistedElliptic.AdelicPrenorm

/-! # The class of an adelic prenorm transporter in the three-term torus complex -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}

/-- Conjugate `a` to `b` by a lift of `h` modulo the indicated centralizer.
The lift need only exist after an fppf cover of the test scheme. -/
def LiftedConjugation {C H : GroupScheme (Spec (CommRingCat.of F))}
    (π : C ⟶ H) (Z : SubgroupFunctor H) (h : WidePoints H) (a b : WidePoints C) : Prop :=
  let B := (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (GeomAdeles F)))
  ∃ (U : Over (Spec (CommRingCat.of F))) (p : U ⟶ B) (k : U ⟶ C.X),
    Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left ∧
    (p ≫ h) * (k ≫ π.hom.hom)⁻¹ ∈ Z.carrier U ∧ p ≫ b = k * (p ≫ a) * k⁻¹

namespace Enlargement

variable {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  (P : Enlargement M R) (D : TwistedInnerForm θ L)

/-- The ambient simply connected cover mapped into the enlarged ambient group. -/
def ambientCover : R.CG ⟶ P.H := R.πG ≫ R.dG ≫ P.j

/-- The simply connected cover for the stable group, in the same coordinates. -/
def stableCover : R.CI ⟶ P.H := R.lift ≫ P.ambientCover

/-- Include a point of the geometric quasi-split group diagonally in the enlargement. -/
def constantPoint : Geom L.group →* WidePoints P.H :=
  (wideMap P.j).comp (diagonal L.group)

/-- Include the enlarged stable torus in the ambient group. -/
def stableTorus : P.S.toGrp ⟶ P.H := P.s ≫ P.t

/-- Write the inner twisting cochain as the projection of `U` times a central
cochain `z`. Write the transporter as `π(X)t` and its discrepancy as `b π(k)s`. -/
structure Factorization (x : WidePoints P.H) where
  U : Gal F → Geom R.CG
  z : Gal F → Geom L.group
  U_cont : IsLocallyConstant U
  z_cont : IsLocallyConstant z
  central : ∀ σ, IsCentralPoint (z σ)
  twist_eq : ∀ σ, D.u σ = R.CG.affinePointsTarget (R.πG ≫ R.dG)
    (CommAlgCat.of F (AlgebraicClosure F)) (U σ) * z σ
  X : WidePoints R.CG
  t : WidePoints P.T.toGrp
  point_eq : x = wideMap P.ambientCover X * wideMap P.t t
  b : Gal F → Geom L.group
  k : Gal F → WidePoints R.CI
  s : Gal F → WidePoints P.S.toGrp
  b_cont : IsLocallyConstant b
  k_cont : IsLocallyConstant k
  s_cont : IsLocallyConstant s
  centerJ : ∀ σ, b σ ∈ L.centerJ q
  discrepancy_eq : ∀ σ, P.discrepancy D x σ =
    P.constantPoint (b σ) * wideMap P.stableCover (k σ) * wideMap P.stableTorus (s σ)

variable {P D} {x : WidePoints P.H}

namespace Factorization

variable (A : P.Factorization D x)

/-- The residual toral factor of `a_σ z_σ⁻¹`. -/
def residual (σ : Gal F) : WidePoints P.H :=
  P.constantPoint (A.b σ) * wideMap P.stableTorus (A.s σ) * (P.constantPoint (A.z σ))⁻¹

/-- Measure the defect in the simply connected stable group, with the sign
appropriate to the differential from degree `-2` to degree `-1`. -/
def StableEquation (d : Gal F × Gal F → WidePoints R.Ssc.toGrp) : Prop :=
  ∀ σ τ : Gal F, ∃ y : WidePoints R.CI,
    LiftedConjugation P.stableCover (SubgroupFunctor.range P.i).centralizer
      (wideMap P.stableTorus (A.s σ)) (action R.CI σ (A.k τ)) y ∧
    A.k σ * y * wideMap R.s (d (σ, τ)) = A.k (σ * τ)

/-- Compare the two factorizations of `x π(U_σ)` in the ambient simply
connected group. The difference belongs to the inverse image of `T₁`. -/
def AmbientEquation (w : Gal F → WidePoints R.Tsc.toGrp) : Prop :=
  ∀ σ : Gal F, ∃ y v : WidePoints R.CG,
    LiftedConjugation P.ambientCover (center P.H)
      (wideMap P.t A.t) (diagonal R.CG (A.U σ)) y ∧
    LiftedConjugation P.ambientCover (center P.H)
      (A.residual σ) (action R.CG σ A.X) v ∧
    A.X * y = wideMap R.lift (A.k σ) * v * wideMap R.tsc (w σ)

/-- Reduce the two defects and `v₁(t)` modulo the corresponding geometric points. -/
def triple (d : Gal F × Gal F → WidePoints R.Ssc.toGrp)
    (w : Gal F → WidePoints R.Tsc.toGrp) : R.tori.classes.Triples :=
  (fun p => proj R.Ssc (d p), fun σ => proj R.Tsc (w σ), proj R.V (wideMap P.v A.t))

/-- A class computed by this factorization. The total cocycle check is
part of the predicate, so existence includes that check. -/
def Represents (c : R.ClassH0) : Prop :=
  ∃ (d : Gal F × Gal F → WidePoints R.Ssc.toGrp) (w : Gal F → WidePoints R.Tsc.toGrp),
    IsLocallyConstant d ∧ IsLocallyConstant w ∧ A.StableEquation d ∧ A.AmbientEquation w ∧
      ∃ h : A.triple d w ∈ R.tori.classes.cycles,
        R.tori.classes.classOf ⟨A.triple d w, h⟩ = c

end Factorization

variable (P D)

/-- All classes of the transporters for the given pair of points. -/
def Obs (δ : Lie.AffinePoints G 𝔸[F]) : Set R.ClassH0 :=
  {c | ∃ x : WidePoints P.H, P.IsTransporter D δ x ∧ ∃ A : P.Factorization D x, A.Represents c}

/-- Image in the cokernel for the original ambient group. -/
def obs (δ : Lie.AffinePoints G 𝔸[F]) : Set R.E :=
  (QuotientGroup.mk' R.ambientToClasses.range) '' P.Obs D δ

end Enlargement

/-- Existence, the total cocycle identities and independence of the auxiliary
choices for each fixed transporter. Distinct transporters need not agree. -/
def TransporterClassStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L)
    {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
    (P : Enlargement M R) (δ : Lie.AffinePoints G 𝔸[F]) (x : WidePoints P.H),
    D.IsSpecialPoint q → P.IsTransporter D δ x →
    Nonempty (P.Factorization D x) ∧
    ∃ c : R.ClassH0, ∀ A : P.Factorization D x,
      (∀ e : R.ClassH0, A.Represents e ↔ e = c) ∧
      ∀ (d : Gal F × Gal F → WidePoints R.Ssc.toGrp) (w : Gal F → WidePoints R.Tsc.toGrp),
        A.StableEquation d → A.AmbientEquation w →
        IsLocallyConstant d ∧ IsLocallyConstant w ∧ R.tori.classes.IsCycle (A.triple d w)

end Langlands.Stabilization.TwistedElliptic
