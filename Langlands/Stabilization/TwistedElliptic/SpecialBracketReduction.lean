import Langlands.Stabilization.TwistedElliptic.SpecialBracket

/-! # Reduction of the bracket calculation for an inner form to structural inputs -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open scoped NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

variable {F : Type u} [Field F] [NumberField F]
variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q}

namespace TorusResolution

variable (R : TorusResolution M.i) (D : TwistedInnerForm θ L)

/-- Lifted conjugation by a geometric adelic point of `L` on the simply connected cover of
its derived subgroup, modulo the centre of `L`. -/
abbrev AmbientConj (h : WidePoints L.group) (a b : WidePoints R.CG) : Prop :=
  LiftedConjugation (R.πG ≫ R.dG) (center L.group) h a b

/-- The facts about lifted conjugation, centres, descent and factorization used by the
cochain calculation of the inner-form abelianization. -/
structure InnerLaws : Prop where
  exists_conj : ∀ h a, ∃ y, R.AmbientConj h a y
  unique_conj : ∀ h a y y', R.AmbientConj h a y → R.AmbientConj h a y' → y = y'
  mul_conj : ∀ h a a' y y', R.AmbientConj h a y → R.AmbientConj h a' y' →
    R.AmbientConj h (a * a') (y * y')
  comp_conj : ∀ h h' a y y', R.AmbientConj h' a y → R.AmbientConj h y y' →
    R.AmbientConj (h * h') a y'
  conj_cover : ∀ X a, R.AmbientConj (wideMap (R.πG ≫ R.dG) X) a (X * a * X⁻¹)
  galois_conj : ∀ σ h a y, R.AmbientConj h a y →
    R.AmbientConj (action L.group σ h) (action R.CG σ a) (action R.CG σ y)
  central_conj : ∀ h (c : Geom R.CG), IsCentralPoint c →
    R.AmbientConj h (diagonal R.CG c) (diagonal R.CG c)
  proj_conj : ∀ h a y, R.AmbientConj h a y →
    wideMap (R.πG ≫ R.dG) y = h * wideMap (R.πG ≫ R.dG) a * h⁻¹
  torus_conj : ∀ s v, R.AmbientConj (wideMap R.t s) (wideMap R.tsc v) (wideMap R.tsc v)
  diag_central_C : ∀ c : Geom R.CG, IsCentralPoint c → ∀ Y, Commute (diagonal R.CG c) Y
  diag_central_L : ∀ c : Geom L.group, IsCentralPoint c → ∀ Y, Commute (diagonal L.group c) Y
  smul_central : ∀ (σ : Gal F) (c : Geom L.group), IsCentralPoint c → IsCentralPoint (σ • c)
  kernel_central : ∀ c : Geom R.CG,
    IsCentralPoint (GaloisH1.onPoints (R.πG ≫ R.dG) c) → IsCentralPoint c
  lift_central : ∀ x : Geom L.group,
    ∃ X, IsCentralPoint (x * (GaloisH1.onPoints (R.πG ≫ R.dG) X)⁻¹)
  factor : ∀ x : WidePoints L.group,
    ∃ X s, x = wideMap (R.πG ≫ R.dG) X * wideMap R.t s
  descent : ∀ g σ, D.linearPart g * diagonal L.group (D.u σ) =
    diagonal L.group (D.u σ) * action L.group σ (D.linearPart g)

/-- Near every point `g₀`, the inner abelianization of `g₀⁻¹ g` is the class of an adelic
point of the torus `T` lying in any prescribed neighbourhood of `1`. -/
def SmallNearOne : Prop :=
  ∀ g₀ : AdelicGroupPoints F G, ∀ W ∈ nhds (1 : Points R.T 𝔸[F]), ∃ N ∈ nhds g₀,
    ∀ g ∈ N, ∃ s ∈ W, R.HasInnerAb D (g₀⁻¹ * g) (R.ambientEdge s)

/-- Every relative class coming from the ambient group already comes from the inner
abelianization of a point of the original adelic group. -/
def ImageCovers : Prop :=
  ∀ z : R.AmbientH0, ∃ g z', R.HasInnerAb D g z' ∧ R.ambientToClasses z' = R.ambientToClasses z

end TorusResolution

namespace Enlargement

variable {R : TorusResolution M.i} (P : Enlargement M R)

/-- Lifted conjugation by a geometric adelic point of the enlargement on the ambient simply
connected cover, modulo the centre of the enlargement. -/
abbrev EnlConj (h : WidePoints P.H) (a b : WidePoints R.CG) : Prop :=
  LiftedConjugation P.ambientCover (center P.H) h a b

/-- The facts about lifted conjugation in the enlargement, about central points and about
the centre of `J` used to compute the class of a right translate. -/
structure TranslateLaws : Prop where
  exists_conj : ∀ h a, ∃ y, P.EnlConj h a y
  unique_conj : ∀ h a y y', P.EnlConj h a y → P.EnlConj h a y' → y = y'
  mul_conj : ∀ h a a' y y', P.EnlConj h a y → P.EnlConj h a' y' →
    P.EnlConj h (a * a') (y * y')
  comp_conj : ∀ h h' a y y', P.EnlConj h' a y → P.EnlConj h y y' → P.EnlConj (h * h') a y'
  conj_cover : ∀ X a, P.EnlConj (wideMap P.ambientCover X) a (X * a * X⁻¹)
  galois_conj : ∀ σ h a y, P.EnlConj h a y →
    P.EnlConj (action P.H σ h) (action R.CG σ a) (action R.CG σ y)
  proj_conj : ∀ h a y, P.EnlConj h a y →
    wideMap P.ambientCover y = h * wideMap P.ambientCover a * h⁻¹
  torus_conj : ∀ s v, P.EnlConj (wideMap P.t s) (wideMap R.tsc v) (wideMap R.tsc v)
  conj_j : ∀ h a y, R.AmbientConj h a y → P.EnlConj (wideMap P.j h) a y
  central_j : ∀ c : Geom L.group, IsCentralPoint c → ∀ Y, Commute (P.constantPoint c) Y
  centerJ_commute : ∀ b ∈ L.centerJ q, ∀ k : WidePoints R.CI,
    Commute (P.constantPoint b) (wideMap P.stableCover k)

end Enlargement

/-- The laws of lifted conjugation, centres, descent and factorization for the ambient
simply connected cover of a quasi-split chart with a special point. -/
def InnerLawsStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    (R : TorusResolution M.i), D.IsSpecialPoint q → R.InnerLaws D

/-- Near every adelic point, the inner abelianization changes by classes of small adelic
points of the torus `T`. -/
def InnerSmallNearOneStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    (R : TorusResolution M.i), D.IsSpecialPoint q → R.SmallNearOne D

/-- The relative classes of ambient classes are those of inner abelianizations of adelic
points of the inner form. -/
def InnerImageCoversStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    (R : TorusResolution M.i), D.IsSpecialPoint q → R.ImageCovers D

/-- The laws of lifted conjugation through an enlargement, centrality of the image of the
centre, and commutation of the centre of `J` with the stable simply connected cover. -/
def TranslateLawsStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q → P.TranslateLaws

/-- The four structural inputs, the descent of special transporters and the class
calculation for a fixed transporter together imply `SpecialBracketStatement`. -/
def SpecialBracketReductionStatement : Prop :=
  InnerLawsStatement.{u} → InnerSmallNearOneStatement.{u} → InnerImageCoversStatement.{u} →
    TranslateLawsStatement.{u} → SpecialSpaceStatement.{u} → TransporterClassStatement.{u} →
      SpecialBracketStatement.{u}

end Langlands.Stabilization.TwistedElliptic
