import Langlands.Stabilization.TwistedElliptic.SpecialOrbital
import Langlands.Stabilization.TwistedElliptic.InnerOrbit

/-! # Geometric and local inputs to special orbital convergence -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

/-- Each orbit has closed endpoint image, and its quotient maps properly onto that image. -/
def SpecialOrbitMapStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
    IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (hD : P.Descent D) (Y : P.Inner D) (x : WidePoints P.H) (hx : P.Admissible D x),
      let f := P.endpoint D ∘ Y.orbitSpace hD.1 hx
      IsClosed (Set.range f) ∧ IsProperMap (Set.rangeFactorization f)

/-- Only finitely many enlargement orbits are needed over any compact set. -/
def SpecialOrbitFinitenessStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
    IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (hD : P.Descent D) (Y : P.Inner D) (K : Set (AdelicGroupPoints F G)), IsCompact K →
      ∃ T : Set {x : WidePoints P.H // P.Admissible D x}, T.Finite ∧
        ∀ a : P.Space D, P.endpoint D a ∈ K → ∃ x ∈ T, a ∈ Set.range (Y.orbitSpace hD.1 x.2)

/-- Endpoint logarithms lie in one coset of the moving subspace. -/
def SpecialEndpointLogStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
    IsQuasiSemisimple θ 1 → SplitRegular θ →
    P.Descent D → ∃ v : AdelicGroupPoints.RealCharacterDual F G, ∀ a : P.Space D,
      ∃ l, AdelicGroupPoints.characterLog F G (P.endpoint D a) - v = splitDifference θ l

/-- The sign predicates at each finite and real place have unique witnesses. -/
def SpecialLocalSignStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
    IsQuasiSemisimple θ 1 → SplitRegular θ →
    P.Descent D → ∀ a : P.Space D,
      (∀ v, ∃! e, OrbitalSign.finite θ (P.endpoint D a) v e) ∧
      (∀ w, ∃! e, OrbitalSign.real θ (P.endpoint D a) w e)

/-- The sign one occurs at all but finitely many finite places of each endpoint. -/
def SpecialSignSupportStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
    IsQuasiSemisimple θ 1 → SplitRegular θ →
    P.Descent D → ∀ a : P.Space D,
      {v | ¬ OrbitalSign.finite θ (P.endpoint D a) v 1}.Finite

/-- Right translation within an enlargement orbit preserves each local sign. -/
def SpecialOrbitSignStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
    IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (hD : P.Descent D) (Y : P.Inner D) (x : WidePoints P.H) (hx : P.Admissible D x),
      ∀ c d : Y.Orbit x,
        let δ := P.endpoint D (Y.orbitSpace hD.1 hx c)
        let ε := P.endpoint D (Y.orbitSpace hD.1 hx d)
        (∀ v e, OrbitalSign.finite θ δ v e → OrbitalSign.finite θ ε v e) ∧
        (∀ w e, OrbitalSign.real θ δ w e → OrbitalSign.real θ ε w e)

/-- Character evaluation on translated representatives is continuous on the ambient group. -/
def SpecialOrbitCharacterStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
    IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (hD : P.Descent D) (Y : P.Inner D) (x : WidePoints P.H) (hx : P.Admissible D x),
      ∀ κ : R.K, Continuous fun g : AdelicGroupPoints F Y.B =>
        κ (P.classOf D (Y.orbitSpace hD.1 hx (Y.orbitMap x g)))

/-- Reduction of convergence in Labesse V.3 to descent, measure, orbit and local inputs. -/
def SpecialOrbitalReductionStatement : Prop :=
  SpecialSpaceStatement.{u} → SpecialMeasureStatement.{u} →
  SpecialOrbitMapStatement.{u} → SpecialOrbitFinitenessStatement.{u} →
  SpecialEndpointLogStatement.{u} → SpecialLocalSignStatement.{u} →
  SpecialSignSupportStatement.{u} → SpecialOrbitSignStatement.{u} →
  SpecialOrbitCharacterStatement.{u} → SpecialOrbitalStatement.{u}

end Langlands.Stabilization.TwistedElliptic
