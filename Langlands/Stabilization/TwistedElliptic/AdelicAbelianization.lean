import Langlands.Stabilization.TwistedElliptic.AdelicCosets
import Langlands.Stabilization.TwistedElliptic.ObstructionClass
import Langlands.Stabilization.TwistedElliptic.EndoscopicCharacters
import Langlands.Global.AdelicGroupPointTopology

/-! # Abelianization of adelic cosets and evaluation of endoscopic characters -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}

/-- Graph of the right action of `G(𝔸)` on the adelic homogeneous space. -/
def AdelicCoset.IsTranslate (c : AdelicCoset i) (g : AdelicGroupPoints F G)
    (c' : AdelicCoset i) : Prop :=
  ∀ (U : Over (Spec (CommRingCat.of F))) (u : U ⟶ adelicSpec F) (x : U ⟶ G.X),
    x ∈ c.sections U u ↔ x * (u ≫ g) ∈ c'.sections U u

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {R : TorusResolution i}

namespace AdelicPair

variable (P : AdelicPair R)

/-- The cover of the derived group of the enlarged ambient group. -/
def ambientCover : R.CG ⟶ P.H := R.πG ≫ R.dG ≫ P.j

/-- The cover of the derived group of the enlarged stabilizer. -/
def stableCover : R.CI ⟶ P.H := R.lift ≫ P.ambientCover

/-- Factor a representative and its left Galois discrepancy. -/
structure Factors (x : WidePoints P.H) where
  X : WidePoints R.CG
  t : WidePoints P.T.toGrp
  point_eq : x = wideMap P.ambientCover X * wideMap P.t t
  k : Gal F → WidePoints R.CI
  s : Gal F → WidePoints P.S.toGrp
  k_cont : IsLocallyConstant k
  s_cont : IsLocallyConstant s
  discrepancy_eq : ∀ σ : Gal F, x * (action P.H σ x)⁻¹ =
    wideMap P.stableCover (k σ) * wideMap (P.s ≫ P.t) (s σ)

variable {P} {x : WidePoints P.H}

namespace Factors

variable (B : P.Factors x)

/-- Lift of the toral part of the discrepancy into the enlarged ambient group. -/
def toral (σ : Gal F) : WidePoints P.H := wideMap (P.s ≫ P.t) (B.s σ)

/-- Equations in the covers with the total differential of `CoeffComplex`. -/
def Defects (d : Gal F × Gal F → WidePoints R.Ssc.toGrp)
    (w : Gal F → WidePoints R.Tsc.toGrp) : Prop :=
  (∀ σ τ : Gal F, ∃ y : WidePoints R.CI,
    LiftedConjugation P.stableCover (SubgroupFunctor.range P.a).centralizer
      (B.toral σ) (action R.CI σ (B.k τ)) y ∧
    B.k σ * y * wideMap R.s (d (σ, τ)) = B.k (σ * τ)) ∧
  (∀ σ : Gal F, ∃ y : WidePoints R.CG,
    LiftedConjugation P.ambientCover (center P.H) (B.toral σ) (action R.CG σ B.X) y ∧
    B.X = wideMap R.lift (B.k σ) * y * wideMap R.tsc (w σ))

/-- Keep the actual adelic cochains, before projection to adelic classes. -/
def triple (d : Gal F × Gal F → WidePoints R.Ssc.toGrp)
    (w : Gal F → WidePoints R.Tsc.toGrp) : R.tori.adelic.Triples :=
  (d, w, wideMap P.v B.t)

/-- The image of a factorization in degree-zero adelic hypercohomology. -/
def Represents (z : R.AdelicH0) : Prop :=
  ∃ (d : Gal F × Gal F → WidePoints R.Ssc.toGrp) (w : Gal F → WidePoints R.Tsc.toGrp),
    B.Defects d w ∧ ∃ h : B.triple d w ∈ R.tori.adelic.cycles,
      R.tori.adelic.classOf ⟨B.triple d w, h⟩ = z

end Factors
end AdelicPair

namespace TorusResolution

variable (R : TorusResolution i)

/-- The graph of `H⁰(𝔸,I ∖ G) → H⁰ab(𝔸,I ∖ G)` through any connected enlargement. -/
def HasAb (c : AdelicCoset i) (z : R.AdelicH0) : Prop :=
  ∃ (P : AdelicPair R) (x : WidePoints P.H), P.Presents c x ∧
    ∃ B : P.Factors x, B.Represents z

/-- Ambient abelianization, with degree `-2` trivial. -/
def HasAmbientAb (g : AdelicGroupPoints F G) (z : R.AmbientH0) : Prop :=
  ∃ (X : WidePoints R.CG) (t : WidePoints R.T.toGrp) (w : Gal F → WidePoints R.Tsc.toGrp),
    extend G g = wideMap (R.πG ≫ R.dG) X * wideMap R.t t ∧
    (∀ σ, X = action R.CG σ X * wideMap R.tsc (w σ)) ∧
    ∃ h : (1, w, t) ∈ R.ambient.cycles, R.ambient.classOf ⟨(1, w, t), h⟩ = z

/-- Pull a global endoscopic character back to adelic abelianized cohomology. -/
def evaluate (κ : R.K) (z : R.AdelicH0) : Circle := κ (R.tori.projection.onH0 z)

/-- Restriction `[κ]` along the ambient map in V.2. -/
def bracket (κ : R.K) (z : R.AmbientH0) : Circle := κ (R.ambientToClasses z)

/-- Equality `[κ] = ω` tested on the actual adelic group. -/
def Matches (κ : R.K) (ω : AdelicGroupPoints F G →ₜ* Circle) : Prop :=
  ∀ g z, R.HasAmbientAb g z → R.bracket κ z = ω g

theorem evaluate_fromAmbient (κ : R.K) (z : R.AmbientH0) :
    R.evaluate κ (R.fromAmbient.onH0 z) = R.bracket κ z := rfl

/-- All connected computations give the same class and the right action
corresponds to multiplication by the image of the ambient class. -/
def Abelianization : Prop :=
  (∀ (P : AdelicPair R) (x : WidePoints P.H), P.Invariant x →
    Nonempty (P.Factors x) ∧ ∀ B : P.Factors x,
      (∃ z, B.Represents z) ∧ ∀ d w, B.Defects d w → B.triple d w ∈ R.tori.adelic.cycles) ∧
  (∀ c, ∃! z, R.HasAb c z) ∧
  (∃ a : AdelicGroupPoints F G →ₜ* R.AmbientH0, ∀ g z, R.HasAmbientAb g z ↔ a g = z) ∧
  (∀ c g, ∃! c', AdelicCoset.IsTranslate (i := i) c g c') ∧
  (∀ c c' g z y, AdelicCoset.IsTranslate c g c' → R.HasAb c z → R.HasAmbientAb g y →
    R.HasAb c' (z * R.fromAmbient.onH0 y))

end TorusResolution

/-- The adelic abelianization used in Labesse V.2 for the stable rational pair. -/
def AdelicAbelianizationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p → ∀ R : TorusResolution (stableι hG θ p), R.Abelianization

end Langlands.Stabilization.TwistedElliptic
