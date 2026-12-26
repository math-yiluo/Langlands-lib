import Langlands.Stabilization.TwistedElliptic.EndoscopicCharacters
import Langlands.Stabilization.TwistedElliptic.AdelicAbelianization

/-! # Inputs for the topology and duality of endoscopic characters

The three inputs concern torus resolutions of the stable centralizer inclusion of a
rational quasi-semisimple point. They specify closed edge kernels, control of the ambient
image by adelic representatives, and functorial comparison maps continuous on the edges.

The reduction statement asserts that the three together imply `EndoscopicCharacterStatement`.
See Labesse, *Cohomologie, stabilisation et changement de base*, §1.8, and Labesse,
*Stable twisted trace formula: elliptic terms*, IV.1.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Centralizer Global

universe u

section Resolution

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]

namespace TorusResolution

/-- The kernels of the adelic and adelic-class edge maps are closed in the adelic points of
the degree-zero torus. -/
def EdgeKernelsClosed {i : I ⟶ G} (R : TorusResolution i) : Prop :=
  IsClosed (R.tori.adelicEdge.ker : Set (Points R.tori.C 𝔸[F])) ∧
    IsClosed (R.tori.classEdge.ker : Set (Points R.tori.C 𝔸[F]))

/-- The points mapping into the ambient image form a closed set in the adelic torus.
Modulo the ambient image, finitely many translates of the classes from one compact
set of adelic torus points cover the class group. -/
def AmbientImageControlled {i : I ⟶ G} (R : TorusResolution i) : Prop :=
  IsClosed (R.tori.classEdge ⁻¹' (R.ambientToClasses.range : Set R.ClassH0)) ∧
    ∃ (s : Set R.ClassH0) (K : Set (Points R.tori.C 𝔸[F])), s.Finite ∧ IsCompact K ∧
      ∀ x : R.ClassH0, ∃ y ∈ s, ∃ t ∈ K, ∃ z : R.AmbientH0,
        x = y * R.tori.classEdge t * R.ambientToClasses z

/-- A system of comparison maps between the degree-zero groups of all torus resolutions of
`i`. The maps are functorial, respect the two abelianization relations and commute
with the ambient map before projection and with the projection. Continuity is tested
on the adelic edges of the relative and ambient complexes. -/
structure ComparisonSystem (i : I ⟶ G) where
  /-- Comparison of `H⁰ab(𝔸_F, I ∖ G)`. -/
  adelic : ∀ R S : TorusResolution i, R.AdelicH0 →* S.AdelicH0
  /-- Comparison of `H⁰ab(𝔸_F/F, I ∖ G)`. -/
  classes : ∀ R S : TorusResolution i, R.ClassH0 →* S.ClassH0
  /-- Comparison of `H⁰ab(𝔸_F, G)`. -/
  ambient : ∀ R S : TorusResolution i, R.AmbientH0 →* S.AmbientH0
  adelic_id : ∀ (R : TorusResolution i) x, adelic R R x = x
  classes_id : ∀ (R : TorusResolution i) x, classes R R x = x
  ambient_id : ∀ (R : TorusResolution i) x, ambient R R x = x
  adelic_comp : ∀ (R S U : TorusResolution i) x, adelic S U (adelic R S x) = adelic R U x
  classes_comp : ∀ (R S U : TorusResolution i) x, classes S U (classes R S x) = classes R U x
  ambient_comp : ∀ (R S U : TorusResolution i) x, ambient S U (ambient R S x) = ambient R U x
  continuous_adelic_edge : ∀ R S : TorusResolution i, Continuous (adelic R S ∘ R.tori.adelicEdge)
  continuous_ambient_edge : ∀ R S : TorusResolution i, Continuous (ambient R S ∘ R.ambientEdge)
  projection : ∀ (R S : TorusResolution i) x,
    classes R S (R.tori.projection.onH0 x) = S.tori.projection.onH0 (adelic R S x)
  fromAmbient : ∀ (R S : TorusResolution i) x,
    adelic R S (R.fromAmbient.onH0 x) = S.fromAmbient.onH0 (ambient R S x)
  hasAb : ∀ (R S : TorusResolution i) c z, R.HasAb c z → S.HasAb c (adelic R S z)
  hasAmbientAb : ∀ (R S : TorusResolution i) g z,
    R.HasAmbientAb g z → S.HasAmbientAb g (ambient R S z)

end TorusResolution

end Resolution

/-- In every torus resolution of the stable centralizer inclusion, the edge kernels are
closed. -/
def EdgeKernelsClosedStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p → ∀ R : TorusResolution (stableι hG θ p), R.EdgeKernelsClosed

/-- Every torus resolution admits closedness and compact representative control on the
adelic torus for the ambient image. -/
def AmbientImageControlStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p → ∀ R : TorusResolution (stableι hG θ p), R.AmbientImageControlled

/-- The torus resolutions of the stable centralizer inclusion admit a comparison system. -/
def ResolutionComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p → Nonempty (TorusResolution.ComparisonSystem (stableι hG θ p))

/-- The three inputs imply local compactness, the duality description and the independence of
the resolution. -/
def EndoscopicCharacterReductionStatement : Prop :=
  EdgeKernelsClosedStatement.{u} → AmbientImageControlStatement.{u} →
    ResolutionComparisonStatement.{u} → EndoscopicCharacterStatement.{u}

end Langlands.Stabilization.TwistedElliptic
