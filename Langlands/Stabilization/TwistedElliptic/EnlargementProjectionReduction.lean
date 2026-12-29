import Langlands.Stabilization.TwistedElliptic.HomogeneousMeasureInputs
import Langlands.Analysis.Local.QuotientKernelCancellation

/-! # Common projections for the adelic homogeneous space -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer QuotientIntegration

universe u

/-- Every representative in the source projects to one in the target. The projection
respects presentations of cosets, and its two Weil formulas use the same kernel measure. -/
def AdelicPair.Projects {F : Type u} [Field F] [NumberField F]
    {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
    {i : I ⟶ G} {S R : TorusResolution i} (Q : AdelicPair S) (P : AdelicPair R) : Prop :=
  letI := Q.reductive.isAffineHom
  letI := P.reductive.isAffineHom
  letI : IsAffine Q.H.X.left := isAffine_of_isAffineHom Q.H.X.hom
  letI : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  ∀ x : Q.Rep, ∃ (z : P.Rep) (p : OpenProjection (Q.stab x) (P.stab z)),
    (∀ g c, Q.Presents c (x.val * extend Q.H g) ↔
      P.Presents c (z.val * extend P.H (p.hom g))) ∧
    ∀ (dc : AdelicMeasure Q.H) (m : Q.Family) (dh : AdelicMeasure P.H) (n : P.Family),
      IsConnectedTamagawa dc → Q.IsTransport m → IsConnectedTamagawa dh → P.IsTransport n →
        p.SameKernel dc (m x) dh (n z)

/-- A third connected enlargement projects to both given enlargements, with the
kernel normalizations compatible on the ambient groups and the stabilizers. -/
def CommonProjectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p →
    ∀ (R : TorusResolution (stableι hG θ p)) (P : AdelicPair R)
      (R' : TorusResolution (stableι hG θ p)) (P' : AdelicPair R'),
      ∃ (S : TorusResolution (stableι hG θ p)) (Q : AdelicPair S), Q.Projects P ∧ Q.Projects P'

/-- The connected and transported normalizations together with common projections
suffice for independence of the topology and measure. -/
def EnlargementProjectionReductionStatement : Prop :=
  ConnectedTamagawaStatement.{u} → AdelicTransportStatement.{u} →
    CommonProjectionStatement.{u} → EnlargementIndependenceStatement.{u}

end Langlands.Stabilization.TwistedElliptic
