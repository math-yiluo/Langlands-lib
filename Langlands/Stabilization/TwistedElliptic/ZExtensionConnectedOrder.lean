import Langlands.Stabilization.TwistedElliptic.CentralTamagawaIndex
import Langlands.GroupScheme.ZExtension

/-! # Change of connected order under a z-extension -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme CentralSequence

universe u

/-- For a z-extension the order downstairs equals the upstairs order
multiplied by the character restriction index. -/
def ZExtensionConnectedOrderStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {B H : GroupScheme (Spec (CommRingCat.of F))}
    {K : CommGroupScheme (Spec (CommRingCat.of F))}
    (k : K.toGrp ⟶ B) (π : B ⟶ H) (h : IsZExtension k π) (y z : ℝ),
    HasConnectedOrder h.source_reductive y → HasConnectedOrder h.target_reductive z →
    z = y * characterIndex k

end Langlands.Stabilization.TwistedElliptic
