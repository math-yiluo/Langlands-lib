import Langlands.Stabilization.TwistedElliptic.SpecialTransport

/-! # Closedness of the adelic stabilizer in the inner model of an enlargement -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

/-- For every inner model `Y` of a connected enlargement `P` and every point
`x` of `P.H` over the geometric adeles, the subgroup `Y.stabilizer x` of the
adelic points of `Y.B` is closed. -/
def InnerStabilizerClosedStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L) {q : Geom L.group}
    {M : StableModel L q} {R : TorusResolution M.i} (P : Enlargement M R)
    (Y : P.Inner D) (x : WidePoints P.H),
    IsClosed (Y.stabilizer x : Set (AdelicGroupPoints F Y.B))

end Langlands.Stabilization.TwistedElliptic
