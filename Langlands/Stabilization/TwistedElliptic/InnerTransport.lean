import Langlands.Stabilization.TwistedElliptic.SpecialTransport

/-! # Unique transported measure on the adelic stabilizer of an admissible point -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

/-- For a connected reductive `G`, a special point `q` of the twisted inner
form `D`, an inner model `Y` of the connected enlargement `P`, and an
admissible point `x` of `P.H` over the geometric adeles, there is exactly one
measure on `Y.stabilizer x` that is a transport of the Tamagawa-normalized
measure of the rational model in the sense of `Enlargement.Inner.IsTransport`. -/
def InnerTransportStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
    ∀ (Y : P.Inner D) (x : WidePoints P.H), P.Admissible D x →
      ∃! m : Measure (Y.stabilizer x), Y.IsTransport x m

end Langlands.Stabilization.TwistedElliptic
