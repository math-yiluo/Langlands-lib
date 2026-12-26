import Langlands.Stabilization.TwistedElliptic.OrbitalSign
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction

/-! # Statement: local components of the endpoints of stable adelic cosets -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer GaloisPointComparison

universe u

namespace OrbitalSign

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The automorphism `θ_v` of `G_{F_v}` obtained from `θ` by extension of scalars to the
completion at a finite place `v`. -/
abbrev finiteTwist (θ : G ≅ G) (v : Global.FinitePlace F) :=
  (GroupScheme.baseChange (baseMap F (FiniteCompletion F v))).mapIso θ

/-- The component `δ_v` of an adelic point at a finite place `v`, as a rational point of
`G_{F_v}`. -/
abbrev finitePoint (δ : AdelicGroupPoints F G) (v : Global.FinitePlace F) :=
  (baseChangeCoeffEquiv F (FiniteCompletion F v) G).symm (AdelicGroupPoints.atFinitePlace F G v δ)

/-- The automorphism `θ_w` of `G_{F_w}` at a real place `w`. -/
abbrev realTwist (θ : G ≅ G) (w : {w : NumberField.InfinitePlace F // w.IsReal}) :=
  (GroupScheme.baseChange (baseMap F w.val.Completion)).mapIso θ

/-- The component `δ_w` of an adelic point at a real place `w`, as a rational point of
`G_{F_w}`. -/
abbrev realPoint (δ : AdelicGroupPoints F G) (w : {w : NumberField.InfinitePlace F // w.IsReal}) :=
  (baseChangeCoeffEquiv F w.val.Completion G).symm (AdelicGroupPoints.atInfinitePlace F G w.val δ)

/-- `δ_v θ_v` is quasi-semisimple at every finite place `v` and at every real place. -/
def IsLocallyQuasiSemisimple (θ : G ≅ G) (δ : AdelicGroupPoints F G) : Prop :=
  (∀ v : Global.FinitePlace F, IsQuasiSemisimple (finiteTwist θ v) (finitePoint δ v)) ∧
    ∀ w : {w : NumberField.InfinitePlace F // w.IsReal},
      IsQuasiSemisimple (realTwist θ w) (realPoint δ w)

/-- At a finite place `v`, the neutral components of the twisted centralizers of `δ_v θ_v` and
of `ε_v θ_v` are isomorphic over `F_v`. -/
def FiniteNeutralIso (hG : IsConnectedReductive G) (θ : G ≅ G) (δ ε : AdelicGroupPoints F G)
    (v : Global.FinitePlace F) : Prop :=
  letI : CharZero (FiniteCompletion F v) :=
    charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F v)).injective
  Nonempty (neutral (finiteTwist θ v) (finitePoint δ v)
      (hG.baseChange_fieldPoint (baseMap F (FiniteCompletion F v))) ≅
    neutral (finiteTwist θ v) (finitePoint ε v)
      (hG.baseChange_fieldPoint (baseMap F (FiniteCompletion F v))))

/-- At a real place `w`, the neutral components of the twisted centralizers of `δ_w θ_w` and
of `ε_w θ_w` are isomorphic over `F_w`. -/
def RealNeutralIso (hG : IsConnectedReductive G) (θ : G ≅ G) (δ ε : AdelicGroupPoints F G)
    (w : {w : NumberField.InfinitePlace F // w.IsReal}) : Prop :=
  letI : CharZero w.val.Completion :=
    charZero_of_injective_algebraMap (algebraMap F w.val.Completion).injective
  Nonempty (neutral (realTwist θ w) (realPoint δ w)
      (hG.baseChange_fieldPoint (baseMap F w.val.Completion)) ≅
    neutral (realTwist θ w) (realPoint ε w)
      (hG.baseChange_fieldPoint (baseMap F w.val.Completion)))

/-- The neutral component of the twisted centralizer of `p θ` over `F`, extended to `F_v`, is
isomorphic to the neutral component of the twisted centralizer of `p_v θ_v` at every finite
place `v` and every real place. -/
def NeutralBaseChange (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G) : Prop :=
  (∀ v : Global.FinitePlace F,
    letI : CharZero (FiniteCompletion F v) :=
      charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F v)).injective
    Nonempty (baseChangeField (neutral θ p hG) (FiniteCompletion F v) ≅
      neutral (finiteTwist θ v) (finitePoint (adelicPoint p) v)
        (hG.baseChange_fieldPoint (baseMap F (FiniteCompletion F v))))) ∧
  ∀ w : {w : NumberField.InfinitePlace F // w.IsReal},
    letI : CharZero w.val.Completion :=
      charZero_of_injective_algebraMap (algebraMap F w.val.Completion).injective
    Nonempty (baseChangeField (neutral θ p hG) w.val.Completion ≅
      neutral (realTwist θ w) (realPoint (adelicPoint p) w)
        (hG.baseChange_fieldPoint (baseMap F w.val.Completion)))

end OrbitalSign

open OrbitalSign

/-- **Local components of the endpoints of stable adelic cosets** (Labesse, *Cohomologie,
stabilisation et changement de base* (1999), §1.7, Definition 1.7.1, pp. 36–37; Labesse,
*Stable twisted trace formula: elliptic terms* (2004), §V.2, pp. 524–525). Let `F` be a number
field, `G` a connected reductive group over `F`, `θ` an automorphism of `G` and `p ∈ G(F)` with
`p θ` quasi-semisimple, and write `I` for the neutral component of the twisted centralizer.

- `p_v θ_v` is quasi-semisimple at every finite and real place `v`, and `I_{F_v}` is the
  neutral component of the twisted centralizer of `p_v θ_v`, up to isomorphism.
- For every adelic coset `c` of the stable centralizer of `p θ` with endpoint `δ ∈ G(𝔸)`,
  `δ_v θ_v` is quasi-semisimple at every finite and real place `v`, and for all but finitely
  many finite places `v` the neutral component of the twisted centralizer of `δ_v θ_v` is
  isomorphic over `F_v` to that of `p_v θ_v`.
- If `c'` is the right translate of `c` by `g ∈ G(𝔸)` and `δ'` an endpoint of `c'`, then at
  every finite and real place `v` the neutral components of the twisted centralizers of
  `δ_v θ_v` and `δ'_v θ_v` are isomorphic over `F_v`. -/
def AdelicEndpointLocalStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p →
    (IsLocallyQuasiSemisimple θ (adelicPoint p) ∧ NeutralBaseChange hG θ p) ∧
    ∀ (c : AdelicCoset (stableι hG θ p)) (δ : AdelicGroupPoints F G), c.HasEndpoint θ p δ →
      (IsLocallyQuasiSemisimple θ δ ∧
        {v | ¬ FiniteNeutralIso hG θ δ (adelicPoint p) v}.Finite) ∧
      ∀ (g : AdelicGroupPoints F G) (c' : AdelicCoset (stableι hG θ p))
        (δ' : AdelicGroupPoints F G), c.IsTranslate g c' → c'.HasEndpoint θ p δ' →
          (∀ v, FiniteNeutralIso hG θ δ δ' v) ∧ ∀ w, RealNeutralIso hG θ δ δ' w

end Langlands.Stabilization.TwistedElliptic
