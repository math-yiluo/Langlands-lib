import Langlands.Stabilization.TwistedElliptic.AdelicTransport

/-! # The inputs of the transport to adelic inner forms

`AdelicTransportStatement` asks, for every connected enlargement of a quasi-semisimple stable
pair, for a unique family of Haar measures on the adelic stabilizers `AdelicPair.stab x`
characterized by `AdelicPair.IsTransport`. This module separates three inputs of that statement
and the implication that assembles them, together with `ConnectedTamagawaStatement`:

* existence of a family transported from any Haar measure on the adelic points of `A`
  (`AdelicTransportExistsStatement`);
* connectedness of the representatives under adelic translation of the coset and change at a
  single place (`AdelicChainStatement`);
* independence of the chart in the asymptotic volume of tubes (`AdelicTubeRatioStatement`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u v

namespace TraceDensity

variable {B : Type v} [Group B] [TopologicalSpace B] [MeasurableSpace B]
  {K : Type u} [NontriviallyNormedField K] {n : ℕ}

/-- Every two charts of `S` with nonsingular Gram matrices, of dimensions `d` and `d'`, give
tubes thickened by `C` whose volumes for `m` have asymptotic ratio equal to the ratio of the
trace densities. -/
def Calibrated (M : B → Matrix (Fin n) (Fin n) K) (mult : ℕ) (S : Subgroup B) (C : Set B)
    (m : Measure B) : Prop :=
  ∀ (d d' : ℕ) (c : Chart S M d) (c' : Chart S M d'), c.gram.det ≠ 0 → c'.gram.det ≠ 0 →
    Tendsto (fun r => (m (c'.tube C r)).toReal / (m (c.tube C r)).toReal)
      (𝓝[>] 0) (𝓝 (c'.density mult / c.density mult))

end TraceDensity

variable {F : Type u} [Field F] [NumberField F]
  {I G H : GroupScheme (Spec (CommRingCat.of F))}

namespace TraceDensity

/-- `Calibrated` at a place, with the matrices of `ρ` evaluated at that place and the
multiplicities of `Compare`. -/
def CalibratedAt {n : ℕ} (ρ : MatrixRepresentation H (Fin n))
    (S : Subgroup (AdelicGroupPoints F H)) (C : Set (AdelicGroupPoints F H))
    (m : AdelicMeasure H) : Place F → Prop
  | .inl w =>
    letI : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    Calibrated (K := w.Completion) (fun g =>
      (ρ.affineMatrix (CommAlgCat.of F w.Completion)
        (AdelicGroupPoints.atInfinitePlace F H w g)).val) w.mult S C m
  | .inr v =>
    letI : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    Calibrated (K := FiniteCompletion F v) (fun g =>
      (ρ.affineMatrix (CommAlgCat.of F (FiniteCompletion F v))
        (AdelicGroupPoints.atFinitePlace F H v g)).val) 1 S C m

end TraceDensity

namespace AdelicPair

open TraceDensity

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R : TorusResolution i}
  (P : AdelicPair R)

/-- The coset of `y` is a translate of the coset of `x` by an adelic point of `H`:
`y ∈ A(F̄ ⊗ 𝔸) · x · g`. This is the hypothesis of the conjugation clause of `IsTransport`. -/
def ConjStep (x y : P.Rep) : Prop :=
  ∃ g : AdelicGroupPoints F P.H, y.val * (x.val * extend P.H g)⁻¹ ∈ (wideMap P.a).range

/-- The stabilizers of `x` and `y` agree away from some place. This is the hypothesis of the
one-place clause of `IsTransport`. -/
def PlaceStep (x y : P.Rep) : Prop :=
  ∃ p : Place F, away (P.stab x) p = away (P.stab y) p

/-- One step of either kind. -/
def Step (x y : P.Rep) : Prop :=
  P.ConjStep x y ∨ P.PlaceStep x y

/-- `IsTransport` with the base measure `da` on the adelic points of `A` prescribed and not
required to be the connected Tamagawa measure. -/
def TransportsFrom (da : AdelicMeasure P.A) (m : P.Family) : Prop :=
  (∀ x, (m x).IsHaarMeasure ∧ (m x).IsMulRightInvariant) ∧
  (∀ x : P.Rep, x.val = 1 →
    P.push m x = da.map (AdelicGroupPoints.map F P.A P.H P.a)) ∧
  (∀ (x y : P.Rep) (g : AdelicGroupPoints F P.H),
    y.val * (x.val * extend P.H g)⁻¹ ∈ (wideMap P.a).range →
    P.push m y = (P.push m x).map (fun a => g⁻¹ * a * g)) ∧
  ∀ (x y : P.Rep) (p : Place F), away (P.stab x) p = away (P.stab y) p →
    ∀ (n : ℕ) (ρ : MatrixRepresentation P.H (Fin n)), IsClosedSubgroup ρ →
    ∀ C : Set (away (P.stab x) p), IsCompact C → C ∈ 𝓝 1 →
      Compare ρ (atOnly (P.stab x) p) (atOnly (P.stab y) p) (Subtype.val '' C)
        (P.push m x) (P.push m y) p

end AdelicPair

/-- Existence of the transport from a given Haar measure: for every adelic pair and every Haar
measure `da` on the adelic points of `A` there is a family of Haar measures on the stabilizers
with base measure `da`, compatible with adelic translation of the coset and with the one-place
comparison of trace densities. -/
def AdelicTransportExistsStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i)
    (P : AdelicPair R) (da : AdelicMeasure P.A), da.IsHaarMeasure →
    ∃ m : P.Family, P.TransportsFrom da m

/-- Every representative of the connected model is joined to the base point `1` by a finite
chain of steps `AdelicPair.Step`, each step taken in either direction. -/
def AdelicChainStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i)
    (P : AdelicPair R) (x₀ x : P.Rep), x₀.val = 1 → Relation.EqvGen P.Step x₀ x

/-- For a Haar measure on a stabilizer, a place `p`, a closed matrix embedding of `H` and a
compact neighborhood `C` of the identity in the part of the stabilizer away from `p`, every two
nondegenerate charts of the part of the stabilizer at `p` give the same asymptotic ratio of tube
volumes as of trace densities. -/
def AdelicTubeRatioStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i)
    (P : AdelicPair R) (x : P.Rep) (dm : Measure (P.stab x)), dm.IsHaarMeasure →
    ∀ (p : Place F) (n : ℕ) (ρ : MatrixRepresentation P.H (Fin n)), IsClosedSubgroup ρ →
    ∀ C : Set (TraceDensity.away (P.stab x) p), IsCompact C → C ∈ 𝓝 1 →
      TraceDensity.CalibratedAt ρ (TraceDensity.atOnly (P.stab x) p) (Subtype.val '' C)
        (dm.map Subtype.val) p

/-- The connected Tamagawa characterization, existence of the transport from a Haar measure,
chain connectedness of the representatives and chart independence of tube volumes imply the
existence and uniqueness of the transported measures. -/
def AdelicTransportReductionStatement : Prop :=
  ConnectedTamagawaStatement.{u} → AdelicTransportExistsStatement.{u} →
    AdelicChainStatement.{u} → AdelicTubeRatioStatement.{u} → AdelicTransportStatement.{u}

end Langlands.Stabilization.TwistedElliptic
