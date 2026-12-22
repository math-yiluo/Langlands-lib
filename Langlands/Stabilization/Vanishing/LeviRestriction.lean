import Langlands.Stabilization.Vanishing.CanonicalProduct
import Langlands.Stabilization.Vanishing.LeviObstruction

/-! # Canonical transfer restricted to an endoscopic Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical
open Langlands.Stabilization.Geometric Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.Global Langlands.Endoscopy.Data Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Parameter

namespace Langlands.Stabilization.Vanishing

variable {F : Type} [Field F] [NumberField F] {S : Setting F}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)}

/-- A representative of a strongly regular conjugacy class with its component. -/
abbrev SourcePoint (S : Setting F) (v : Place F) :=
  Σ j, {x : (S.localComponent v j).points // (S.localComponent v j).StronglyRegular x}

/-- A local Levi and the auxiliary L-embedding on its endoscopic datum.
`images` describes the image in the quasi-split Levi before transport
to the inner form. -/
structure LocalLevi (S : Setting F) (v : Place F) where
  L : Component (AtPlace F v)
  incl : L.G ⟶ (S.localStar v).G
  levi : IsLeviIn incl
  galoisL : MatrixLGroup (Field.absoluteGaloisGroup (AtPlace F v))
  model : DualModel (AtPlace F v) L.G galoisL
  datum : StandardEndoscopicDatum (galoisL.weilPullback (S.localProjection v).toMonoidHom)
  H : Component (AtPlace F v)
  quasiSplit : IsQuasiSplit H.G
  galoisH : MatrixLGroup (Field.absoluteGaloisGroup (AtPlace F v))
  auxModel : DualModel (AtPlace F v) H.G galoisH
  embedding : datum.group →* ComplexGL galoisH.n × S.Wv v
  continuous : Continuous embedding
  injective : Function.Injective embedding
  lies_over : ∀ x, (embedding x).2 = x.val.2
  mem : ∀ x, ((embedding x).1, S.localProjection v (embedding x).2) ∈ galoisH.group
  images : H.points → Set L.points

namespace LocalLevi

variable {v : Place F} (M : LocalLevi S v)

def Regular (q : M.H.points) : Prop :=
  M.H.StronglyRegular q ∧ ∃ y ∈ M.images q, S.StronglyRegularAt v (rationalPoints.map M.incl y)

abbrev Row := {q // M.Regular q}

def Matches (q : M.Row) (p : SourcePoint S v) : Prop :=
  ∃ y ∈ M.images q.val, S.StronglyRegularAt v (rationalPoints.map M.incl y) ∧
    S.StablyMatches v (rationalPoints.map M.incl y) p.1 p.2.val

/-- Local transport of a Levi containing a strongly regular stable image. -/
def Descent : Prop :=
  ∀ y : M.L.points, S.StronglyRegularAt v (rationalPoints.map M.incl y) →
    ∀ p : SourcePoint S v, S.StablyMatches v (rationalPoints.map M.incl y) p.1 p.2.val →
      HasTransport (S.twist.localTwist v) M.incl

def Conjugate (p r : SourcePoint S v) : Prop :=
  ∃ t : {x : (S.localComponent v p.1).points // (S.localComponent v p.1).StronglyRegular x},
    (⟨p.1, t⟩ : SourcePoint S v) = r ∧
    ∃ x : (S.localComponent v p.1).points, x⁻¹ * p.2.val * x = t.val

end LocalLevi

/-- Data common to a fibre of the projection to the endoscopic Levis.
The representatives enumerate precisely the rational conjugacy classes
in each matching set. -/
structure LeviRows (S : Setting F) (V : Finset (Place F)) where
  atPlace : ∀ i : V, LocalLevi S i.val
  reps : ∀ i : V, (atPlace i).Row → Finset (SourcePoint S i.val)
  in_image : ∀ i q, ∀ p ∈ reps i q, (atPlace i).Matches q p
  covers : ∀ i q p, (atPlace i).Matches q p → ∃ r ∈ reps i q, LocalLevi.Conjugate r p
  unique : ∀ i q, ∀ p ∈ reps i q, ∀ r ∈ reps i q, LocalLevi.Conjugate p r → p = r

/-- The global datum determines the canonical transfer to its own auxiliary group. -/
structure Ambient (S : Setting F) {Z : GlobalCentralTorus S.G} (ζ : Z.Character) where
  datum : S.Datum
  group : Realization datum
  setup : TransferSetup group ζ
  data : TransferData setup

/-- The local endoscopic Levi maps to the Levi upstairs, allowing an
additional central extension of the latter. -/
structure LeviTarget {v : Place F} (M : LocalLevi S v) (A : Ambient S ζ) where
  N : Component (AtPlace F v)
  incl : N.G ⟶ (A.setup.aux.localTarget v).G
  levi : IsLeviIn incl
  project : M.H.G ⟶ N.G
  kernel : CommGroupScheme (Spec (CommRingCat.of (AtPlace F v)))
  induced : IsInducedTorus kernel
  embed : kernel.toGrp ⟶ M.H.G
  closed : IsClosedSubgroup embed
  central : IsCentral embed
  quotient : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range embed) project
  row : M.Row → (A.setup.locus v).regular
  point : ∀ q, (row q).val.2.val = rationalPoints.map (project ≫ incl) q.val
  full : ∀ q : M.H.points, M.H.StronglyRegular q → ∀ r : (A.setup.locus v).regular,
    r.val.2.val = rationalPoints.map (project ≫ incl) q → M.Regular q
  image : ∀ q (p : SourcePoint S v), (A.setup.locus v).image (row q).val p ↔ M.Matches q p
  change : M.H.points →* ℂˣ

namespace LeviRows

variable (L : LeviRows S V)
abbrev Row := ∀ i, (L.atPlace i).Row
abbrev Points (S : Setting F) (V : Finset (Place F)) := ∀ i : V, SourcePoint S i.val

def Matches (q : L.Row) (p : Points S V) : Prop := ∀ i, (L.atPlace i).Matches (q i) (p i)

def tuples (q : L.Row) : Finset (Points S V) := Fintype.piFinset fun i => L.reps i (q i)

def Corresponds : Prop := ∀ i : V, HasTransport (S.twist.localTwist i.val) (L.atPlace i).incl

end LeviRows

/-- The choice of Levi embedding is part of `L` and is independent of `A`. -/
abbrev Restriction (L : LeviRows S V) (A : Ambient S ζ) :=
  ∀ i, LeviTarget (L.atPlace i) A

/-- Fixed levels and normalized orbital measures for the source, including
the joint factor at the infinite places. -/
structure SourceTests (S : Setting F) {Z : GlobalCentralTorus S.G} (ζ : Z.Character)
    (V : Finset (Place F)) where
  admissible : S.IsAdmissible V
  levels : TransferLevels S.G
  ordinary : (levels.tests ζ).Source

namespace SourceTests
variable (J : SourceTests S ζ V)
abbrev Test := (J.levels.tests ζ).At V

def blockPoints (p : LeviRows.Points S V) :
    ∀ i : blocks V, (J.levels.tests ζ).Points i.val
  | ⟨none, _⟩ => fun w => p ⟨.inl w, J.admissible.infinite_mem w⟩
  | ⟨some v, h⟩ => p ⟨.inr v, (some_mem_blocks V v).mp h⟩

def orbital (p : LeviRows.Points S V) : J.Test →ₗ[ℂ] ℂ :=
  J.ordinary.family.orbitalAt (blocks V) (J.blockPoints p)
end SourceTests

namespace Restriction

variable {L : LeviRows S V} {A : Ambient S ζ} (X : Restriction L A)

def correction (q : L.Row) (i : V) : ℂˣ := (X i).change (q i).val

def factor (q : L.Row) (p : LeviRows.Points S V) : ℂ :=
  ∏ i, (X.correction q i).val * (A.data.factors i.val).Δ ((X i).row (q i)) (p i)

def pairs (q : L.Row) (p : LeviRows.Points S V) (h : L.Matches q p) (i : V) :
    A.setup.Pair i.val :=
  ⟨(X i).row (q i), p i, ((X i).image _ _).mpr (h i)⟩

/-- Transfer followed by the modified constant term in stable orbital coordinates. -/
def transfer (J : SourceTests S ζ V) : J.Test →ₗ[ℂ] (L.Row → ℂ) :=
  LinearMap.pi fun q => ∑ p ∈ L.tuples q, X.factor q p • J.orbital p

end Restriction

/-- Support and scalar comparison on all tests and stable linear forms. -/
def LeviRestrictionStatement {F : Type} [Field F] [NumberField F] {S : Setting F}
    {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)}
    (J : SourceTests S ζ V) (L : LeviRows S V) (_descent : ∀ i, (L.atPlace i).Descent)
    {A : Ambient S ζ} (X : Restriction L A) : Prop :=
  (∀ q p, X.factor q p ≠ 0 ↔ L.Matches q p) ∧
  (∀ q p (h : L.Matches q p),
    X.factor q p = (modified A.data (X.pairs q p h) (X.correction q)).val) ∧
  (∀ f, X.transfer J f ≠ 0 → L.Corresponds) ∧
  ∀ (B : Ambient S ζ) (Y : Restriction L B) (c : ℂ),
    (∀ q p, Y.factor q p = c * X.factor q p) → Y.transfer J = c • X.transfer J ∧
    ∀ (W : Submodule ℂ (L.Row → ℂ)) (d : W →ₗ[ℂ] ℂ) (f : J.Test)
      (hx : X.transfer J f ∈ W) (hy : Y.transfer J f ∈ W),
      d ⟨Y.transfer J f, hy⟩ = c * d ⟨X.transfer J f, hx⟩

end Langlands.Stabilization.Vanishing
