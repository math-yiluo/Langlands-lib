import Langlands.Stabilization.Vanishing.TupleVanishing

/-! # Projected tuples when some ambient data are irrelevant -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical
open Langlands.Stabilization.Geometric Langlands.Endoscopy.Global

namespace Langlands.Stabilization.Vanishing

variable {F : Type} [Field F] [NumberField F] {S : Setting F}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)}
  {R : GroupScheme (Spec (CommRingCat.of F))} {r : R ⟶ S.twist.star.G}
  {Λ T : Type*} [CommGroup T] {pos : Λ → T}
  {J : SourceTests S ζ V} {C : ZCover S}

/-- A realization over each point of the full parameter coset. Transfer
data and their normalization are only required in the relevant case. -/
structure InducedDatum (J : SourceTests S ζ V) (C : ZCover S) where
  datum : S.Datum
  group : Realization datum
  setup : TransferSetup group ζ
  outside : ∀ v ∉ V, group.IsRelevantAt v
  data : group.IsRelevant → TransferData setup
  canonical : ∀ h, CanonicalData C (data h)

abbrev InducedDatum.ambient (A : InducedDatum J C) (h : A.group.IsRelevant) : Ambient S ζ :=
  ⟨A.datum, A.group, A.setup, A.data h⟩

namespace PlacedTuple

variable [Nonempty ↥V] (M : PlacedTuple r V pos) (A : Λ → InducedDatum J C)

abbrev Relevant (l : M.Image) := {x : M.Fibre l // (A x.val).group.IsRelevant}

/-- Restrict to relevant ambient data for normalized factors. A matching
point on the Levi gives an image also in every ambient group over it. -/
structure Restrictions where
  fibre : ∀ l : M.Image, LeviFibre J (fun x : M.Relevant A l => (A x.val.val).ambient x.property)
  localization : ∀ l i, (M.levi i).Localizes ((fibre l).L.atPlace i)
  images : ∀ l (x : M.Fibre l) i q p, ((fibre l).L.atPlace i).Matches q p →
    ∃ y, (A x.val).group.IsImage i.val y p.1 p.2.val
  comparison : ∀ shift, M.OnRepresentatives shift → ∀ l, Nonempty (M.Relevant A l) →
    (fibre l).Compatible C (fun x => pos x.val.val) M.A M.q M.arith shift

namespace Restrictions

variable {M A} (Y : M.Restrictions A)

abbrev Forms := ∀ l, (Y.fibre l).W →ₗ[ℂ] ℂ

/-- The term on the entire coset, with zero transfer for irrelevant data. -/
def term (d : Y.Forms) (x : Λ) : J.Test →ₗ[ℂ] ℂ :=
  if h : (A x).group.IsRelevant then
    (Y.fibre (M.label x)).evaluate (d (M.label x)) ⟨⟨x, rfl⟩, h⟩
  else 0

end Restrictions
end PlacedTuple

/-- Relevance on a fibre admitting a matching pair, support at each
place and vanishing of the contribution on a union of orbits. -/
def RelevantTuplesStatement {F : Type} [Field F] [NumberField F] {S : Setting F}
    {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)} [Nonempty ↥V]
    {R : GroupScheme (Spec (CommRingCat.of F))} (r : R ⟶ S.twist.star.G)
    (_hr : IsLeviIn r) (_missing : ¬ ComesFrom S.twist r)
    {Λ T : Type*} [CommGroup T] (pos : Λ → T) (M : PlacedTuple r V pos) (_hs : M.Active)
    {J : SourceTests S ζ V} {C : ZCover S} {A : Λ → InducedDatum J C}
    (Y : M.Restrictions A) : Prop :=
  (∀ l q p, (Y.fibre l).L.Matches q p → ∀ x : M.Fibre l, (A x.val).group.IsRelevant) ∧
  (∀ x, ¬ (Y.fibre (M.label x)).L.Corresponds → ∀ d, Y.term d x = 0) ∧
  Finite M.A.quotient ∧ ∃ shift : M.A.quotient →* T, M.OnRepresentatives shift ∧
    ∀ U : Finset Λ, (∀ x ∈ U, ∀ a, ∀ y, pos y = pos x * shift a → y ∈ U) →
    ∀ (d : Y.Forms) (f : J.Test), ∑ x ∈ U, Y.term d x f = 0

end Langlands.Stabilization.Vanishing
