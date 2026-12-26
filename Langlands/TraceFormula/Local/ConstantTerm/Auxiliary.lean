import Langlands.TraceFormula.Local.ConstantTerm.Parabolic
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryLevi

/-! # The auxiliary constant term with a central character -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local.ConstantTerm

open MeasureTheory Topology
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open scoped NNReal ENNReal PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w z u₁ v₁ w₁ z₁ t

/-- A central extension over a twisted Levi chart `P` of `(B, C)`: a surjective open continuous
homomorphism `π : G₁ → G` whose kernel is the image of a group `Z` in the center of `G₁`, through
a homomorphism `c : Z → M₁` followed by a continuous homomorphism `i : M₁ → G₁`, together with
twisted spaces `X₁` under `G₁` and `Y₁` under `M₁`, a morphism of twisted spaces `j : Y₁ → X₁`
over `i`, and continuous maps `π_X : X₁ → X` and `π_Y : Y₁ → Y` over `π` compatible with `j` and
`P.j`. The map `π_Y` is surjective and open, and its fibres are the orbits of the image of `Z`,
so that it identifies `Y` with the quotient of `Y₁` by `Z`. Conjugation by the image of `Z` is
trivial on `X₁`, and `σ` lifts the unipotent radical `U` of `P` to `G₁`. -/
structure AuxiliaryChart {G : Type u} [Group G] [TopologicalSpace G] {X : Type v}
    [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M] {Y : Type z}
    [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C)
    {G₁ : Type u₁} [Group G₁] [TopologicalSpace G₁] {X₁ : Type v₁} [TopologicalSpace X₁]
    {M₁ : Type w₁} [Group M₁] [TopologicalSpace M₁] {Y₁ : Type z₁} [TopologicalSpace Y₁]
    (B₁ : TwistedSpace G₁ X₁) (C₁ : TwistedSpace M₁ Y₁) (Z : Type t) [CommGroup Z] where
  ambient : B₁.IsTopological
  π : G₁ →ₜ* G
  surjective : Function.Surjective π
  openMap : IsOpenMap π
  i : M₁ →ₜ* G₁
  c : Z →* M₁
  central : ∀ a g, i (c a) * g = g * i (c a)
  kernel : ∀ g, π g = 1 ↔ ∃ a, i (c a) = g
  conjCenter : ∀ a x, B₁.conj (i (c a)) x = x
  j : Y₁ → X₁
  continuousJ : Continuous j
  left : ∀ m y, j (C₁.left m y) = B₁.left (i m) (j y)
  right : ∀ y m, j (C₁.right y m) = B₁.right (j y) (i m)
  πX : X₁ → X
  πY : Y₁ → Y
  continuousX : Continuous πX
  continuousY : Continuous πY
  projectLeft : ∀ g x, πX (B₁.left g x) = B.left (π g) (πX x)
  projectRight : ∀ x g, πX (B₁.right x g) = B.right (πX x) (π g)
  projectJ : ∀ y, πX (j y) = P.j (πY y)
  surjectiveY : Function.Surjective πY
  openY : IsOpenMap πY
  fiberY : ∀ y y', πY y = πY y' ↔ ∃ a, C₁.left (c a) y = y'
  σ : P.U →ₜ* G₁
  lift : ∀ u, π (σ u) = u.val

namespace AuxiliaryChart

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} [TopologicalSpace X]
  {M : Type w} [Group M] [TopologicalSpace M] {Y : Type z} [TopologicalSpace Y]
  {B : TwistedSpace G X} {C : TwistedSpace M Y} {P : LeviChart B C}
  {G₁ : Type u₁} [Group G₁] [TopologicalSpace G₁] {X₁ : Type v₁} [TopologicalSpace X₁]
  {M₁ : Type w₁} [Group M₁] [TopologicalSpace M₁] {Y₁ : Type z₁} [TopologicalSpace Y₁]
  {B₁ : TwistedSpace G₁ X₁} {C₁ : TwistedSpace M₁ Y₁} {Z : Type t} [CommGroup Z]
  (A : AuxiliaryChart P B₁ C₁ Z)

/-- The action of `g ∈ G` on `X₁` by conjugation through a lift of `g` to `G₁`; it does not
depend on the lift, since conjugation by the kernel of `π` is trivial. -/
def act (g : G) (x : X₁) : X₁ := B₁.conj (Function.surjInv A.surjective g) x

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
  [MeasurableSpace M]

/-- The auxiliary normalized constant term
`f_{M₁,ω}(y) = δ_P(π_Y y)^{1/2} ∫_{U × K} ω(k) f(k⁻¹ j(y) σ(u) k) du dk`, where `k` acts on `X₁`
by `act`, for the measure on `U × K` deduced from the Haar measures `dg` and `dm` by the Iwasawa
integration formula. -/
def constantTerm (dg : Measure G) (dm : Measure M) (ω : G →* ℂˣ) (f : X₁ → ℂ) (y : Y₁) : ℂ :=
  (NNReal.sqrt (P.modulus (A.πY y)) : ℂ) * ∫ q : P.U × P.K,
    (ω q.2.val : ℂ) * f (A.act q.2.val (B₁.right (A.j y) (A.σ q.1))) ∂P.radicalMeasure dg dm

end AuxiliaryChart

/-- The central character: if `f(c x) = χ(c)⁻¹ f(x)` for every `c` in the image of `Z`, then the
auxiliary constant term satisfies the same relation on `Y₁`. -/
def AuxiliaryCentralStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] [LocallyCompactSpace G]
    {X : Type v} [TopologicalSpace X]
    {M : Type w} [Group M] [TopologicalSpace M] [MeasurableSpace M]
    {Y : Type z} [TopologicalSpace Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C)
    {G₁ : Type u} [Group G₁] [TopologicalSpace G₁] {X₁ : Type v} [TopologicalSpace X₁]
    {M₁ : Type w} [Group M₁] [TopologicalSpace M₁] {Y₁ : Type z} [TopologicalSpace Y₁]
    {B₁ : TwistedSpace G₁ X₁} {C₁ : TwistedSpace M₁ Y₁} {Z : Type w} [CommGroup Z]
    (A : AuxiliaryChart P B₁ C₁ Z) (dg : Measure G) (dm : Measure M) (ω : G →* ℂˣ)
    (χ : Z →* ℂˣ) (f : X₁ → ℂ),
    (∀ a x, f (B₁.left (A.i (A.c a)) x) = (((χ a)⁻¹ : ℂˣ) : ℂ) * f x) →
    ∀ a y, A.constantTerm dg dm ω f (C₁.left (A.c a) y) =
      (((χ a)⁻¹ : ℂˣ) : ℂ) * A.constantTerm dg dm ω f y

/-- Compact support modulo the center: for a continuous function `f` on `X₁` whose support lies
over a compact subset of `X` and a continuous character `ω` of `G`, the integral defining the
auxiliary constant term converges absolutely at every point of `Y₁`, the auxiliary constant term
is continuous, and its support is compact modulo `Z`: every point of the support has a translate
by the image of `Z` in a fixed compact subset `Ω` of `Y₁`. -/
def AuxiliaryCompactStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {X : Type v} [TopologicalSpace X] [T2Space X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {Y : Type z} [TopologicalSpace Y] [T2Space Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C)
    {G₁ : Type u} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    {X₁ : Type v} [TopologicalSpace X₁]
    {M₁ : Type w} [Group M₁] [TopologicalSpace M₁] {Y₁ : Type z} [TopologicalSpace Y₁]
    [LocallyCompactSpace Y₁]
    {B₁ : TwistedSpace G₁ X₁} {C₁ : TwistedSpace M₁ Y₁} {Z : Type w} [CommGroup Z]
    (A : AuxiliaryChart P B₁ C₁ Z) (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M)
    [dm.IsHaarMeasure] (ω : G →* ℂˣ), Continuous ω → ∀ f : X₁ → ℂ, Continuous f →
    (∃ S : Set X, IsCompact S ∧ ∀ x, f x ≠ 0 → A.πX x ∈ S) →
    (∀ y, Integrable (fun q : P.U × P.K =>
        (ω q.2.val : ℂ) * f (A.act q.2.val (B₁.right (A.j y) (A.σ q.1))))
      (P.radicalMeasure dg dm)) ∧
    Continuous (A.constantTerm dg dm ω f) ∧
    ∃ Ω : Set Y₁, IsCompact Ω ∧
      ∀ y, A.constantTerm dg dm ω f y ≠ 0 → ∃ a, C₁.left (A.c a) y ∈ Ω

/-- Comparison with `SimultaneousTransfer.AuxiliaryLevi.constant`. Let `L` be compatible Levi
coordinates on central extensions `E` and `B` over a nonarchimedean local field, and let `S` be
stable data for `E`. Let `A` be an auxiliary chart over a twisted Levi chart `P` of the rational
points, with locally constant modulus and Haar measures `du`, `dk` satisfying the Iwasawa formula
for `dg` and `dm`, such that `P.parabolicChart` is the downstairs chart of `L`, and `π`, `j`,
`π_Y` and `σ` are the projection of `E`, the upstairs Levi inclusion of `L`, the projection of `B`
and the radical identification of `L`. Then the auxiliary constant term with `ω = 1` of a test in
`E.testSpace S.χ` is `L.constant S`. -/
def AuxiliaryComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (H J M N : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine M.X.left] [IsAffine N.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType N.X.hom]
    (θ : H ≅ H) (φ : J ≅ J) (σ : M ≅ M) (ψ : N ≅ N)
    (E : Auxiliary θ φ) (B : Auxiliary σ ψ) (L : AuxiliaryLevi E B) (S : Stable E)
    {Z : Type u} [CommGroup Z] (P : LeviChart (rationalTwist θ) (rationalTwist σ))
    (A : AuxiliaryChart P (rationalTwist φ) (rationalTwist ψ) Z)
    (h : IsLocallyConstant P.modulus)
    (du : Measure P.U) [du.IsHaarMeasure] (dk : Measure P.K) [dk.IsHaarMeasure],
    P.parabolicChart h du dk = L.down.chart →
    (∀ g, A.π g = E.project g) → A.j = L.up.chart.j → (∀ y, A.πY y = B.project y) →
    (∀ (u : P.U) (hu : u.val ∈ L.down.chart.U), A.σ u = (L.radical ⟨u.val, hu⟩).val) →
    ∀ (dg : Measure (rationalPoints H)) [dg.IsHaarMeasure] (dm : Measure (rationalPoints M))
      [dm.IsHaarMeasure], P.IsIwasawaMeasure dg dm (du.prod dk) →
    ∀ (f : E.testSpace S.χ) (y : rationalPoints N),
      A.constantTerm dg dm 1 f.val y = L.constant S f y

/-- The statements on the auxiliary constant term, together. -/
def AuxiliaryStatement : Prop :=
  AuxiliaryCentralStatement.{u, v, w, z} ∧ AuxiliaryCompactStatement.{u, v, w, z} ∧
    AuxiliaryComparisonStatement.{u}

end Langlands.TraceFormula.Local.ConstantTerm
