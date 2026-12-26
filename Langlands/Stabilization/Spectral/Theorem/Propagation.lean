import Langlands.Stabilization.Spectral.SharpRemoval
import Langlands.Stabilization.Ordinary.Spectral.OrbitalComparison

/-! # Propagation to the kernel of elliptic restriction in MW X.8.1 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral.Theorem

open Langlands.Global GroupScheme TraceFormula.TwistedDiscrete AdelicTwist.Stability Sharp
open Langlands.Stabilization.Ordinary.Spectral

universe v w v' w' u t z

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G} {ram : Finset (FinitePlace F)}
  {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}
  {A : GlobalAction.{t} D} {M : Type z} [AddCommGroup M] [Module ℂ M]
  {T : TraceAction A M} {B : TensorSystem T (places ram)}

/-- Data on one proper parabolic component at fixed central parameter.
`g` inserts the varying local test in a fixed pure tensor. The orbital
integrals have densities on the locally compact parameter group and each
individual global character is a finite sum of evaluations. -/
structure ProperSlice {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (S : AdelicSpectrum.{v,w} D K ram I) (g : Y → D.Test) (allowed : Set Y)
    (U : Submodule ℂ Y) where
  types : TestTypes (K.full D)
  contains : ∀ y : U, types.Contains (K.full D).subtype (g y).val
  P : Type
  [group : Group P]
  [topology : TopologicalSpace P]
  [measurable : MeasurableSpace P]
  [topGroup : IsTopologicalGroup P]
  [locallyCompact : LocallyCompactSpace P]
  [connected : PreconnectedSpace P]
  [borel : BorelSpace P]
  haarMeasure : Measure P
  [haar : haarMeasure.IsHaarMeasure]
  [regular : haarMeasure.InnerRegular]
  X : Type
  e : P → X
  φ : U → X → ℂ
  m : ℕ
  orbital : Fin m → U →ₗ[ℂ] ℂ
  density : Fin m → P → ℂ
  transform : ∀ j, FourierDensity haarMeasure e φ (orbital j) (density j)
  detect : ∀ y : U, (∀ j, orbital j y = 0) → (y : Y) ∈ allowed
  n : I → ℕ
  point : ∀ i, Fin (n i) → X
  weight : ∀ i, Fin (n i) → ℂ
  discrete : ∀ i (y : U), (S.rep i).character (g y) = ∑ k, weight i k * φ y (point i k)
  W : Type
  [weyl : Group W]
  [finite : Fintype W]
  [action : MulAction W X]
  χ : X → ℂ
  algebra : Subalgebra ℂ (X → ℂ)
  affine : Torus.AffineCharacters W χ e
  regularChar : ∀ w : W, (fun x => χ (w • x)) ∈ algebra
  regularInv : ∀ w : W, (fun x => (χ (w • x))⁻¹) ∈ algebra
  multiplier : ∀ y, ∀ p ∈ algebra, (∀ (w : W) x, p (w • x) = p x) → ∃ y', φ y' = φ y * p

attribute [instance] ProperSlice.group ProperSlice.topology ProperSlice.measurable
  ProperSlice.topGroup ProperSlice.locallyCompact ProperSlice.connected ProperSlice.borel
  ProperSlice.haar ProperSlice.regular ProperSlice.weyl ProperSlice.finite ProperSlice.action

/-- With all but one factor fixed, the local classes to which the comparison
is to propagate are spanned by proper slices. -/
def ProperCover (R : DiscreteTests K B) (S : AdelicSpectrum.{v,w} D K ram I)
    (V : Finset (FinitePlace F)) (hr : ram ⊆ V)
    (allowed W : ∀ p : FinitePlace F, Set (A.Factor (.inr p))) : Prop :=
  ∀ p ∉ V, ∀ (hp : (Sum.inr p : Place F) ∈ places (insert p V))
    (f : A.Factors (places (insert p V))),
    let g := fun y : A.Factor (.inr p) => R.lift (insert p V) (hr.trans (Finset.subset_insert p V))
      (Function.update f ⟨.inr p, hp⟩ y)
    W p ⊆ (sSup {U | Nonempty (ProperSlice S g (allowed p) U)} : Submodule ℂ (A.Factor (.inr p)))

/-- The X.3.4 argument in X.8.1, under the proper slice expansions. -/
def PropagationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] {D : AdelicTwist F G}
    {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} {A : GlobalAction.{t} D}
    {M : Type z} [AddCommGroup M] [Module ℂ M] {T : TraceAction A M}
    {B : TensorSystem T (places ram)} {E : AdelicEndoscopicFamily.{v,w,v',w',u} S}
    {ν : CanonicalInfinitesimalCharacter F G D.smooth} (_ : Family B E ν)
    (R : DiscreteTests K B) (N : AdelicSpectralNorms D) (d : I → ℂ),
    S.IsSemiFinite N d → E.Inputs N → (∀ g, T.trace (R.classOf g) = S.traceAt d ν g) →
    ∀ {V : Finset (FinitePlace F)} (hr : ram ⊆ V), A.Large (places V) →
    ∀ allowed W, ProperCover R S V hr allowed W → RestrictedAt A S d E.coefficients ν V allowed →
      RestrictedAt A S d E.coefficients ν V W

end Langlands.Stabilization.Spectral.Theorem

#check Langlands.Stabilization.Spectral.Theorem.PropagationStatement
#check Langlands.Stabilization.Spectral.Theorem.ProperCover
