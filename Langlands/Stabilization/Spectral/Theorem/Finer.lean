import Langlands.Stabilization.Spectral.SharpQuotient
import Langlands.Stabilization.Spectral.SharpFamily
import Langlands.Stabilization.Spectral.AdelicSpectralIdentity

/-! # The finer spectral decomposition of MW X.8.2 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical RestrictedProduct

namespace Langlands.Stabilization.Spectral.Theorem

open Langlands.Global GroupScheme TraceFormula.TwistedDiscrete AdelicTwist.Stability Sharp

universe v w v' w' u t z

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G} {ram : Finset (FinitePlace F)}
  {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}
  {A : GlobalAction.{t} D} {M : Type z} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  {T : TraceAction A M} {B : TensorSystem T (places ram)}
  {V : Finset (FinitePlace F)}

/-- Include the displayed sharp group by the identity outside the level. -/
def atLevel (A : GlobalAction D) {U : Finset (Place F)} (x : Displayed D U) : A.H :=
  ⟨fun u => if h : u ∈ U then x ⟨u, h⟩ else 1, by
    filter_upwards [U.eventually_cofinite_notMem] with u hu
    simp [hu]⟩

/-- The stable source traces grouped by the two transferred labels,
without the coefficient of the datum. -/
def stableValue (E : AdelicEndoscopicFamily.{v,w,v',w',u} S)
    (ν : CanonicalInfinitesimalCharacter F G D.smooth) (c : K.Character V)
    (g : E.Matches V) (j : E.J) : ℂ :=
  ∑' p, (E.source j).restrictValues ν c (E.sourceTrace g j) p

/-- Realization of the action on tests and of the individual stable
distributions through local transfer. All comparisons are unprojected. -/
structure PairTransfer (R : DiscreteTests K B) (E : AdelicEndoscopicFamily.{v,w,v',w',u} S)
    (ν : CanonicalInfinitesimalCharacter F G D.smooth) (c : K.Character V) where
  move : Displayed D (places V) → D.Test → D.Test
  unit : ∀ x f, IsUnitOff K.L V f.val → IsUnitOff K.L V (move x f).val
  action : ∀ x f, IsUnitOff K.L V f.val →
    R.classOf (move x f) = T.act (atLevel A x) (R.classOf f)
  dense : ∀ f : D.Test, IsUnitOff K.L V f.val →
    R.classOf f ∈ closure (Submodule.span ℂ (Set.range (B.tensor (places V))) : Set M)
  continuous : ∀ x : Displayed D (places V), Continuous (T.act (atLevel A x))
  data : ∀ j : E.J, EndoscopicCharacter B (places (ram ∪ E.r j))
  form : E.J → M →L[ℂ] ℂ
  factors : ∀ j, (data j).FactorsThrough (form j).toLinearMap
  comparison : ∀ f : D.Test, IsUnitOff K.L V f.val → ∀ g, E.MatchesTest V f g →
    ∀ j ∈ E.E V, form j (R.classOf f) = stableValue E ν c g j

namespace PairTransfer

variable {R : DiscreteTests K B} {E : AdelicEndoscopicFamily.{v,w,v',w',u} S}
  {ν : CanonicalInfinitesimalCharacter F G D.smooth} {c : K.Character V}
  (W : PairTransfer R E ν c)

/-- The translate with its character multiplier, before averaging. -/
def translate (P : AdelicDiscreteModel D) (ξ : A.C (places V)) (f : D.Test)
    (x : Displayed D (places V)) : ℂ :=
  (A.evalAt ξ x : ℂ) * P.value K V ν c (W.move x f) 0

/-- Project the discrete trace using the further quotient by the diagonal. -/
def projected (P : AdelicDiscreteModel D) (ξ : A.C (places V)) (f : D.Test)
    (s : A.Lifts (places V)) : ℂ :=
  A.mean (places V) fun h => W.translate P ξ f (s.val h)

/-- Average over `H` as printed on p. 1244, reading `G(F_V)` by its image. -/
def printed (P : AdelicDiscreteModel D) (ξ : A.C (places V)) (f : D.Test)
    (s : A.PrintedLifts (places V)) : ℂ :=
  A.printedMean (places V) fun q => W.translate P ξ f (s.val q)

/-- The condition on the right is equality on the full adelic group. -/
def selected (ξ : A.C (places V)) (g : E.Matches V) : ℂ :=
  ∑ j ∈ (E.E V).filter (fun j => (W.data j).character.val = ξ.val),
    E.weight j * stableValue E ν c g j

end PairTransfer

/-- MW X.8.2 from the trace identity of X.8.1 at the two labels. -/
def FinerStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] {D : AdelicTwist F G}
    {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} {A : GlobalAction.{t} D}
    {M : Type z} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
    {T : TraceAction A M} {B : TensorSystem T (places ram)} {R : DiscreteTests K B}
    {E : AdelicEndoscopicFamily.{v,w,v',w',u} S} {V : Finset (FinitePlace F)}
    {ν : CanonicalInfinitesimalCharacter F G D.smooth} {c : K.Character V}
    (W : PairTransfer R E ν c) (P : AdelicDiscreteModel D) (N : AdelicSpectralNorms D),
    E.Inputs N → E.TraceIdentity P → ram ⊆ V → A.Large (places V) →
    ∀ (ξ : A.C (places V)) (f : D.Test), IsUnitOff K.L V f.val →
    Nonempty (A.Lifts (places V)) ∧ (∃ g, E.MatchesTest V f g) ∧
    (∀ x y, A.classOf (places V) x = A.classOf (places V) y →
      W.translate P ξ f x = W.translate P ξ f y) ∧
    (∀ x, A.classOf (places V) x = 1 →
      P.value K V ν c (W.move x f) 0 = (A.evalAt ξ x : ℂ)⁻¹ * P.value K V ν c f 0) ∧
    Nonempty (A.PrintedLifts (places V)) ∧
    (∀ s g, E.MatchesTest V f g → W.projected P ξ f s = W.selected ξ g) ∧
    ∀ s g, E.MatchesTest V f g → W.printed P ξ f s = W.selected ξ g

end Langlands.Stabilization.Spectral.Theorem

#check Langlands.Stabilization.Spectral.Theorem.PairTransfer
#check Langlands.Stabilization.Spectral.Theorem.FinerStatement
