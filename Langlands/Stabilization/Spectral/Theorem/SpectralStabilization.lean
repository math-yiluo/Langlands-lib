import Langlands.Stabilization.Spectral.Theorem.OrbitalCoefficients
import Langlands.Stabilization.Spectral.Theorem.Propagation
import Langlands.Stabilization.Spectral.AdelicSpectralIdentity

/-! # The global spectral induction step of MW X.8.1 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral.Theorem

open Langlands.Global GroupScheme TraceFormula.TwistedDiscrete AdelicTwist.Stability Sharp Descent

universe v w v' w' u r t z

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G} {ram : Finset (FinitePlace F)}
  {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}

/-- The two trace expansions on the same tests. `regroup` is the geometric
reduction of VI.6.11 with the local geometric comparisons and VII.3.5.
The proper Levi comparison on the spectral side is kept separate. -/
structure Formula (E : AdelicEndoscopicFamily.{v,w,v',w',u} S) (d : I → ℂ) where
  geometry : ∀ V, ram ⊆ V → GeometricSide.{r} D K V
  intervals : E.Intervals
  expansion : ∀ V, ram ⊆ V → ∀ g : D.Test, IsUnitOff K.L V g.val →
    E.TraceExpansion false (S.trace d) V g
  support : ∀ V hr (g : D.Test), IsUnitOff K.L V g.val →
    (Function.support (fun O => (geometry V hr).term O g)).Finite
  regroup : ∀ V hr g hg, (expansion V hr g hg).difference = (geometry V hr).difference g

namespace Formula

variable {E : AdelicEndoscopicFamily.{v,w,v',w',u} S} {d : I → ℂ} (X : Formula.{v,w,v',w',u,r} E d)

/-- The local induction, weighted character transfer and the proper
spectral induction of X.3.5, X.4.9 and X.5.10. -/
structure Induction : Prop where
  geometric : X.intervals.GeometricInduction
  weighted : ∀ V hr g hg, (X.expansion V hr g hg).WeightedTransfer X.intervals
  spectral : ∀ V hr g hg, (X.expansion V hr g hg).proper.SpectralInduction

/-- Tests killing the orbital integrals remaining at some admissible level. -/
def orbitalTests : Set D.Test :=
  {g | ∃ V, ∃ hr : ram ⊆ V, IsUnitOff K.L V g.val ∧
    ∀ O ∈ (X.geometry V hr).exceptional, ∀ k, (X.geometry V hr).value O k g = 0}

/-- The joint kernel when the missing factor is displayed at `p`. -/
def allowed (A : GlobalAction.{t} D) (V : Finset (FinitePlace F)) (hr : ram ⊆ V)
    (p : FinitePlace F) : Set (A.Factor (.inr p)) :=
  (X.geometry (insert p V) (hr.trans (Finset.subset_insert p V))).kernel A p

/-- Pure products to which the restricted multiplier argument will apply. -/
def products (A : GlobalAction.{t} D) : Set D.Test :=
  {g | ∃ V, ∃ hr : ram ⊆ V, ∃ p ∉ V, ∃ hp : (Sum.inr p : Place F) ∈ places (insert p V),
    ∃ f : A.Factors (places (insert p V)), f ⟨.inr p, hp⟩ ∈ X.allowed A V hr p ∧
      Represents K (insert p V) f g}

/-- Realizations of the fixed infinitesimal character traces, and the
local harmonic analysis used to remove the restrictions. -/
structure AtCharacter (A : GlobalAction.{t} D) (ν : CanonicalInfinitesimalCharacter F G D.smooth) where
  M : Type z
  [add : AddCommGroup M]
  [module : Module ℂ M]
  action : TraceAction A M
  tensors : TensorSystem action (places ram)
  tests : DiscreteTests K tensors
  compares : ∀ g, action.trace (tests.classOf g) = S.traceAt d ν g
  family : Sharp.Family tensors E ν
  cover : ∀ V (hr : ram ⊆ V), A.Large (places V) →
    ∃ W, AuxiliaryPlaces A K V W ∧ ProperCover tests S V hr (X.allowed A V hr) W

/-- Exceptional case. The multiplier test set can be larger than the pure
products, so the archimedean factors can vary together. -/
structure ExceptionalInputs [IsAffineHom G.X.hom] (N : AdelicSpectralNorms D) where
  A : GlobalAction.{t} D
  large : ∃ V : Finset (FinitePlace F), A.Large (places V)
  tests : Set D.Test
  contains : X.products A ⊆ tests
  orbital : tests ⊆ X.orbitalTests
  peaks : S.AdmitsPeaks N tests
  density : ∀ V, ram ⊆ V → A.Large (places V) → PureDensity A S V
  atChar : ∀ ν, AtCharacter.{v,w,v',w',u,r,t,z} X A ν

/-- With no remaining classes, only the full multiplier argument is required. -/
def Separation [IsAffineHom G.X.hom] (N : AdelicSpectralNorms D) : Prop :=
  ((∀ V hr, (X.geometry V hr).exceptional = ∅) ∧ S.AdmitsPeaks N Set.univ) ∨
    Nonempty (ExceptionalInputs.{v,w,v',w',u,r,t,z} X N)

end Formula

/-- X.8.1(1) and (2), including trace identities at each pair of labels
and the vanishing used for X.8.5. -/
def SpectralStabilizationStatement : Prop :=
  TripletDescentStatement.{0,u,u,u,u} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] {D : AdelicTwist F G}
    {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} {E : AdelicEndoscopicFamily.{v,w,v',w',u} S}
    (P : AdelicDiscreteModel D) (N : AdelicSpectralNorms D) (d : I → ℂ)
    (X : Formula.{v,w,v',w',u,r} E d), P.Realizes K S N d → E.Inputs N → E.Exhausts false →
    X.Induction → Formula.Separation.{v,w,v',w',u,r,t,z} X N →
      S.trace d = E.distribution ∧ E.SpectralIdentity d ∧ E.TraceIdentity P ∧ d = E.coefficients ∧
      ∀ V hr g hg, (X.expansion V hr g hg).difference = 0 ∧ (X.geometry V hr).difference g = 0

end Langlands.Stabilization.Spectral.Theorem

#check Langlands.Stabilization.Spectral.Theorem.SpectralStabilizationStatement
#check Langlands.Stabilization.Spectral.Theorem.Formula.Separation
#check Langlands.Stabilization.Spectral.Theorem.Formula.Induction
#check Langlands.Stabilization.Spectral.Theorem.Formula.ExceptionalInputs
