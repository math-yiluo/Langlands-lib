import Langlands.Stabilization.Spectral.SharpAuxiliary
import Langlands.Stabilization.Spectral.SharpFamily

/-! # Removing the auxiliary elliptic restriction at fixed infinitesimal character -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral

open Langlands.Global GroupScheme TraceFormula.TwistedDiscrete AdelicTwist.Stability

universe v w v' w' u t z

namespace Sharp

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G} {ram : Finset (FinitePlace F)}
  {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}
  {A : GlobalAction.{t} D} {M : Type z} [AddCommGroup M] [Module ℂ M]
  {T : TraceAction A M}

/-- Trace vectors of pure representatives with prescribed compact types. -/
def pureVectors (A : GlobalAction D) (S : AdelicSpectrum.{v,w} D K ram I)
    (V : Finset (FinitePlace F)) (C : TestTypes (K.full D)) : Set (I → ℂ) :=
  {x | ∃ (f : A.Factors (places V)) (g : D.Test), Represents K V f g ∧
    C.Contains (K.full D).subtype g.val ∧ x = fun i => (S.rep i).character g}

/-- Density tested by irreducible characters, with fixed compact types
throughout each approximation. -/
def PureDensity (A : GlobalAction D) (S : AdelicSpectrum.{v,w} D K ram I)
    (V : Finset (FinitePlace F)) : Prop :=
  ∀ g : D.Test, IsUnitOff K.L V g.val → ∃ C : TestTypes (K.full D),
    C.Contains (K.full D).subtype g.val ∧
      (fun i => (S.rep i).character g) ∈ closure (Submodule.span ℂ (pureVectors A S V C) : Set (I → ℂ))

/-- Auxiliary places with trivial character component and the local
elliptic presentations needed at those places. -/
def AuxiliaryPlaces (A : GlobalAction D) (K : AdelicLevels F G) (V : Finset (FinitePlace F))
    (W : ∀ p : FinitePlace F, Set (A.Factor (.inr p))) : Prop :=
  ∀ χ : A.C (places V), ∃ p ∉ V, A.component χ (.inr p) = 1 ∧ A.Auxiliary K p (W p)

/-- The fixed-character comparison on the specified local kernels, with
the other displayed factors arbitrary. -/
def RestrictedAt (A : GlobalAction D) (S : AdelicSpectrum.{v,w} D K ram I)
    (d b : I → ℂ) (ν : CanonicalInfinitesimalCharacter F G D.smooth)
    (V : Finset (FinitePlace F)) (W : ∀ p : FinitePlace F, Set (A.Factor (.inr p))) : Prop :=
  ∀ p ∉ V, ∀ (hp : (Sum.inr p : Place F) ∈ places (insert p V))
    (f : A.Factors (places (insert p V))), f ⟨.inr p, hp⟩ ∈ W p →
    ∀ g, Represents K (insert p V) f g → S.traceAt d ν g = S.traceAt b ν g

end Sharp

open Sharp

/-- MW X.8.1(4) from the comparison with one local elliptic condition. -/
def SharpRemovalStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] {D : AdelicTwist F G}
    {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} {A : GlobalAction.{t} D}
    {M : Type z} [AddCommGroup M] [Module ℂ M] {T : TraceAction A M}
    {B : TensorSystem T (places ram)} {E : AdelicEndoscopicFamily.{v,w,v',w',u} S}
    {ν : CanonicalInfinitesimalCharacter F G D.smooth} (H : Family B E ν)
    (R : DiscreteTests K B) (P : AdelicDiscreteModel D) (N : AdelicSpectralNorms D) (d : I → ℂ),
    P.Realizes K S N d → E.Inputs N → (∀ g, T.trace (R.classOf g) = S.traceAt d ν g) →
    ∀ {V : Finset (FinitePlace F)} (hr : ram ⊆ V), A.Large (places V) →
    ∀ W, AuxiliaryPlaces A K V W → RestrictedAt A S d E.coefficients ν V W →
    (∀ f : A.Factors (places V), R.disc P ν V hr f = H.value V f ∧
      ∀ g, Represents K V f g → S.traceAt d ν g = S.traceAt E.coefficients ν g) ∧
    (PureDensity A S V → ∀ g : D.Test, IsUnitOff K.L V g.val →
      S.traceAt d ν g = S.traceAt E.coefficients ν g)

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.SharpRemovalStatement
#check Langlands.Stabilization.Spectral.Sharp.PureDensity
#check Langlands.Stabilization.Spectral.Sharp.RestrictedAt
#check Langlands.Stabilization.Spectral.Sharp.AuxiliaryPlaces
