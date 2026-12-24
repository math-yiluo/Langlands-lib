import Langlands.Stabilization.Spectral.SharpGlobal

/-! # Global support of a projected trace -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical RestrictedProduct

namespace Langlands.Stabilization.Spectral

open Global GroupScheme

universe w z

namespace Sharp

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G}

/-- Action on the space of invariant tests and a trace invariant under
rational sharp points. The scalar action of the original group uses the
inverse of the given character, as in the local projection. -/
structure TraceAction (A : GlobalAction D) (M : Type z) [AddCommGroup M] [Module ℂ M] where
  act : A.H →* Module.End ℂ M
  commute : ∀ x y f, act x (act y f) = act y (act x f)
  scalar : ∀ g f, act (A.fromG g) f = ((D.omega g : ℂ)⁻¹) • f
  trace : M →ₗ[ℂ] ℂ
  invariant : ∀ d f, trace (act (A.diagonal d) f) = trace f
  continuous : ∀ u f, @Continuous _ _ (A.topology u) _ (fun a => trace (act (A.single u a) f))

abbrev Characters (D : AdelicTwist F G) (V : Finset (Place F)) :=
  ∀ u : V, Extension (D.localTwist u) (Sharp.omega D u)

variable {A : GlobalAction D} {M : Type z} [AddCommGroup M] [Module ℂ M]
  {V : Finset (Place F)}

/-- The local eigenconditions and invariance under the outside compact. -/
def TraceAction.Projected (T : TraceAction A M) (ξ : Characters D V) (f : M) : Prop :=
  (∀ k, A.Away V k → T.act k f = f) ∧
  ∀ u : V, ∀ a, T.act (A.single u a) f = ((ξ u).val a : ℂ)⁻¹ • f

def GlobalAction.Extends (χ : A.C V) (ξ : Characters D V) : Prop :=
  ∀ u : V, A.component χ u = (ξ u).val

end Sharp

open Sharp

/-- MW X.6.3 at a set of places satisfying (1). A nonzero trace on a
projected test determines the global character and all its translated traces. -/
def SharpSupportStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {A : GlobalAction.{w} D}
    {M : Type z} [AddCommGroup M] [Module ℂ M] (T : TraceAction A M)
    {V : Finset (Place F)} (ξ : Characters D V) (f : M),
    A.Large V → T.Projected ξ f →
    (T.trace f ≠ 0 → (∃! χ : A.C V, GlobalAction.Extends χ ξ) ∧
      ∀ χ : A.C V, GlobalAction.Extends χ ξ →
        ∀ x, T.trace (T.act x f) = (χ.val x : ℂ)⁻¹ * T.trace f) ∧
    ((¬ ∃ χ : A.C V, GlobalAction.Extends χ ξ) → T.trace f = 0)

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.SharpSupportStatement
