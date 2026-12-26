import Langlands.TraceFormula.Local.ArthurWeighted
import Langlands.Endoscopy.Weighted.WeightHull

/-! # The weight of a family of chamber heights

The hull volume `v_M(g)` of `ArthurHeights` is the value at `λ = 0` of the
`(G, M)`-family `v_P(λ, g) = e^{-λ(H_P(g))}` (Arthur; Mœglin–Waldspurger II.1.2,
first case). -/

noncomputable section

set_option autoImplicit false

open Classical
open scoped CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry MeasureTheory

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.Weighted GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u w

/-- For heights `A` of all chambers and `g ∈ G(F)`, write `H(S)` for `H_S(g)` as a
vector of `a` when `S` is a chamber of `a`, and `0` otherwise. Then
`λ ↦ e^{-λ(H(S))}` is a `(G, M)`-family, and its value at `λ = 0` is the volume,
for the Lebesgue measure of the relative space, of the convex hull of the negated
heights `-H_S(g)` of all chambers. -/
def ArthurWeightStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}
    (A : ArthurHeights θ τ R a) (g : rationalPoints G),
    let H : Finset E → a := fun S =>
      if h : S ∈ parabolics R a then Submodule.inclusion inf_le_left (A.height ⟨S, h⟩ g)
      else 0
    IsFamily R a (heightFamily a H) ∧
      twistedWeight R a H = (arthurWeight volume (fun S => -A.height S g) : ℂ)

end Langlands.TraceFormula.Local
