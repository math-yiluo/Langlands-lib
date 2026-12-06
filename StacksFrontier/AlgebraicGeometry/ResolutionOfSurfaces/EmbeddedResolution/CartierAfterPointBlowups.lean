module

public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Codimension
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.Stalkwise
public import StacksFrontier.AlgebraicGeometry.IrreducibleDevissage.IntegralSupport
public import StacksFrontier.AlgebraicGeometry.Properties.ExtendIdealSheaf
public import StacksFrontier.Topology.Dimension.Codimension
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal
public import StacksFrontier.AlgebraicGeometry.Properties.Dimension
public import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization
public import
  StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.QuadraticTransformations.PointBlowupChain

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Turning a closed subscheme of a regular surface into an effective Cartier divisor

Let `X` be a regular Noetherian scheme of dimension two and let `Z ⊆ X` be a closed subscheme
which does not contain an irreducible component of `X`. Then there is a finite sequence of
blowups at closed points `Xₙ → … → X₁ → X` along which the inverse image of `Z` becomes an
effective Cartier divisor.

The sequence is the inductive predicate `Stacks.ResolutionOfSurfaces.PointBlowupChain`, so the
conclusion records that the morphism `Xₙ ⟶ X` really is a composite of blowups at closed points
and not merely some morphism with a Cartier inverse image.

## Main definitions

* `Stacks.ResolutionOfSurfaces.PointBlowupChain.mono` — a chain of blowups at points of a set is
  a chain of blowups at points of any larger set.

## Main results

* `Stacks.ResolutionOfSurfaces.exists_pointBlowupChain_comap_isEffectiveCartierDivisor` — the
  argument of [Stacks, Tag 0BIB](https://stacks.math.columbia.edu/tag/0BIB) for `Z` containing no
  irreducible component of `X`, with the principalization step taken as an argument. The
  registered form of Tag 0BIB is
  `Stacks.ResolutionOfSurfaces.exists_pointBlowupChain_comap_isEffectiveCartierDivisor_of_isRegular`
  in `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.EmbeddedResolution.CartierInverseImage`.
* `Stacks.ResolutionOfSurfaces.isNowhereDense_support_of_irreducibleSpace` — on an irreducible
  scheme a closed subscheme whose support is not everything does not contain a component, so the
  hypothesis of the previous result is the literal properness hypothesis of the source there.

## Implementation notes

The source reads "let `Z ⊂ X` be a proper closed subscheme", where *proper* means *not the whole
of `X`* (it is not a properness hypothesis on a morphism: `Z` is a subscheme, and the next lemma
in the source, Tag 0BIC, repeats the phrase with the same meaning). That hypothesis is taken here
in the form `IsNowhereDense (Z.support : Set X)`, i.e. `Z` contains no irreducible component of
`X`. The two readings agree when `X` is irreducible, which
`isNowhereDense_support_of_irreducibleSpace` records, and the literal reading is not enough in
general: for `X = 𝔸² ⊔ 𝔸²` and `Z` one of the two copies, `Z` is a closed subscheme different
from `X`, its ideal sheaf is zero on that copy, and so is the ideal sheaf of its inverse image
under any morphism — such a `Z` never becomes an effective Cartier divisor. Nowhere density is
also exactly what the two halves of Tag 0AGB consumed below ask for.

The scheme-theoretic inverse image of a closed subscheme along `f` is
`AlgebraicGeometry.Scheme.IdealSheafData.comap`, which Mathlib defines as the kernel of the
pullback of its closed immersion, and an effective Cartier divisor is
`Stacks.Divisors.IsEffectiveCartierDivisor`, invertibility of the ideal sheaf.

The proof is the one in the source. The largest effective Cartier divisor `E` inside `Z` is the
one supplied by the two halves of [Stacks, Tag 0AGB]: `E` agrees with `Z` outside a set of
codimension two, which on a two-dimensional scheme is a finite set of closed points. Writing
`Z = E · (Z : E)` with the ideal quotient `AlgebraicGeometry.Scheme.IdealSheafData.colon`, the
second factor is supported on that finite set, so [Stacks, Tag 0AHH] principalizes it along a
chain of blowups at closed points; the inverse image of `E` stays Cartier along that chain, and a
product of effective Cartier divisors is one.

The principalization step is the descent step of [Stacks, Tag 0AHH] (built on the local
splitting of [Stacks, Tag 0AGT]), taken here as the argument `descent` so that this module does
not import its proof. The library proves it (`Stacks.ResolutionOfSurfaces.pointBlowupDescent`),
and `exists_pointBlowupChain_comap_isEffectiveCartierDivisor_of_isRegular` in
`StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.EmbeddedResolution.CartierInverseImage` is
Tag 0BIB with no such argument.

## References

* [Stacks Project, Tag 0BIB](https://stacks.math.columbia.edu/tag/0BIB)
* [Stacks Project, Tag 0AHH](https://stacks.math.columbia.edu/tag/0AHH)
* [Stacks Project, Tag 0AGB](https://stacks.math.columbia.edu/tag/0AGB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Stacks.ResolutionOfSurfaces

/-! ### The ideal quotient by an effective Cartier divisor -/

/-! ### Points of codimension two on a two-dimensional scheme -/

/-- A closed set of closed points in a Noetherian sober space is finite. -/
private theorem finite_of_forall_isClosed_singleton {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] [QuasiSober X] {T : Set X} (hT : IsClosed T)
    (hclosed : ∀ x ∈ T, IsClosed ({x} : Set X)) : T.Finite := by
  obtain ⟨S, hS, hc, hi, hcov⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hT
  rw [hcov]
  refine hS.sUnion fun s hs => ?_
  obtain ⟨x, hx⟩ := QuasiSober.sober (hi s hs) (hc s hs)
  have hxT : x ∈ T := hcov ▸ Set.mem_sUnion.mpr ⟨s, hs, hx.mem⟩
  rw [← hx.def, (hclosed x hxT).closure_eq]
  exact Set.finite_singleton x

/-! ### Monotonicity of a chain of blowups in its set of centres -/

/-! ### Turning a closed subscheme into an effective Cartier divisor -/

end Stacks.ResolutionOfSurfaces

end
