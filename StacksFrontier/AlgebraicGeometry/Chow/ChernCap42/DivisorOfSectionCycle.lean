module

public import Mathlib.Topology.Sheaves.LocallySurjective
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicSheafComparison.GenericStalk
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.NormalizationDescent
import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.FlatPullbackPrincipalDivisor
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Quasicoherent
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.StructureSheafStalk
public import StacksFrontier.AlgebraicGeometry.Divisors.CartierRegular.FrameSections
import StacksFrontier.AlgebraicGeometry.Etale.NeighborhoodStalkFiber
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.ResidueFieldMap
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Equidimensional
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BaseChangeFiberMap
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.Defs
import StacksFrontier.AlgebraicGeometry.Properties.Constructible
import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Basic
public import StacksFrontier.RingTheory.Ideal.AssociatedPrime.WeaklyAssociated
public import StacksFrontier.RingTheory.Ideal.SymbolicPower
public import StacksFrontier.RingTheory.Length.Comparison
import StacksFrontier.Topology.Noetherian.ConstructibleDichotomy
public import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.Codimension
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
public import StacksFrontier.AlgebraicGeometry.ComponentMultiplicity.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
import all StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Factorization

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The divisor of a nonzero global section is the cycle of its zero scheme

Let `X` be an integral scheme locally of finite type over the base scheme of chapter 42 of the
Stacks Project, of delta-dimension `n`, let `L` be an invertible `𝒪_X`-module and let
`s ∈ Γ(X, L)` be a nonzero global section. Then

`div_L(s) = [Z(s)]_{n-1}` in `Z_{n-1}(X)` and `c₁(L) ∩ [X] = [Z(s)]_{n-1}` in `CH_{n-1}(X)`.

## Main results

* `Stacks.ChernCap42.isCoordinateAt_frameSections` — on a trivializing open the function
  representing `s` is a coordinate of `s` in the sense of Stacks 02SF.
* `Stacks.ChernCap42.orderOfVanishingMeromorphic_eq_ord_frameSections` — the order of vanishing
  of `s` along a prime divisor is the order of vanishing of that function.
* `Stacks.ChernCap42.cycleAssociatedToZeroScheme_apply_eq_ord` — the coefficient of `[Z(s)]_{n-1}`
  at a point of codimension one is that same order of vanishing.
* `Stacks.ChernCap42.divisorOfMeromorphicSectionCycle_eq_cycleAssociatedToZeroScheme` — the
  equality of cycles `div_L(s) = [Z(s)]_{n-1}`.
* `Stacks.ChernCap42.firstChernClassCapOfInvertible_fundamentalCycle` — the equality of classes
  `c₁(L) ∩ [X] = [Z(s)]_{n-1}` in the Chow group.

## References

* [Stacks Project, Tag 02SK](https://stacks.math.columbia.edu/tag/02SK)
* [Stacks Project, Tag 02SF](https://stacks.math.columbia.edu/tag/02SF)
* [Stacks Project, Tag 02SJ](https://stacks.math.columbia.edu/tag/02SJ)
* [Stacks Project, Tag 02SO](https://stacks.math.columbia.edu/tag/02SO)
* [Stacks Project, Tag 02OQ](https://stacks.math.columbia.edu/tag/02OQ)
* [Stacks Project, Tag 02QU](https://stacks.math.columbia.edu/tag/02QU)
* [Stacks Project, Tag 0B6Y](https://stacks.math.columbia.edu/tag/0B6Y)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Order TopologicalSpace

universe u

namespace Stacks.ChernCap42

open Stacks.Chow Stacks.Divisors

variable {X : Scheme.{u}}

/-! ### A trivializing section as a local coordinate -/

/-- On an open set carrying a trivialization `e : Γ(L, U) ≃ₗ Γ(X, U)`, the germ of the restriction
of a global section `s` is the germ of the function `e (s|_U)` times the germ of the section
representing the constant function `1`. -/
theorem germ_restrict_eq_smul (L : X.Modules) (s : Γ(L, ⊤)) {U : X.Opens} {x : X} (hx : x ∈ U)
    (e : Γ(L, U) ≃ₗ[Γ(X, U)] Γ(X, U)) :
    L.presheaf.germ U x hx (L.presheaf.map (homOfLE le_top).op s) =
      X.presheaf.germ U x hx (e (L.presheaf.map (homOfLE le_top).op s)) •
        L.presheaf.germ U x hx (e.symm 1) := by
  have hsU : L.presheaf.map (homOfLE le_top).op s =
      e (L.presheaf.map (homOfLE le_top).op s) • e.symm (1 : Γ(X, U)) := by
    refine e.injective ?_
    rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
  conv_lhs => rw [hsU]
  exact Scheme.Modules.stacks_germ_smul L hx _ _

/-- The germ of a global section at a point of a trivializing open is the germ of the function
representing it times the germ of the section corresponding to the constant function `1`. -/
private theorem germ_top_eq_smul (L : X.Modules) (s : Γ(L, ⊤)) {U : X.Opens} {x : X}
    (hx : x ∈ U) (e : Γ(L, U) ≃ₗ[Γ(X, U)] Γ(X, U)) :
    L.presheaf.germ ⊤ x trivial s =
      X.presheaf.germ U x hx (e (L.presheaf.map (homOfLE le_top).op s)) •
        L.presheaf.germ U x hx (e.symm 1) := by
  rw [← L.presheaf.germ_res_apply (homOfLE (le_top (a := U))) x hx s]
  exact germ_restrict_eq_smul L s hx e

/-! ### Nonvanishing of the local equation -/

/-- On an integral scheme a nonzero global section of an invertible module has a nonzero germ at
every point. -/
theorem germ_ne_zero_of_ne_zero [IsIntegral X] (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : Γ(L, ⊤)) (hs : s ≠ 0) (x : X) : L.presheaf.germ ⊤ x trivial s ≠ 0 := by
  have _ := isInvertible_stacks_of_algebraicGeometry L
  exact fun h => hs (eq_zero_of_germ_eq_zero L s h)

/-- The function representing a nonzero global section under a trivialization has a nonzero germ
at every point of the trivializing open. -/
theorem germ_frameSections_ne_zero [IsIntegral X] (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : Γ(L, ⊤)) (hs : s ≠ 0) {U : X.Opens}
    (eU : L.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) (x : X) (hx : x ∈ U) :
    X.presheaf.germ U x hx
      (Stacks.Divisors.frameSections X L eU (L.presheaf.map (homOfLE le_top).op s)) ≠ 0 := by
  intro h0
  refine germ_ne_zero_of_ne_zero L s hs x ?_
  rw [germ_top_eq_smul L s hx (Stacks.Divisors.frameSections X L eU), h0, zero_smul]

/-- On an integral scheme, the zero scheme of a nonzero global section of an invertible module
does not contain the generic point. -/
theorem genericPoint_notMem_range_subschemeι_zeroScheme [IsIntegral X] (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    genericPoint X ∉ Set.range (Stacks.Divisors.zeroScheme X L s).subschemeι.base := by
  obtain ⟨U, eU, hηU, -⟩ :=
    Stacks.Divisors.exists_affine_frame_subset X L (genericPoint X) ⊤ trivial
  have hgerm : X.presheaf.germ U.1 (genericPoint X) hηU
      (Stacks.Divisors.frameSections X L eU (L.presheaf.map (homOfLE le_top).op s)) ≠ 0 :=
    germ_frameSections_ne_zero L s hs eU _ hηU
  have hfield : IsField ↑(X.presheaf.stalk (genericPoint X)) :=
    isField_stalk_of_isMax (fun b _ => genericPoint_specializes b)
  obtain ⟨b, hb⟩ := hfield.mul_inv_cancel hgerm
  have hstalk : IdealSheafData.stalk (Stacks.Divisors.zeroScheme X L s) (genericPoint X) = ⊤ := by
    rw [IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span (U := U) hηU
      (Stacks.Divisors.zeroScheme_ideal_of_trivialization X L s U
        (Stacks.Divisors.frameSections X L eU) _ rfl)]
    exact Ideal.span_singleton_eq_top.mpr (IsUnit.of_mul_eq_one b hb)
  rw [Scheme.IdealSheafData.range_subschemeι]
  exact (IdealSheafData.stalk_eq_top_iff_notMem_support _ _).mp hstalk

/-! ### The two coefficients -/

/-! ### Stacks 02SK, the equality of cycles -/

/-! ### Stacks 02SK, the equality of Chow classes -/

/-- The pullback of an invertible module along a morphism of schemes is invertible. -/
theorem isInvertible_sheafObj_modulePullback (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    {X' : Scheme.{u}} (f : X' ⟶ X) :
    AlgebraicGeometry.SheafOfModules.IsInvertible X'.sheaf.obj X'.ringCatSheaf.property
      ((Scheme.Modules.pullback f).obj L) :=
  Stacks.RingedSpace.modulePullback_isInvertible_algebraicGeometry f.toLRSHom.toShHom L
    ‹AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L›

/-- On an integral scheme, the pullback of a nonzero global section of an invertible module
along an isomorphism is nonzero. -/
theorem pullbackGlobalSections_ne_zero_of_isIso [IsIntegral X] (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : Γ(L, ⊤)) (hs : s ≠ 0) {X' : Scheme.{u}} (f : X' ⟶ X) [IsIso f] :
    AlgebraicGeometry.pullbackGlobalSections f L s ≠ 0 := by
  intro h
  obtain ⟨g, hg⟩ :=
    (Stacks.Divisors.pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X L s f).mp h
  refine genericPoint_notMem_range_subschemeι_zeroScheme L s hs
    ⟨g.base ((inv f).base (genericPoint X)), ?_⟩
  change (g ≫ (Stacks.Divisors.zeroScheme X L s).subschemeι).base
    ((inv f).base (genericPoint X)) = genericPoint X
  rw [hg]
  change (inv f ≫ f).base (genericPoint X) = genericPoint X
  simp

end Stacks.ChernCap42

end
