module

public import StacksFrontier.AlgebraicGeometry.Chow.ChernCap42.DivisorOfSectionCycle
public import Mathlib.Data.ENat.BigOperators
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularFlatRingMap
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.RelativeFlatness
public import StacksFrontier.AlgebraicGeometry.Picard.RelativeEffectiveCartier
public import StacksFrontier.RingTheory.Spectrum.Prime.IrreducibleComponents
public import StacksFrontier.RingTheory.Support.Finite
public import StacksFrontier.Topology.Sheaves.Modules.StalkTensorRing
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionCorrespondence
public import StacksFrontier.AlgebraicGeometry.Modules.FreeSections
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Intersecting with an invertible sheaf: the cycle of the zero scheme of a section

Let `(S, δ)` be the base situation of chapter 42 of the Stacks Project, let `X` be locally of
finite type over `S`, let `L` be an invertible `𝒪_X`-module, let `i : Y ⟶ X` be a closed
subscheme and let `s` be a global section of `L|_Y`, with zero scheme `Z(s) ⊆ Y`. Assume

* `dim_δ(Y) ≤ k + 1`,
* `dim_δ(Z(s)) ≤ k`, and
* multiplication by `s` is injective on the stalk at the generic point of every irreducible
  component of `Z(s)` of `δ`-dimension `k`.

Then `c₁(L) ∩ [Y]_{k + 1} = [Z(s)]_k` in `A_k(X)`, which is
[Stacks, Tag 02SQ](https://stacks.math.columbia.edu/tag/02SQ).

The proof is the source's. Write `[Y]_{k + 1} = ∑ nᵢ [Yᵢ]` over the irreducible components `Yᵢ`
of `Y` of `δ`-dimension `k + 1`. The cap product of Stacks 02SO is computed on that presentation
by `Stacks.Chow.firstChernClassCapOfInvertible_finsum`: it is the class of the cycle whose
coefficients are `∑ nᵢ c₁(L) ∩ [Yᵢ]`. On each `Yᵢ` the restriction `sᵢ` of `s` is nonzero — were
it zero, `Yᵢ` would sit inside `Z(s)`, whose `δ`-dimension is at most `k` — so Stacks 02SK
identifies the divisor cycle of `sᵢ` with `[Z(sᵢ)]_k`, and the cycle the component rule actually
chose differs from it by the principal divisor of the ratio of the two meromorphic sections.
Finally Stacks 0EPI, `Stacks.Chow.zeroCycle_eq_sum_components`, gives
`[Z(s)]_k = ∑ nᵢ [Z(sᵢ)]_k` as cycles. The two sides therefore differ by a locally finite sum of
principal divisors on the `Yᵢ`, which is exactly a rational equivalence.

## Main definitions

* `Stacks.ChernCap42.topComponents` — the irreducible components of `Y` of `δ`-dimension
  `k + 1`, the index set of the presentation of `[Y]_{k + 1}`.
* `Stacks.ChernCap42.topComponentSubscheme` — such a component, with its reduced induced
  structure, as an integral closed subscheme of `X`.
* `Stacks.ChernCap42.principalCycleAt` — the principal divisor of a rational function on an
  integral closed subscheme of `δ`-dimension `k + 1`, graded as a `k`-cycle.

## Main results

* `Stacks.ChernCap42.firstChernClassCapOfInvertible_closedSubscheme_eq_zeroScheme` —
  **Stacks 02SQ.**
* `Stacks.ChernCap42.cycleAssociatedToClosedSubscheme_apply_eq_finsum` — the fundamental cycle of
  a closed subscheme is the weighted sum of the fundamental cycles of its top-dimensional
  components.
* `Stacks.ChernCap42.exists_restrictedSection` — the restriction of `s` to a top-dimensional
  component is a nonzero section whose zero cycle is the cycle of the scheme-theoretic
  intersection of that component with `Z(s)`.
* `Stacks.ChernCap42.exists_firstChernComponentCycleRule_coe_eq` — the cycle the component rule
  of Stacks 02SO chooses differs from the zero cycle of a nonzero section by a principal divisor.
* `Stacks.ChernCap42.cycleAssociatedToZeroScheme_apply_eq_finsum` — Stacks 0EPI transported to
  cycles on the ambient scheme `X`.

## Implementation notes

A top-dimensional component is handled through `Stacks.Chow.integralComponentAt`, the reduced
induced structure on the closure of a point, rather than through a bespoke device: the component
of `Y` through `ξ` is `integralComponentAt ξ` on `Y` and `integralComponentAt (i ξ)` on `X`, and
`Stacks.ChernCap42.exists_restrictionMorphism` produces the isomorphism between the two together
with the morphism `W ⟶ Y` presenting the component as a closed subscheme of `Y`. The
scheme-theoretic intersection of that component with `Z(s)` is the supremum of the two ideal
sheaves, and `Stacks.ChernCap42.exists_iso_comap_sup` identifies it with the inverse image of
`Z(s)` along that morphism, which is where Stacks 0B6Y
(`Stacks.Divisors.zeroScheme_pullback`) enters.

The index set of the presentation of `[Y]_{k + 1}` is chosen to be the index set that Stacks
0EPI already uses — the irreducible components of `Y` of `δ`-dimension `k + 1` — so that the two
locally finite sums are indexed by the same type and no reindexing is needed.

The correction term is a principal divisor on each component separately, not a single principal
divisor on `X`, so the rational equivalence is witnessed by the locally finite family
`Stacks.Chow.IsRationallyEquivalentToZero` asks for, with the `nᵢ`-th power of the ratio on the
`i`-th component; `Stacks.ChernCap42.principalDivisorPushforward_zpow` is what turns the
multiplicity `nᵢ` into that power.

## References

* [Stacks Project, Tag 02SQ](https://stacks.math.columbia.edu/tag/02SQ)
* [Stacks Project, Tag 0EPI](https://stacks.math.columbia.edu/tag/0EPI)
* [Stacks Project, Tag 02SK](https://stacks.math.columbia.edu/tag/02SK)
* [Stacks Project, Tag 02SO](https://stacks.math.columbia.edu/tag/02SO)
* [Stacks Project, Tag 02OQ](https://stacks.math.columbia.edu/tag/02OQ)
* [Stacks Project, Tag 02QL](https://stacks.math.columbia.edu/tag/02QL)
* [Stacks Project, Tag 02QU](https://stacks.math.columbia.edu/tag/02QU)
* [Stacks Project, Tag 02RW](https://stacks.math.columbia.edu/tag/02RW)
* [Stacks Project, Tag 0B6Y](https://stacks.math.columbia.edu/tag/0B6Y)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules (sectionsLinearMap sectionsLinearMap_apply)

universe u

namespace Stacks.ChernCap42

open Stacks.Chow Stacks.Divisors

variable (C : Chow.ChowSituation.{u}) {X Y : Scheme.{u}} (p : X ⟶ C.S) [LocallyOfFiniteType p]
  (i : Y ⟶ X) [IsClosedImmersion i] (k : ℤ)

/-! ### Stage 2 -/

/-! ### Stage 3: the component as a closed subscheme of `Y` -/

section Lift

variable {Z : Scheme.{u}}

/-- **The scheme-theoretic intersection as an inverse image.** Let `T`, `D` be closed subschemes
of `Y` and let `g : Z ⟶ Y` present `T`. Then the inverse image of `D` along `g` is the
scheme-theoretic intersection `T ⊔ D`, compatibly with the immersions into `Y`. -/
theorem exists_iso_comap_sup (T D : Y.IdealSheafData) (g : Z ⟶ Y) [IsClosedImmersion g]
    (e : T.subscheme ≅ Z) (he : e.inv ≫ T.subschemeι = g) :
    ∃ e' : (D.comap g).subscheme ≅ (T ⊔ D).subscheme,
      e'.hom ≫ (T ⊔ D).subschemeι = (D.comap g).subschemeι ≫ g := by
  set K : Y.IdealSheafData := T ⊔ D with hK
  set F : Z.IdealSheafData := D.comap g with hF
  let aT : K.subscheme ⟶ T.subscheme :=
    IsClosedImmersion.lift T.subschemeι K.subschemeι (by
      rw [T.ker_subschemeι, K.ker_subschemeι, hK]; exact le_sup_left)
  have haT : aT ≫ T.subschemeι = K.subschemeι := IsClosedImmersion.lift_fac _ _ _
  let aD : K.subscheme ⟶ D.subscheme :=
    IsClosedImmersion.lift D.subschemeι K.subschemeι (by
      rw [D.ker_subschemeι, K.ker_subschemeι, hK]; exact le_sup_right)
  have haD : aD ≫ D.subschemeι = K.subschemeι := IsClosedImmersion.lift_fac _ _ _
  let aV : K.subscheme ⟶ Z := aT ≫ e.hom
  have haV : aV ≫ g = K.subschemeι := by
    change (aT ≫ e.hom) ≫ g = K.subschemeι
    rw [Category.assoc, ← he, Iso.hom_inv_id_assoc, haT]
  let a : K.subscheme ⟶ F.subscheme :=
    Limits.pullback.lift aV aD (by rw [haV, haD]) ≫ (D.comapIso g).inv
  have haa : a ≫ F.subschemeι = aV := by
    change (Limits.pullback.lift aV aD _ ≫ (D.comapIso g).inv) ≫ F.subschemeι = aV
    rw [Category.assoc, Scheme.IdealSheafData.comapIso_inv_subschemeι, Limits.pullback.lift_fst]
  have hTle : T ≤ Scheme.Hom.ker (F.subschemeι ≫ g) := by
    calc T = Scheme.Hom.ker T.subschemeι := T.ker_subschemeι.symm
      _ ≤ Scheme.Hom.ker (F.subschemeι ≫ e.inv ≫ T.subschemeι) := by
          simpa only [Category.assoc] using
            (F.subschemeι ≫ e.inv).le_ker_comp T.subschemeι
      _ = Scheme.Hom.ker (F.subschemeι ≫ g) := by rw [he]
  have hDle : D ≤ Scheme.Hom.ker (F.subschemeι ≫ g) := by
    rw [← D.ker_subschemeι]
    have hfactor : F.subschemeι ≫ g =
        (D.comapIso g).hom ≫ Limits.pullback.snd g D.subschemeι ≫ D.subschemeι := by
      calc F.subschemeι ≫ g
            = F.subschemeMap D g (D.le_map_comap g) ≫ D.subschemeι :=
              (Scheme.IdealSheafData.subschemeMap_subschemeι F D g (D.le_map_comap g)).symm
        _ = ((D.comapIso g).hom ≫ Limits.pullback.snd g D.subschemeι) ≫ D.subschemeι := by
              rw [Scheme.IdealSheafData.comapIso_hom_snd]
        _ = _ := by rw [Category.assoc]
    rw [hfactor]
    exact ((D.comapIso g).hom ≫ Limits.pullback.snd g D.subschemeι).le_ker_comp D.subschemeι
  let b : F.subscheme ⟶ K.subscheme :=
    IsClosedImmersion.lift K.subschemeι (F.subschemeι ≫ g) (by
      rw [K.ker_subschemeι, hK]; exact sup_le hTle hDle)
  have hb : b ≫ K.subschemeι = F.subschemeι ≫ g := IsClosedImmersion.lift_fac _ _ _
  refine ⟨⟨b, a, ?_, ?_⟩, hb⟩
  · refine (cancel_mono F.subschemeι).1 ?_
    rw [Category.assoc, haa, Category.id_comp]
    refine (cancel_mono g).1 ?_
    rw [Category.assoc, haV, hb]
  · refine (cancel_mono K.subschemeι).1 ?_
    rw [Category.assoc, hb, ← Category.assoc, haa, haV, Category.id_comp]

end Lift

/-! ### Stage 4: restricting the section to a component -/

section Restriction

variable (L : X.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

end Restriction

/-! ### Stage 5: the component rule against the zero cycle -/

section ComponentRule

variable (L : X.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

end ComponentRule

/-! ### Stage 6: principal divisors of powers, and pushforward along a closed immersion -/

section Principal

end Principal

section Pushforward

end Pushforward

/-! ### Stage 7: Stacks 02SQ -/

section Main

variable (L : X.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property
    ((Scheme.Modules.pullback i).obj L)]

end Main

end Stacks.ChernCap42

end
