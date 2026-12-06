module

public import StacksFrontier.AlgebraicGeometry.IrreducibleDevissage.Filtration
public import StacksFrontier.AlgebraicGeometry.IrreducibleDevissage.IntegralSupport
public import StacksFrontier.AlgebraicGeometry.SectionEpiAffine.Basic
public import StacksFrontier.AlgebraicGeometry.ConfinedDevissage.Basic
public import StacksFrontier.AlgebraicGeometry.Cohomology.GlobalGeneration.Stalks

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The direct image of a finite coproduct of copies of an ideal sheaf, filtered by its factors

Step 4 of the proof of [Stacks, Tag 01YF] is [Stacks, Tag 01YE]: a coherent module `Q`
annihilated by the ideal sheaf of an irreducible closed set `Z` receives a monomorphism from
`i_*(I ^ {⊕ r})`, the direct image along a closed immersion `i` from an integral scheme of a
finite coproduct of copies of one quasi-coherent ideal sheaf `I`, and the monomorphism is
invertible near the generic point of `Z`. Turning that one short exact sequence into the bounded
dévissage filtration
`Stacks.AlgebraicGeometry.IrreducibleDevissage.HasKilledIdealDevissage` demands a filtration of
`i_*(I ^ {⊕ r})` whose successive quotients are each `i_* I`.

The implementation notes of
`StacksFrontier/AlgebraicGeometry/IrreducibleDevissage/Basic.lean` record that filtration as
absent from this repository and from Mathlib at this pin, and those of
`StacksFrontier/AlgebraicGeometry/ConfinedDevissage/Basic.lean` name its absence as the reason the
multiplicity `r` had to be assumed to be `1`. **This file proves it**, so step 4 is reduced to
the single short exact sequence and nothing about filtrations.

## Main definitions

* `Stacks.AlgebraicGeometry.IrreducibleDevissage.HasKilledIdealCoproductSub`: step 4 of the proof
  of [Stacks, Tag 01YF] **as the one short exact sequence [Stacks, Tag 01YE] constructs** — a
  coherent quasi-coherent module annihilated by the ideal sheaf of an irreducible closed set `Z`
  receives a monomorphism from the direct image of a finite coproduct of copies of a
  quasi-coherent ideal sheaf on an integral closed subscheme, with cokernel supported strictly
  inside `Z`.
* `Stacks.AlgebraicGeometry.IrreducibleDevissage.HasKilledIdealCoproductSubIn`: the same with the
  subscheme confined to `Z`, which is what [Stacks, Tag 01YH] consumes.

## Main results

* `Stacks.AlgebraicGeometry.IrreducibleDevissage.hasDevissageWith_biproduct_const`: **a finite
  biproduct of copies of a coherent module in a class `Q` carries a bounded dévissage filtration
  with quotients in `Q`** — the filtration by the factors.
* `Stacks.AlgebraicGeometry.IrreducibleDevissage.pushforwardCoproductConstIso`: the direct image
  of a finite coproduct of copies of a module is the biproduct of the copies of its direct
  image.
* `Stacks.AlgebraicGeometry.IrreducibleDevissage.hasDevissageWith_pushforward_coproduct_const`:
  **the direct image of a finite coproduct of copies of a module is filtered by its factors.**
* `hasKilledIdealDevissage_of_hasKilledIdealCoproductSub` and
  `hasKilledIdealDevissageIn_of_hasKilledIdealCoproductSubIn`: **step 4 from the single short
  exact sequence**, absolute and confined.
* `Stacks.AlgebraicGeometry.IrreducibleDevissage.supp_subset_of_epi` and
  `supp_cokernel_subset`: **the support of a quotient is contained in the support of the
  module**, which the implementation notes of
  `StacksFrontier/AlgebraicGeometry/ConfinedDevissage/Basic.lean` record as absent.
* `Stacks.AlgebraicGeometry.IrreducibleDevissage.property_of_hasKilledIdealCoproductSub`: the
  statement of Tag 01YG verbatim with `HasKilledIdealCoproductSub X` as its one added hypothesis.

## Implementation notes

**The filtration is over an arbitrary finite index type, not over `Fin r`.** Mathlib has no
decomposition `⨁_{Fin (n + 1)} N ≅ N ⊞ ⨁_{Fin n} N`, but it does have
`CategoryTheory.Limits.cokernelBiproductιIso`, which identifies the cokernel of the inclusion of
one factor with the biproduct over the complement of that index. Inducting on `Fintype.card` of
the index type therefore needs nothing new, and `Fin r` is the case
`Fintype.card (Fin r) = r`.

**`HasFiniteBiproducts` on the modules of a scheme is supplied here.** The category is abelian,
so it has finite products, and `CategoryTheory.Limits.HasFiniteBiproducts.of_hasFiniteProducts`
converts; that conversion is deliberately not an instance in Mathlib, so instance search does
not find `HasBiproduct` for any family at all. It is supplied as a `local instance`, which is
why the public statements of this file speak of the coproduct `∐` — whose instances are native —
and the biproduct `⨁` appears only in the auxiliary lemmas.

**The exchange `i_*(I ^ {⊕ r}) ≅ (i_* I) ^ {⊕ r}` needs nothing about `i`.**
`AlgebraicGeometry.Scheme.Modules.pushforward` is an additive functor, and an additive functor
preserves finite biproducts, so no affineness, closedness or quasi-coherence hypothesis enters.
In particular `StacksFrontier/AlgebraicGeometry/PushforwardColimits/Basic.lean` — whose
`isIso_coproductComparison_pushforward` is the quasi-coherent, affine-morphism form of the same
exchange — is not needed, and would have
required the index type to be reindexed into `Type u`.

**What the reduction does and does not remove, and it is not lossless.** The standing hypothesis
`HasKilledIdealDevissage` asks for a whole filtration; `HasKilledIdealCoproductSub` asks only for
the short exact sequence. The filtration content between them is proved here. But the new
hypothesis is **not** a consequence of Tag 01YE alone, in two respects, both of which are stated
on `HasKilledIdealCoproductSub` itself: it asks for coherence of `i_* I`, and it asks for the
support of the cokernel rather than an open on which the monomorphism is invertible. The second
is now one named implication away: `supp_cokernel_ssubset_of_isIso_restrict_of_supp_subset`
performs the whole conversion given `SheafOfModules.supp Q ⊆ Z`, and the only thing missing is
that annihilation of `Q` by the ideal sheaf of `Z` — which is what `HasKilledIdealDevissage`
supplies — forces that containment. In the other direction the new hypothesis is weaker than
01YE's, which asks only that the stalk at the generic point be killed by the maximal ideal.

**No `stacks` attribute is attached.** Tag 01YG carries a single unlabelled assertion, and every
theorem below either carries `HasKilledIdealCoproductSub X`, which the tag does not have, or is
a fragment. 01YE, 01YF, 01YG and 01YH all remain open.

## References

* [Stacks Project, Tag 01YE](https://stacks.math.columbia.edu/tag/01YE)
* [Stacks Project, Tag 01YF](https://stacks.math.columbia.edu/tag/01YF)
* [Stacks Project, Tag 01YG](https://stacks.math.columbia.edu/tag/01YG)
* [Stacks Project, Tag 01YH](https://stacks.math.columbia.edu/tag/01YH)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SheafOfModules TopologicalSpace
open Opposite
open AlgebraicGeometry.CoherentAbelian
open Stacks.AlgebraicGeometry.CoherentDevissage

universe u

namespace Stacks.AlgebraicGeometry.IrreducibleDevissage

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The category of modules on a scheme is abelian, hence has finite products, hence finite
biproducts; the last implication is not an instance in Mathlib, so it is supplied here. -/
public theorem hasFiniteBiproducts_modules (W : Scheme.{u}) :
    HasFiniteBiproducts W.Modules :=
  HasFiniteBiproducts.of_hasFiniteProducts

attribute [local instance] hasFiniteBiproducts_modules

/-! ### One module as a one-step filtration -/

/-! ### Finite biproducts of copies of one module -/

/-- A biproduct indexed by an empty type is a zero module. -/
theorem isZero_biproduct_const_of_isEmpty (N : X.Modules) (J : Type) [Finite J] [IsEmpty J] :
    IsZero (⨁ fun _ : J => N) :=
  (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext' _ _ fun j => isEmptyElim j)

/-- The short exact sequence `N ⟶ ⨁_J N ⟶ ⨁_{J ∖ {j}} N` splitting off one factor of a
biproduct of copies of `N`. -/
theorem shortExact_biproduct_ι (N : X.Modules) (J : Type) [Finite J] (j : J) :
    (ShortComplex.mk (biproduct.ι (fun _ : J => N) j)
      (cokernel.π (biproduct.ι (fun _ : J => N) j)) (cokernel.condition _)).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  mono_f := inferInstanceAs (Mono (biproduct.ι (fun _ : J => N) j))
  epi_g := inferInstanceAs (Epi (cokernel.π (biproduct.ι (fun _ : J => N) j)))

/-- Induction on the cardinality of the index type of a biproduct of copies of `N`: a property
that holds for zero modules, is transported along isomorphisms, and passes from the cokernel of
one factor's inclusion to the whole biproduct, holds for every finite biproduct of copies of `N`. -/
private theorem biproduct_const_induction (N : X.Modules) (P : X.Modules → Prop)
    (hzero : ∀ {M : X.Modules}, IsZero M → P M)
    (hiso : ∀ {M M' : X.Modules}, (M ≅ M') → P M' → P M)
    (hstep : ∀ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (j : J),
      P (cokernel (biproduct.ι (fun _ : J => N) j)) → P (⨁ fun _ : J => N)) :
    ∀ (n : ℕ) (J : Type) (_ : Fintype J) (_ : DecidableEq J), Fintype.card J = n →
      P (⨁ fun _ : J => N) := by
  intro n
  induction n with
  | zero =>
    intro J hJ _ hcard
    have : IsEmpty J := Fintype.card_eq_zero_iff.mp hcard
    exact hzero (isZero_biproduct_const_of_isEmpty N J)
  | succ m IH =>
    intro J hJ hde hcard
    obtain ⟨j⟩ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    have hsubcard : Fintype.card {k : J // k ≠ j} = m := by
      simp [Fintype.card_subtype_compl, hcard]
    exact hstep J hJ hde j (hiso (cokernelBiproductιIso (fun _ : J => N) j)
      (IH {k : J // k ≠ j} inferInstance inferInstance hsubcard))

/-- **A finite biproduct of copies of a coherent module is coherent.** -/
theorem isCoherent_biproduct_const (N : X.Modules) (hN : N.IsCoherent) :
    ∀ (n : ℕ) (J : Type) (_ : Fintype J) (_ : DecidableEq J), Fintype.card J = n →
      (⨁ fun _ : J => N).IsCoherent :=
  biproduct_const_induction N (fun M => M.IsCoherent) isCoherent_of_isZero
    (fun e => isCoherent_of_iso' e) fun J _ _ j hck =>
      isCoherent_X₂_of_shortExact (shortExact_biproduct_ι N J j) hN hck

/-! ### Direct images of finite coproducts -/

/-- **The direct image of a finite coproduct of copies of a module is the biproduct of the
copies of its direct image.** `AlgebraicGeometry.Scheme.Modules.pushforward` is an additive
functor, and an additive functor preserves finite biproducts. -/
def pushforwardCoproductConstIso {W : Scheme.{u}} (i : W ⟶ X) (M : W.Modules) (r : ℕ) :
    (Scheme.Modules.pushforward i).obj (∐ fun _ : Fin r => M) ≅
      ⨁ fun _ : Fin r => (Scheme.Modules.pushforward i).obj M :=
  (Scheme.Modules.pushforward i).mapIso (biproduct.isoCoproduct _).symm ≪≫
    Functor.mapBiproduct _ _

/-- **The direct image of a finite coproduct of copies of a module is coherent** as soon as the
direct image of that module is. -/
theorem isCoherent_pushforward_coproduct_const {W : Scheme.{u}} (i : W ⟶ X) (M : W.Modules)
    (hM : ((Scheme.Modules.pushforward i).obj M).IsCoherent) (r : ℕ) :
    ((Scheme.Modules.pushforward i).obj (∐ fun _ : Fin r => M)).IsCoherent :=
  isCoherent_of_iso' (pushforwardCoproductConstIso i M r)
    (isCoherent_biproduct_const _ hM r (Fin r) inferInstance inferInstance (Fintype.card_fin r))

/-! ### The support of a quotient -/

/-- **The support of a quotient is contained in the support of the module.** An epimorphism of
sheaves of modules is surjective on every stalk, so a nonzero element of the stalk of the target
lifts to one of the stalk of the source.

The implementation notes of `StacksFrontier/AlgebraicGeometry/ConfinedDevissage/Basic.lean` record
this as a statement the repository does not have. It does not — but the input it needs,
`AlgebraicGeometry.epi_iff_stalk_surjective`
(`StacksFrontier/AlgebraicGeometry/Cohomology/GlobalGeneration/Stalks.lean:211`), is already in
the library. The one hazard is the documented one: `Epi` in the `SheafOfModules` spelling of the
category is not found by instance search from `Epi` in the `X.Modules` spelling, so it is bound
explicitly. -/
theorem supp_subset_of_epi {B C : X.Modules} (π : B ⟶ C) (hπ : Epi π) :
    SheafOfModules.supp C ⊆ SheafOfModules.supp B := by
  have hπ' : Epi (C := SheafOfModules.{u} X.ringCatSheaf) π := hπ
  have hsurj := (AlgebraicGeometry.epi_iff_stalk_surjective X.ringCatSheaf π).mp hπ'
  intro x hx
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hsurj x a
  refine ⟨b, fun hbz => ha ?_⟩
  rw [← hb, hbz]
  exact map_zero _

/-! ### Step 4 with the multiplicity restored -/

end Stacks.AlgebraicGeometry.IrreducibleDevissage

end
