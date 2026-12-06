module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.ULift
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.RingTheory.AdicCompletion.FiniteAlgebra
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Expand
public import StacksFrontier.RingTheory.AdicCompletion.Flat.DirectSumToPi
public import StacksFrontier.RingTheory.AdicCompletion.Flat.FlatCompletion
public import StacksFrontier.RingTheory.KrullDimension.IntegralExtension
public import StacksFrontier.RingTheory.Nagata.PthRoot
public import StacksFrontier.RingTheory.AdicCompletion.QuotEquivMapPow
public import StacksFrontier.RingTheory.AnalyticallyUnramified.Defs
public import StacksFrontier.RingTheory.CohenMacaulay.Defs
public import StacksFrontier.RingTheory.Depth.Defs.Defs
public import StacksFrontier.RingTheory.Depth.FlatLocalHom
public import StacksFrontier.RingTheory.DiscreteValuationRing.TFAE
public import StacksFrontier.RingTheory.Flat.AdicFiltration
public import StacksFrontier.RingTheory.Flat.NormalFibres
public import StacksFrontier.RingTheory.IntegrallyClosed.Defs
public import StacksFrontier.RingTheory.IntegrallyClosed.FaithfullyFlatDescent
public import StacksFrontier.RingTheory.Nagata.Defs
public import StacksFrontier.RingTheory.Nagata.MonogenicN1
public import StacksFrontier.RingTheory.AdicCompletion.SmulTopPow
public import StacksFrontier.RingTheory.AdicCompletion.EvalFactorPow
public import StacksFrontier.RingTheory.Flat.FibrewiseCriterion
public import StacksFrontier.RingTheory.Flat.TowerLTensor
public import StacksFrontier.RingTheory.AdicCompletion.CompletionMap

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section
open Stacks.Flatness.NilpotentFibreCriterion

/-!
# Permanence of local properties under adic completion

Stacks Project, Chapter 15 "More on Algebra". The tags treated here are

07NV, 07NW, 07NX, 07NY, 0AP1, 07NZ, 0FIZ, 0C23, 0C4G, 0AGX.

## Tag 07NV — Dimension of a completed local ring

The Krull dimension of a Noetherian local ring is unchanged by completion at its maximal ideal.

### Main definitions

No new definitions are introduced.

### Main results

* `ringKrullDim_adicCompletion_maximalIdeal`: completion at the maximal ideal preserves
  the Krull dimension of a Noetherian local ring.

### Implementation notes

The completion is represented by `AdicCompletion (IsLocalRing.maximalIdeal A) A`, Mathlib's
inverse-limit model of the adic completion.

### References

* [The Stacks Project, Tag 07NV](https://stacks.math.columbia.edu/tag/07NV)

## Tag 07NW — Depth of a completed local ring

The depth of a Noetherian local ring is unchanged by completion at its maximal ideal.

### Main definitions

No new definitions are introduced.

### Main results

* `depth_adicCompletion_maximalIdeal`: completion at the maximal ideal preserves the
  depth of a Noetherian local ring.

### Implementation notes

The completion is represented by `AdicCompletion (IsLocalRing.maximalIdeal A) A`, Mathlib's
inverse-limit model of the adic completion. Ring depth is expressed as `Module.depth` of the ring
over itself along its maximal ideal.

### References

* [The Stacks Project, Tag 07NW](https://stacks.math.columbia.edu/tag/07NW)

## Tag 07NX — Cohen–Macaulayness and completion of local rings

A Noetherian local ring is Cohen–Macaulay if and only if its completion at the maximal ideal is
Cohen–Macaulay.

### Main definitions

No new definitions are introduced.

### Main results

* `isMaximalCohenMacaulay_iff_adicCompletion_maximalIdeal`: completion at the maximal
  ideal preserves and reflects Cohen–Macaulayness of a Noetherian local ring.

### Implementation notes

The completion is represented by `AdicCompletion (IsLocalRing.maximalIdeal A) A`, Mathlib's
inverse-limit model of the adic completion. Cohen–Macaulayness of a local ring `A` is expressed as
`Module.IsMaximalCohenMacaulay A A`.

### References

* [The Stacks Project, Tag 07NX](https://stacks.math.columbia.edu/tag/07NX)

## Tag 07NY — Regularity and completion of local rings

A Noetherian local ring is regular if and only if its completion at the maximal ideal is regular.

### Main definitions

No new definitions are introduced.

### Main results

* `isRegularLocalRing_iff_adicCompletion_maximalIdeal`: completion at the maximal ideal
  preserves and reflects regularity of a Noetherian local ring.

### Implementation notes

The completion is represented by `AdicCompletion (IsLocalRing.maximalIdeal A) A`, Mathlib's
inverse-limit model of the adic completion. Regularity is expressed by `IsRegularLocalRing`.

### References

* [The Stacks Project, Tag 07NY](https://stacks.math.columbia.edu/tag/07NY)

## Tag 0AP1 — Discrete valuation rings and completion

A Noetherian local ring is a discrete valuation ring exactly when its completion at the maximal
ideal is a discrete valuation ring.

### Main definitions

No new definitions are introduced.

### Main results

* `isDiscreteValuationRing_iff_adicCompletion_maximalIdeal`: completion at the maximal
  ideal preserves and reflects the property of being a discrete valuation ring.

### Implementation notes

The completion is represented by `AdicCompletion (IsLocalRing.maximalIdeal A) A`. Since Mathlib's
predicate `IsDiscreteValuationRing` takes an `IsDomain` instance, the assertion that an arbitrary
commutative ring is a discrete valuation ring is expressed by existentially bundling that instance.

### References

* [The Stacks Project, Tag 0AP1](https://stacks.math.columbia.edu/tag/0AP1)

## Tag 07NZ — Reducedness and completion of a Noetherian local ring

For a Noetherian local ring, reducedness of the completion implies reducedness of the ring.
The converse fails in general, even for a local domain, but it holds when the ring is Nagata.

### Main definitions

No new definitions are introduced.

### Main results

* `reducedness_and_adicCompletion`: reducedness descends from completion, need not
  ascend to completion in general, and ascends precisely for reduced Nagata local rings.

### Implementation notes

Reducedness of the completion at the maximal ideal is expressed by
`IsAnalyticallyUnramified`. The counterexample is stated in its stronger source form as a
Noetherian local domain with nonreduced completion.

### References

* [Stacks Project, Tag 07NZ](https://stacks.math.columbia.edu/tag/07NZ)

## Tag 0FIZ — Normality from the completion of a local ring

Let `A` be a Noetherian local ring. If the completion of `A` at its maximal ideal is
normal, then `A` is normal.

### Main definitions

There are no new definitions.

### Main results

* `isNormalRing_of_isNormalRing_adicCompletion`: normality descends from the
  maximal-ideal-adic completion of a Noetherian local ring.

### Implementation notes

The completion `A^∧` is represented by
`AdicCompletion (IsLocalRing.maximalIdeal A) A`. Normality is the local definition
`IsNormalRing`, which applies to commutative rings that need not be domains.

### References

* [Stacks Project, Tag 0FIZ](https://stacks.math.columbia.edu/tag/0FIZ)

## Tag 0C23 — Normality of the completion of a local ring

Let `A` be a Noetherian local ring. If `A` is normal and every fibre of the canonical map
from `A` to its completion is normal, then the completion is normal.

### Main definitions

No new definitions are introduced.

### Main results

* `isNormalRing_adicCompletion_maximalIdeal`: the completion of a normal
  Noetherian local ring with normal formal fibres is normal.

### Implementation notes

The completion `A^∧` is represented by `AdicCompletion (IsLocalRing.maximalIdeal A) A`.
The assertion that the formal fibres of `A` are normal is written as normality of every
`Ideal.Fiber` of the canonical algebra map from `A` to this completion.

### References

* [Stacks Project, Tag 0C23]

## Tag 0C4G — Flatness and completion of local rings

A local homomorphism of Noetherian local rings is flat if and only if the induced homomorphism
between their completions at the maximal ideals is flat.

### Main definitions

* `adicCompletionMap` is the homomorphism on adic completions induced by a ring
  homomorphism carrying the ideal of the source into the ideal of the target.

### Main results

* `adicCompletionMap_flat_iff` characterizes flatness of a local homomorphism by
  flatness of its induced map on completions.

### Implementation notes

The induced map is defined from the compatible maps on all quotients by powers of the two ideals.
The theorem is stated for a ring homomorphism directly, so `RingHom.Flat` records flatness using
the algebra structure determined by that homomorphism.

### References

* [Stacks Project, Tag 0C4G](https://stacks.math.columbia.edu/tag/0C4G)

## Tag 0AGX — Completions along a flat local homomorphism

A flat local homomorphism that identifies the maximal ideals and residue fields induces an
isomorphism on completions.

### Main definitions

No new definitions are introduced.

### Main results

* `exists_adicCompletion_ringEquiv_of_flat` gives the isomorphism between the
  completions and records its compatibility with the original homomorphism.

### Implementation notes

The equality of residue fields in the source is expressed by bijectivity of the canonical map on
residue fields. The conclusion includes a ring equivalence commuting with the canonical maps from
the source ring, thereby specifying that it is the equivalence induced by the given homomorphism.
The proof only uses finite generation of the source maximal ideal, so that hypothesis replaces the
source's stronger Noetherian hypotheses.

### References

* [Stacks Project, Tag 0AGX](https://stacks.math.columbia.edu/tag/0AGX)

-/

/-! ### Stacks Tag 07NV -/

section

section

open IsLocalRing

/-- **Stacks 07NV.** A Noetherian local ring and its completion at the maximal ideal have the
same Krull dimension. -/
@[stacks 07NV]
public theorem ringKrullDim_adicCompletion_maximalIdeal {A : Type*} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] :
    ringKrullDim A = ringKrullDim (AdicCompletion (maximalIdeal A) A) := by
  let B := AdicCompletion (maximalIdeal A) A
  have hnoeth : IsNoetherianRing B := by infer_instance
  have hgd : Algebra.HasGoingDown A B := Algebra.HasGoingDown.of_flat
  have hlo : (maximalIdeal B).LiesOver (maximalIdeal A) :=
    ⟨(maximalIdeal_comap (algebraMap A B)).symm⟩
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (maximalIdeal A) (maximalIdeal B)
  have hm : maximalIdeal B = (maximalIdeal A).map (algebraMap A B) := by
    dsimp [B]
    exact AdicCompletion.maximalIdeal_eq_map
  have : Nontrivial (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    Ideal.Quotient.nontrivial_iff.mpr (hm ▸ (maximalIdeal.isMaximal B).ne_top)
  have hf : (maximalIdeal B).map
      (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B))) = ⊥ := by
    rw [hm]
    exact (Ideal.map_eq_bot_iff_le_ker _).mpr (by simp)
  have hdim : (maximalIdeal B).height = (maximalIdeal A).height := by
    rw [hf] at h
    simpa using h
  rw [← maximalIdeal_height_eq_ringKrullDim (R := A),
    ← maximalIdeal_height_eq_ringKrullDim (R := B)]
  exact_mod_cast hdim.symm

end

end

/-! ### Stacks Tag 07NW -/

section

section

open Ideal IsLocalRing

end

end

/-! ### Stacks Tag 07NX -/

section

section

end

end

/-! ### Stacks Tag 07NY -/

section

section

/-- **Stacks 07NY.** A Noetherian local ring is regular if and only if its completion at the
maximal ideal is regular. -/
@[stacks 07NY]
public theorem isRegularLocalRing_iff_adicCompletion_maximalIdeal {A : Type*} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] :
    IsRegularLocalRing A ↔
      IsRegularLocalRing (AdicCompletion (IsLocalRing.maximalIdeal A) A) := by
  rw [isRegularLocalRing_iff, isRegularLocalRing_iff,
    AdicCompletion.spanFinrank_maximalIdeal_eq,
    ← ringKrullDim_adicCompletion_maximalIdeal]

end

end

/-! ### Stacks Tag 0AP1 -/

section

section

/-- **Stacks 0AP1.** A Noetherian local ring is a discrete valuation ring if and only if its
completion at the maximal ideal is a discrete valuation ring. -/
@[stacks 0AP1]
public theorem isDiscreteValuationRing_iff_adicCompletion_maximalIdeal {A : Type*} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] :
    (∃ _ : IsDomain A, IsDiscreteValuationRing A) ↔
      ∃ _ : IsDomain (AdicCompletion (IsLocalRing.maximalIdeal A) A),
        IsDiscreteValuationRing (AdicCompletion (IsLocalRing.maximalIdeal A) A) := by
  let B := AdicCompletion (IsLocalRing.maximalIdeal A) A
  calc
    (∃ _ : IsDomain A, IsDiscreteValuationRing A) ↔
        IsRegularLocalRing A ∧ ringKrullDim A = 1 :=
      (isDiscreteValuationRing_tfae A).out 1 3
    _ ↔ IsRegularLocalRing B ∧ ringKrullDim B = 1 := by
      apply and_congr
      · exact isRegularLocalRing_iff_adicCompletion_maximalIdeal
      · rw [ringKrullDim_adicCompletion_maximalIdeal]
    _ ↔ (∃ _ : IsDomain B, IsDiscreteValuationRing B) :=
      (isDiscreteValuationRing_tfae B).out 3 1

end

end

/-! ### Stacks Tag 07NZ -/

section

section

universe u v

end

end

/-! ### Stacks Tag 0FIZ -/

section

section

universe u

end

end

/-! ### Stacks Tag 0C23 -/

section

section

universe u

end

end

/-! ### Stacks Tag 0C4G -/

section

section

@[expose] public section

universe u v

end

end

section

@[expose] public section

open TensorProduct

universe u v w

open AlgebraTensorModule

end

end

end

/-! ### Stacks Tag 0AGX -/

section

section

open CategoryTheory IsLocalRing AdicCompletion

universe u v

/-- **Stacks 0AGX.** A flat local homomorphism which identifies the maximal ideals and induces an
isomorphism of residue fields induces an isomorphism of adic completions. -/
@[stacks 0AGX]
public theorem exists_adicCompletion_ringEquiv_of_flat
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (hfg : (maximalIdeal A).FG)
    (hmax : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hres : Function.Bijective (ResidueField.map (algebraMap A B))) :
    ∃ e : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B,
      ∀ a : A,
        e (algebraMap A (AdicCompletion (maximalIdeal A) A) a) =
          algebraMap B (AdicCompletion (maximalIdeal B) B) (algebraMap A B a) := by
  have hfibB : Module.Finite A (ResidueField B) := by
    apply Module.Finite.of_surjective (Algebra.linearMap A _)
    intro y
    obtain ⟨x, hx⟩ := hres.surjective y
    obtain ⟨a, rfl⟩ := residue_surjective x
    refine ⟨a, ?_⟩
    change residue B (algebraMap A B a) = _
    simpa only [IsLocalRing.ResidueField.map_residue] using hx
  have hfib : Module.Finite A (B ⧸ (maximalIdeal A).map (algebraMap A B)) := by
    rw [hmax]
    exact hfibB
  let : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field (maximalIdeal A)
  let I := maximalIdeal A
  let : Module.Finite A (B ⧸ I.map (algebraMap A B)) := hfib
  obtain ⟨⟨eB⟩, hfinite⟩ :=
    AdicCompletion.nonempty_algEquiv_map_and_finite (R := A) (S := B) hfg
  have hflatquot : Module.Flat (A ⧸ I) (B ⧸ (I • (⊤ : Submodule A B))) := by
    dsimp [I]
    infer_instance
  have htor : Limits.IsZero
      (((Tor (ModuleCat.{max u v} (ULift.{v} A)) 1).obj
        (ModuleCat.of (ULift.{v} A) (ULift.{u} B))).obj
        (ModuleCat.of (ULift.{v} A) (ULift.{v} (A ⧸ I)))) := by
    let : Module.Flat (ULift.{v} A) (ULift.{u} B) := by
      rw [Module.Flat.ulift_left_iff, Module.Flat.ulift_right_iff]
      exact ‹Module.Flat A B›
    exact Tor_iso_Tor'.tor_flat_isZero (R := ULift.{v} A)
      (ModuleCat.of (ULift.{v} A) (ULift.{u} B))
      (ModuleCat.of (ULift.{v} A) (ULift.{v} (A ⧸ I))) 0
  obtain ⟨-, hflat⟩ := AdicCompletion.isNoetherianRing_and_flat_of_flat_quotient
    I hfg (by dsimp [I]; infer_instance) hflatquot htor
  let Rhat := AdicCompletion I A
  let C := AdicCompletion (I.map (algebraMap A B)) B
  let : Algebra Rhat C := (completionMap (B := B) I).toRingHom.toAlgebra
  let E : AdicCompletion I B ≃ₗ[Rhat] C :=
    { __ := adicCompletionLinearEquivMap I B
      map_smul' := by
        intro x y
        dsimp [Rhat, C]
        apply Subtype.ext
        funext n
        obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective
          (I ^ n • (⊤ : Submodule A A)) (x.val n)
        obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective
          (I ^ n • (⊤ : Submodule A B)) (y.val n)
        have hab : a • b = algebraMap A B a * b := Algebra.smul_def a b
        have hL : (x • y).val n = Submodule.Quotient.mk (algebraMap A B a * b) := by
          rw [AdicCompletion.smul_eval, ← ha, ← hb, ← hab]
          rfl
        change quotEquivMapPow I B n ((x • y).val n) =
          ((completionMap (B := B) I x) * adicCompletionLinearEquivMap I B y).val n
        rw [hL, quotEquivMapPow_mk, AdicCompletion.val_mul,
          val_completionMap I n x a ha.symm]
        change _ = _ * quotEquivMapPow I B n (y.val n)
        rw [← hb, quotEquivMapPow_mk]
        rfl }
  let : Module.Finite Rhat C := hfinite.equiv E
  let : Module.Flat Rhat C := Module.Flat.of_linearEquiv E.symm
  let : IsLocalRing Rhat := AdicCompletion.isLocalRing_of_fg hfg
  let : Module.Free Rhat C := Module.free_of_flat_of_isLocalRing
  have hfgB : (I.map (algebraMap A B)).FG := hfg.map _
  have hpC : (maximalIdeal Rhat).map (algebraMap Rhat C) =
      RingHom.ker (AdicCompletion.evalOneₐ (I.map (algebraMap A B))).toRingHom := by
    have hc : (algebraMap Rhat C).comp (algebraMap A Rhat) =
        (algebraMap B C).comp (algebraMap A B) := by
      apply RingHom.ext
      intro a
      exact completionMap_algebraMap (B := B) I a
    calc
      _ = (I.map (algebraMap A Rhat)).map (algebraMap Rhat C) := by
        rw [AdicCompletion.maximalIdeal_eq_map_of_fg hfg]
      _ = I.map ((algebraMap Rhat C).comp (algebraMap A Rhat)) :=
        Ideal.map_map (algebraMap A Rhat) (algebraMap Rhat C)
      _ = I.map ((algebraMap B C).comp (algebraMap A B)) := congrArg (I.map) hc
      _ = (I.map (algebraMap A B)).map (algebraMap B C) :=
        (Ideal.map_map (algebraMap A B) (algebraMap B C)).symm
      _ = _ := (AdicCompletion.ker_evalOneₐ_eq_map _ hfgB).symm
  have hpC_ne : (maximalIdeal Rhat).map (algebraMap Rhat C) ≠ ⊤ := by
    rw [hpC]
    have hIBne : I.map (algebraMap A B) ≠ ⊤ := by
      rw [hmax]
      exact (maximalIdeal.isMaximal B).ne_top
    let : Nontrivial (B ⧸ I.map (algebraMap A B)) :=
      Ideal.Quotient.nontrivial_iff.mpr hIBne
    exact RingHom.ker_ne_top _
  let : Field (Rhat ⧸ maximalIdeal Rhat) := Ideal.Quotient.field (maximalIdeal Rhat)
  have hquotbij : Function.Bijective
      (algebraMap (Rhat ⧸ maximalIdeal Rhat)
        (C ⧸ (maximalIdeal Rhat).map (algebraMap Rhat C))) := by
    constructor
    · let : Nontrivial (C ⧸ (maximalIdeal Rhat).map (algebraMap Rhat C)) :=
        Ideal.Quotient.nontrivial_iff.mpr hpC_ne
      exact RingHom.injective _
    · intro z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
        (AdicCompletion.evalOneₐ (I.map (algebraMap A B)) y)
      let qeq : (B ⧸ I.map (algebraMap A B)) ≃ₐ[B] ResidueField B :=
        Ideal.quotientEquivAlgOfEq B hmax
      let hb' : ResidueField B := qeq (Ideal.Quotient.mk _ b)
      obtain ⟨x, hx⟩ := hres.surjective hb'
      obtain ⟨a, rfl⟩ := residue_surjective x
      refine ⟨Ideal.Quotient.mk _ (algebraMap A Rhat a), ?_⟩
      apply Ideal.Quotient.eq.mpr
      rw [hpC, RingHom.mem_ker, map_sub]
      change AdicCompletion.evalOneₐ _
          (completionMap (B := B) I (algebraMap A Rhat a)) - _ = 0
      rw [completionMap_algebraMap]
      change AdicCompletion.evalOneₐ _ (algebraMap B C (algebraMap A B a)) -
        AdicCompletion.evalOneₐ _ y = 0
      dsimp only [C]
      rw [show AdicCompletion.evalOneₐ _
          (algebraMap B (AdicCompletion (I.map (algebraMap A B)) B) (algebraMap A B a)) =
          Ideal.Quotient.mk _ (algebraMap A B a) from by
            exact DFunLike.congr_fun
              (AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk (I.map (algebraMap A B)))
              (algebraMap A B a), ← hb, sub_eq_zero]
      apply (Ideal.quotientEquivAlgOfEq B hmax).injective
      change residue B (algebraMap A B a) = residue B b
      have hqeq : qeq (Ideal.Quotient.mk _ b) = residue B b := rfl
      simpa only [IsLocalRing.ResidueField.map_residue, hb', hqeq] using hx
  have hfinrank : Module.finrank Rhat C = 1 := by
    rw [← IsLocalRing.finrank_quotient_map]
    exact Module.finrank_of_bijective_algebraMap hquotbij
  have hbij : Function.Bijective (algebraMap Rhat C) :=
    Module.Free.bijective_algebraMap_of_finrank_eq_one hfinrank
  let eC : Rhat ≃+* C := RingEquiv.ofBijective (algebraMap Rhat C) hbij
  refine ⟨eC.trans eB.symm.toRingEquiv, fun a ↦ ?_⟩
  apply eB.injective
  change eB (eB.symm (eC (algebraMap A Rhat a))) =
    eB (algebraMap B (AdicCompletion (maximalIdeal B) B) (algebraMap A B a))
  rw [eB.apply_symm_apply, eB.commutes]
  exact completionMap_algebraMap (B := B) I a

end

end

end

@[expose] public section

universe u v

namespace Stacks.AdicCompletion

end Stacks.AdicCompletion

end
