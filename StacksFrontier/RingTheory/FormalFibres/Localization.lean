module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties
public import StacksFrontier.RingTheory.GRing.Criteria
public import StacksFrontier.RingTheory.GeometricallyRegular.Defs
public import StacksFrontier.RingTheory.Regular.RegularRingHom
public import StacksFrontier.RingTheory.RegularRing.Defs
public import StacksFrontier.RingTheory.Rig.AdicCompletionMap

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

/-!
# Formal fibre properties and localization

Let `P` be a property of ring maps. If `P` ascends through regular maps and descends through
faithfully flat maps, a Noetherian ring is a `P`-ring if and only if the formal fibres of its
localizations at maximal ideals have `P`. If `P` is local on the target and descends in towers
whose second map is faithfully flat, then for a Noetherian `P`-ring `A` every fibre of the map
from `A` to any adic completion of `A` has `P`.

## Main definitions

* `RegularAscent`: the property `P` ascends through regular maps.
* `FaithfullyFlatDescent`: the property `P` descends through faithfully flat maps.

## Main results

* `isPRing_iff_formalFibersHave_localization_maximal`: the formal-fibre property can be checked
  at the localizations at maximal ideals.
* `fibersHaveProperty_adicCompletion_of_isPRing`: every fibre of the map to an adic completion
  of a `P`-ring has property `P`.

## References

* [Stacks Project, Tag 0BIU](https://stacks.math.columbia.edu/tag/0BIU)
* [Stacks Project, Tag 0BK9](https://stacks.math.columbia.edu/tag/0BK9)
-/

/-! ### Checking formal-fibre properties at maximal ideals -/

section

section

universe u v w

end

section

open IsLocalRing
open scoped TensorProduct

universe u v w x

namespace Stacks.FormalFibres

/-- A property of ring maps transports along a commuting square of ring isomorphisms: if `P`
holds of `f : A →+* B` and the isomorphisms `e : A ≃+* C`, `E : B ≃+* D` carry `f` to
`g : C →+* D`, then `P` holds of `g`. The universes of the two maps are independent of one
another. -/
public lemma holds_of_equiv
    (P : RingMapProperty.{max u v w, max u v w x})
    {A B : Type u} {C D : Type v}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : C →+* D) (e : A ≃+* C) (E : B ≃+* D)
    (h : E.toRingHom.comp f = g.comp e.toRingHom)
    (hf : P.Holds.{u, u, max v w, x} f) : P.Holds.{v, v, max u w, x} g := by
  let e' : ULift.{max u v w} C ≃+* ULift.{max u v w} A :=
    ULift.ringEquiv.trans (e.symm.trans ULift.ringEquiv.symm)
  let E' : ULift.{max u v w x} B ≃+* ULift.{max u v w x} D :=
    ULift.ringEquiv.trans (E.trans ULift.ringEquiv.symm)
  have hh := P.respectsIso.2 _ e' (P.respectsIso.1 _ E' hf)
  have heq : (E'.toRingHom.comp (RingHom.ulift.{max u v w, max u v w x} f)).comp
      e'.toRingHom = RingHom.ulift.{max u v w, max u v w x} g := by
    apply RingHom.ext
    intro c
    apply ULift.ext
    exact (congrArg (fun t : A →+* D => t (e.symm c.down)) h).trans
      (by simp)
  change P (RingHom.ulift.{max u v w, max u v w x} g)
  rw [← heq]
  exact hh

/-- The formal fibres of a local ring `A` have `P` exactly when `P` holds of the map from the
residue field at each prime `q` of `A` into the fibre at `q` of the adic completion of `A` at
its maximal ideal. -/
public lemma formalFibersHaveAt_iff
    (P : RingMapProperty.{max u v, max u v w})
    (A : Type u) [CommRing A] [IsLocalRing A] :
    FormalFibersHaveAt.{u, v, w} P A ↔
      ∀ q : PrimeSpectrum A,
        P.Holds.{u, u, v, w} (algebraMap q.asIdeal.ResidueField
          (q.asIdeal.Fiber (AdicCompletion (maximalIdeal A) A))) := by
  constructor <;> intro h q <;>
    exact holds_of_equiv.{u, u, v, w} P _ _ (RingEquiv.refl _)
      (Algebra.TensorProduct.comm A _ _).toRingEquiv (by ext a; rfl) (h q)

/-- The isomorphism of adic completions at the maximal ideals induced by an isomorphism of local
rings. -/
public noncomputable def completionRingEquiv {A B : Type*}
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) :
    AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B := by
  letI : IsLocalHom e.toRingHom := isLocalHom_of_leftInverse e.symm e.left_inv
  letI : IsLocalHom e.symm.toRingHom := isLocalHom_of_leftInverse e e.right_inv
  exact RingEquiv.ofRingHom
    (adicCompletionMap e.toRingHom _ _ (map_maximalIdeal_le e.toRingHom))
    (adicCompletionMap e.symm.toRingHom _ _
      (map_maximalIdeal_le e.symm.toRingHom))
    (by
      rw [Rig.adicCompletionMap_comp _ _ _ _ _ _ _ (by simp)]
      simpa using Rig.adicCompletionMap_id (maximalIdeal B) _)
    (by
      rw [Rig.adicCompletionMap_comp _ _ _ _ _ _ _ (by simp)]
      simpa using Rig.adicCompletionMap_id (maximalIdeal A) _)

/-- `completionRingEquiv e` is compatible with the maps from the uncompleted rings. -/
public lemma completionRingEquiv_algebraMap {A B : Type*}
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) (a : A) :
    completionRingEquiv e (algebraMap A _ a) = algebraMap B _ (e a) := by
  let : IsLocalHom e.toRingHom := isLocalHom_of_leftInverse e.symm e.left_inv
  exact congrArg (fun f : A →+* AdicCompletion (maximalIdeal B) B => f a)
    (adicCompletionMap_comp_algebraMap e.toRingHom _ _ (map_maximalIdeal_le e.toRingHom))

/-- Having `P` formal fibres transports along an isomorphism of local rings. -/
public lemma formalFibersHaveAt_of_ringEquiv
    (P : RingMapProperty.{max u v w, max u v w x})
    {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B)
    (h : FormalFibersHaveAt.{u, max v w, x} P A) :
    FormalFibersHaveAt.{v, max u w, x} P B := by
  rw [formalFibersHaveAt_iff] at h ⊢
  intro q
  let p : PrimeSpectrum A := ⟨q.asIdeal.comap e.toRingHom, inferInstance⟩
  obtain ⟨E, hE⟩ := exists_fiber_ringEquiv e (completionRingEquiv e)
    (completionRingEquiv_algebraMap e) q.asIdeal
  exact holds_of_equiv.{u, v, w, x} P _ _ (Ideal.residueFieldRingEquiv p.asIdeal q.asIdeal e rfl) E
    (RingHom.ext hE) (h p)

end Stacks.FormalFibres

end

section

universe u v w

end

end

/-! ### Fibres of adic completions -/

section

section

universe u

end

section

open IsLocalRing
open scoped TensorProduct

universe u

/-- The projection of the image of `a : A` in the `I`-adic completion to `A ⧸ I` is its class. -/
private theorem evalOneₐ_algebraMap {A : Type u} [CommRing A] (I : Ideal A) (a : A) :
    AdicCompletion.evalOneₐ I (algebraMap A (AdicCompletion I A) a) = Ideal.Quotient.mk I a :=
  rfl

/-- The kernel of the projection of the `I`-adic completion to `A ⧸ I` lies in any ideal `q`
containing the image of `I`. -/
private theorem ker_evalOneₐ_le_of_map_le {A : Type u} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) (q : Ideal (AdicCompletion I A)) (h : I.map (algebraMap A _) ≤ q) :
    RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom ≤ q := by
  rw [AdicCompletion.ker_evalOneₐ_eq_map I I.fg_of_isNoetherianRing]
  exact h

namespace Stacks.FormalFibres

/-- A maximal ideal `q` of the `I`-adic completion of a Noetherian ring `A` contracts to a
maximal ideal `p` of `A` containing `I`, and `q` is recovered as the image of `p`. -/
public theorem completion_maximal_bridge
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    (q : Ideal (AdicCompletion I A)) [q.IsMaximal] :
    let p := q.under A
    p.IsMaximal ∧ I ≤ p ∧
      p.map (algebraMap A (AdicCompletion I A)) = q := by
  dsimp only
  let p := q.under A
  have hcomplete := AdicCompletion.isAdicComplete_self I I.fg_of_isNoetherianRing
  have hIq : I.map (algebraMap A (AdicCompletion I A)) ≤ q :=
    (IsAdicComplete.le_jacobson_bot _).trans (by
      simpa [Ideal.jacobson_bot] using Ring.jacobson_le_of_isMaximal q)
  have hIp : I ≤ p := Ideal.map_le_iff_le_comap.mp hIq
  let ev := (AdicCompletion.evalOneₐ I).toRingHom
  let qbar := q.map ev
  have hqbar : qbar.IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le
      (AdicCompletion.evalOneₐ_surjective I) (ker_evalOneₐ_le_of_map_le I q hIq)
  have hq_comap : qbar.comap ev = q := by
    rw [Ideal.comap_map_of_surjective' ev (AdicCompletion.evalOneₐ_surjective I),
      sup_eq_left]
    exact ker_evalOneₐ_le_of_map_le I q hIq
  have hp_eq : p = qbar.comap (Ideal.Quotient.mk I) := by
    ext a
    change algebraMap A (AdicCompletion I A) a ∈ q ↔ Ideal.Quotient.mk I a ∈ qbar
    rw [← hq_comap]
    exact Iff.rfl
  have hp : p.IsMaximal := by
    rw [hp_eq]
    exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have hpmap : (p.map (algebraMap A (AdicCompletion I A))).IsMaximal :=
    AdicCompletion.isMaximal_map_of_le I p hIp I.fg_of_isNoetherianRing
  have hpmap_le : p.map (algebraMap A (AdicCompletion I A)) ≤ q :=
    Ideal.map_le_iff_le_comap.mpr le_rfl
  exact ⟨hp, hIp,
    hpmap.eq_of_le (show q ≠ ⊤ from (inferInstance : q.IsMaximal).ne_top) hpmap_le⟩

/-- Localizing a Noetherian ring and its `I`-adic completion at a maximal ideal `q` of the
completion and its contraction gives a flat local map which identifies the maximal ideals and
the residue fields. -/
public theorem localized_completion_bridge
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    (q : Ideal (AdicCompletion I A)) [q.IsMaximal] :
    let p := q.under A
    let R := Localization.AtPrime p
    let S := Localization.AtPrime q
    letI : Algebra R S := Localization.AtPrime.algebraOfLiesOver p q
    Module.Flat R S ∧
      Ideal.map (algebraMap R S) (maximalIdeal R) = maximalIdeal S ∧
      Function.Bijective (ResidueField.map (algebraMap R S)) := by
  dsimp only
  let p := q.under A
  have hp : p.IsMaximal := (Stacks.FormalFibres.completion_maximal_bridge I q).1
  let : p.IsPrime := hp.isPrime
  let R := Localization.AtPrime p
  let S := Localization.AtPrime q
  let : Algebra R S := Localization.AtPrime.algebraOfLiesOver p q
  have hflat : Module.Flat R S := inferInstance
  have hmax : Ideal.map (algebraMap R S) (maximalIdeal R) = maximalIdeal S := by
    calc
      Ideal.map (algebraMap R S) (maximalIdeal R) =
          p.map (algebraMap A S) := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
          ← IsScalarTower.algebraMap_eq]
      _ = q.map (algebraMap (AdicCompletion I A) S) := by
        rw [IsScalarTower.algebraMap_eq A (AdicCompletion I A) S,
          ← Ideal.map_map, (completion_maximal_bridge I q).2.2]
      _ = maximalIdeal S := Localization.AtPrime.map_eq_maximalIdeal
  refine ⟨hflat, hmax, ⟨RingHom.injective _, ?_⟩⟩
  have hker := ker_evalOneₐ_le_of_map_le I q
    ((Ideal.map_mono (completion_maximal_bridge I q).2.1).trans
      (completion_maximal_bridge I q).2.2.le)
  change Function.Surjective
    (Ideal.ResidueField.map p q (algebraMap A (AdicCompletion I A)) rfl)
  intro y
  obtain ⟨b, rfl⟩ := q.algebraMap_residueField_surjective y
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((AdicCompletion.evalOneₐ I) b)
  refine ⟨algebraMap A p.ResidueField a, ?_⟩
  rw [Ideal.ResidueField.map_algebraMap]
  have hmem : b - algebraMap A (AdicCompletion I A) a ∈ q := hker (by
    change (AdicCompletion.evalOneₐ I) (b - algebraMap A (AdicCompletion I A) a) = 0
    rw [map_sub, evalOneₐ_algebraMap, ha, sub_self])
  have hs := (Ideal.algebraMap_residueField_eq_zero).2 hmem
  rw [map_sub] at hs
  exact (sub_eq_zero.mp hs).symm

end Stacks.FormalFibres

end

section

universe u

end

end

end
