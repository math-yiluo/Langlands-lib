module

public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.TensorProduct.Maps
public import StacksFrontier.AlgebraicGeometry.Flatness.FinitelyPresented.FreeMapAtGenericFibre
public import StacksFrontier.RingTheory.Flat.DevissageFlatTfae
public import StacksFrontier.RingTheory.Flat.DevissageProjectiveStages
public import StacksFrontier.RingTheory.Flat.UniversallyInjectiveLocalize
public import StacksFrontier.RingTheory.Smooth.GeometricallyIrreducibleFibres
public import StacksFrontier.RingTheory.Flat.OpenFlatLocus

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# A free map at a generic fibre: spreading out, and the six equivalent conditions

Let `R → S` be a flat ring map of finite presentation with geometrically integral fibres, let
`q ⊆ S` be a prime lying over `r ⊆ R`, write `p = rS` for the generic point of the fibre over `r`,
and let `alpha : S^{⊕ n} → N` be a map from a finite free module to a finitely presented
`S`-module which becomes an isomorphism over the residue field of `p`. Flatness of `N_q` over `R`
is equivalent to five further conditions, among them the existence of an `f ∈ R`, `f ∉ r`, such
that `alpha_f` is universally injective.

## Main results

* `Module.flat_localizedModule_freeMap_tfae`: the equivalence of the six conditions, as a
  `List.TFAE`.
* `Module.universallyInjective_localizedMap_of_flat_localizedModule`: if `N_q` is flat over `R`
  then `alpha_r` is universally injective as a map of `R`-modules.
* `Module.exists_universallyInjective_and_flat_coker_of_flat_localizedModule`: if `N_q` is flat
  over `R` then `alpha_f` is universally injective for some `f ∉ r` and `Coker(alpha)_g` is flat
  over `R` for some `g ∉ q`. Its two halves are
  `Module.exists_universallyInjective_localizedModule_away_of_flat_localizedModule` and
  `Module.exists_flat_localizedModule_away_coker_of_flat_localizedModule`.
* `Module.flat_localizedModule_coker_of_flat_localizedModule`: if `N_q` is flat over `R` then so
  is `Coker(alpha)_q`.
* `Module.universallyInjective_localizedMap_and_flat_coker_of_exists_away`,
  `Module.injective_localizedMap_of_universallyInjective_localizedMap`,
  `Module.bijective_localizedMap_map_of_injective_localizedMap`,
  `Module.injective_localizedMap_atPrime_of_bijective_localizedMap_map` and
  `Module.flat_localizedModule_of_injective_localizedMap_of_flat_coker`: the implications
  (2) ⟹ (3), (3) ⟹ (4), (4) ⟹ (5), (5) ⟹ (6) and (6) ⟹ (1) between the conditions of
  `Module.flat_localizedModule_freeMap_tfae`.
* `Algebra.mem_nonZeroDivisors_localization_of_notMem_map`: an element of `S` outside `p = rS`
  becomes a nonzerodivisor in the localization of `S` at `r`.
* `AlgebraicGeometry.geometricallyIntegral_spec_of_isLocalization`: geometrically integral
  fibres are preserved by localizing the base.
* `Module.flat_localizedModule_away_of_forall_flat_localizedModule_atPrime`: flatness over the
  base away from an element, from flatness at every prime of the corresponding basic open.
* `IsLocalizedModule.comp_atPrime_of_isLocalization`: localizing at `T` and then at a prime of
  `S[T⁻¹]` is localizing at the contraction of that prime.
* `Module.injective_rTensor_localizedMap_atPrime_of_under`: universal injectivity over `R` of
  the localization at a prime of `R` passes to the localization at a prime of `S` above it.
* `Module.universallyInjective_localizedModule_away_of_forall_primes`: universal injectivity of
  the localizations at all primes over a basic open `D(f)` gives universal injectivity of the
  localization away from `f`.
* `PrimeSpectrum.exists_notMem_forall_exists_mem_comap_of_isOpen`: for `R → S` flat of finite
  presentation, the image of an open subset of `Spec S` contains a basic open around each of its
  points.
* `LinearMap.bijective_rTensor_residueField_of_bijective_localizedMap`: a map whose localization
  at a prime is bijective stays bijective after base change to the residue field there.
* `Ideal.isPrime_map_of_geometricallyIntegral`: the extension `rS` of a prime `r` is prime, for a
  flat algebra with geometrically integral fibres.

## Implementation notes

Universal injectivity of a map of `A`-modules is spelled as a universally quantified
`Function.Injective (LinearMap.rTensor Q _)`, the test modules ranging over the smallest universe
containing `R`, `S` and `N`. The localizations `alpha_r` and `alpha_f` are taken at
multiplicative subsets of `R`: `alpha_r` is
`LocalizedModule.map r.primeCompl (alpha.restrictScalars R)` and `alpha_f` is
`LocalizedModule.map (Submonoid.powers f) (alpha.restrictScalars R)`. Universal injectivity is
asserted over `R`, which for a map of `R_f`-modules is the same as over `R_f`.

## References

* [Stacks Project, Tag 05IA](https://stacks.math.columbia.edu/tag/05IA)
* [Stacks Project, Tag 05CL](https://stacks.math.columbia.edu/tag/05CL)
* [Stacks Project, Tag 05CM](https://stacks.math.columbia.edu/tag/05CM)
* [Stacks Project, Tag 05I3](https://stacks.math.columbia.edu/tag/05I3)
* [Stacks Project, Tag 00RC](https://stacks.math.columbia.edu/tag/00RC)
* [Stacks Project, Tag 05GF](https://stacks.math.columbia.edu/tag/05GF)
* [Stacks Project, Tag 00I1](https://stacks.math.columbia.edu/tag/00I1)
* [Stacks Project, Tag 00HM](https://stacks.math.columbia.edu/tag/00HM)
* [Stacks Project, Tag 05FT](https://stacks.math.columbia.edu/tag/05FT)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat
open Stacks.UniversalInjectivity.LocalizationCriteria
open scoped TensorProduct

universe u v w

/-- For a flat algebra `S` over `R` with geometrically integral fibres, the extension `rS` of a
prime `r` of `R` is prime. -/
public theorem Ideal.isPrime_map_of_geometricallyIntegral (R S : Type u) [CommRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S]
    [GeometricallyIntegral (Spec.map (ofHom (algebraMap R S)))] (r : Ideal R) [r.IsPrime] :
    (Ideal.map (algebraMap R S) r).IsPrime := by
  let : Algebra r.ResidueField (S ⊗[R] r.ResidueField) := Algebra.TensorProduct.rightAlgebra
  have hgi := Algebra.isGeometricallyIntegral_tensorProduct_residueField R S r
  have ht := (Algebra.isGeometricallyIntegral_iff_isDomain_tensorProduct _ _).mp hgi
    r.ResidueField
  have hd : IsDomain (S ⊗[R] r.ResidueField) :=
    (Algebra.TensorProduct.rid r.ResidueField r.ResidueField
      (S ⊗[R] r.ResidueField)).symm.toRingEquiv.injective.isDomain _
  have hker : RingHom.ker (algebraMap S (S ⊗[R] r.ResidueField)) =
      Ideal.map (algebraMap R S) r := by
    rw [Algebra.ker_algebraMap_tensorProduct_left, Ideal.ker_algebraMap_residueField]
  exact hker ▸ RingHom.ker_isPrime _

/-- For an `R`-algebra `R'` and an `R'`-module `M`, an element of `M` lies in
`I.map (algebraMap R R') • ⊤` if and only if it lies in `I • ⊤`. -/
public theorem Ideal.stacks_mem_map_smul_top_iff {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
    (I : Ideal R) {M : Type*} [AddCommGroup M] [Module R M] [Module R' M] [IsScalarTower R R' M]
    (y : M) :
    y ∈ (I.map (algebraMap R R')) • (⊤ : Submodule R' M) ↔ y ∈ I • (⊤ : Submodule R M) := by
  rw [← Submodule.restrictScalars_top R R' M, ← Ideal.smul_restrictScalars,
    Submodule.restrictScalars_mem]

/-- The localization of the base at the contraction of `q` acts on `N_q` compatibly with `R`. -/
public instance isScalarTower_localizationAtPrime_under (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (q : Ideal S) [q.IsPrime] (N : Type w) [AddCommGroup N] [Module S N]
    [Module R N] [IsScalarTower R S N] :
    IsScalarTower R (Localization.AtPrime (q.under R)) (LocalizedModule q.primeCompl N) :=
  IsScalarTower.of_algebraMap_smul fun a z => by
    rw [← IsScalarTower.algebraMap_smul (Localization.AtPrime q)
      (algebraMap R (Localization.AtPrime (q.under R)) a) z,
      ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_smul]

/-! ### Elements of `S` outside the contraction of a prime of a localization -/

/-! ### Universal injectivity of the localization away from an element -/

section Auxiliary

variable {S : Type u} [CommRing S] (p : Ideal S) [p.IsPrime]

end Auxiliary

private theorem mapQ_aux (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (q : Ideal S) [q.IsPrime] [(Ideal.map (algebraMap R S) (q.under R)).IsPrime]
    (N : Type w) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    (n : ℕ) (alpha : (Fin n → S) →ₗ[S] N)
    (halpha : Function.Injective
      (alpha.rTensor (Ideal.map (algebraMap R S) (q.under R)).ResidueField))
    (u : LocalizedModule (q.under R).primeCompl (Fin n → S) →ₗ[R] LocalizedModule q.primeCompl N)
    (hu : u ∘ₗ LocalizedModule.mkLinearMap (q.under R).primeCompl (Fin n → S) =
      ((LocalizedModule.mkLinearMap q.primeCompl N).comp alpha).restrictScalars R)
    (z : LocalizedModule (q.under R).primeCompl (Fin n → S))
    (hz : u z ∈ (q.under R) • (⊤ : Submodule R (LocalizedModule q.primeCompl N))) :
    z ∈ (q.under R) • (⊤ : Submodule R (LocalizedModule (q.under R).primeCompl (Fin n → S))) := by
  classical
  have hpq : Ideal.map (algebraMap R S) (q.under R) ≤ q := Ideal.map_comap_le
  have hun : ∀ s : q.primeCompl, IsUnit (algebraMap S (Module.End S
      ((Ideal.map (algebraMap R S) (q.under R)).ResidueField ⊗[S] N)) (s : S)) := by
    intro s
    have hs : IsUnit (algebraMap S (Ideal.map (algebraMap R S) (q.under R)).ResidueField
        (s : S)) := by
      refine isUnit_iff_ne_zero.mpr fun h => s.2 (hpq ?_)
      exact Ideal.algebraMap_residueField_eq_zero.mp h
    refine (Module.End.isUnit_iff _).mpr ?_
    change Function.Bijective
      (fun z : (Ideal.map (algebraMap R S) (q.under R)).ResidueField ⊗[S] N => (s : S) • z)
    have he : (fun z : (Ideal.map (algebraMap R S) (q.under R)).ResidueField ⊗[S] N =>
          (s : S) • z) =
        (fun z : (Ideal.map (algebraMap R S) (q.under R)).ResidueField ⊗[S] N =>
          algebraMap S (Ideal.map (algebraMap R S) (q.under R)).ResidueField (s : S) • z) :=
      funext fun z => (IsScalarTower.algebraMap_smul _ (s : S) z).symm
    rw [he]
    exact hs.smul_bijective
  have htkill : ∀ y ∈ (q.under R) • (⊤ : Submodule R (LocalizedModule q.primeCompl N)),
      LocalizedModule.lift q.primeCompl (TensorProduct.mk S
        (Ideal.map (algebraMap R S) (q.under R)).ResidueField N 1) hun y = 0 := by
    intro y hy
    refine Submodule.smul_induction_on hy ?_ (fun a b ha hb => by rw [map_add, ha, hb, add_zero])
    intro c hc y _
    rw [← IsScalarTower.algebraMap_smul S c y, map_smul, ← IsScalarTower.algebraMap_smul
      (Ideal.map (algebraMap R S) (q.under R)).ResidueField,
      show algebraMap S (Ideal.map (algebraMap R S) (q.under R)).ResidueField
          (algebraMap R S c) = 0 from
        Ideal.algebraMap_residueField_eq_zero.mpr (Ideal.mem_map_of_mem _ hc), zero_smul]
  revert hz
  refine LocalizedModule.induction_on (fun x s => ?_) z
  intro hz
  have hs1 : (s : R) • (LocalizedModule.mk x s :
      LocalizedModule (q.under R).primeCompl (Fin n → S)) = LocalizedModule.mk x 1 := by
    rw [LocalizedModule.smul'_mk]
    simpa [Submonoid.smul_def] using LocalizedModule.mk_cancel s x
  have huv : u (LocalizedModule.mk x 1) = LocalizedModule.mk (alpha x) 1 := by
    simpa using LinearMap.congr_fun hu x
  have hqx : (LocalizedModule.mk (alpha x) 1 : LocalizedModule q.primeCompl N) ∈
      (q.under R) • (⊤ : Submodule R (LocalizedModule q.primeCompl N)) := by
    rw [← huv, ← hs1, map_smul]
    exact Submodule.smul_mem _ _ hz
  have hz0 : (1 : (Ideal.map (algebraMap R S) (q.under R)).ResidueField) ⊗ₜ[S] alpha x = 0 := by
    have he := LinearMap.congr_fun (LocalizedModule.lift_comp q.primeCompl (TensorProduct.mk S
      (Ideal.map (algebraMap R S) (q.under R)).ResidueField N 1) hun) (alpha x)
    exact he.symm.trans (htkill _ hqx)
  have hxx : (1 : (Ideal.map (algebraMap R S) (q.under R)).ResidueField) ⊗ₜ[S] x = 0 := by
    apply (LinearMap.lTensor_inj_iff_rTensor_inj _ alpha).mpr halpha
    simpa using hz0
  have hm3 : x ∈ (q.under R) • (⊤ : Submodule R (Fin n → S)) :=
    (Ideal.stacks_mem_map_smul_top_iff (R' := S) (q.under R) x).mp
      (Module.mem_smul_top_of_tmul_zero S (Ideal.map (algebraMap R S) (q.under R)) n x hxx)
  have hmk : (LocalizedModule.mk x 1 :
      LocalizedModule (q.under R).primeCompl (Fin n → S)) ∈
      (q.under R) • (⊤ : Submodule R
        (LocalizedModule (q.under R).primeCompl (Fin n → S))) := by
    refine Submodule.smul_induction_on (p := fun y =>
      (LocalizedModule.mkLinearMap (q.under R).primeCompl (Fin n → S) y) ∈
        (q.under R) • (⊤ : Submodule R
          (LocalizedModule (q.under R).primeCompl (Fin n → S)))) hm3 ?_ ?_
    · intro c hc y _
      rw [map_smul]
      exact Submodule.smul_mem_smul hc Submodule.mem_top
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
  rw [← Ideal.stacks_mem_map_smul_top_iff (R' := Localization.AtPrime (q.under R))] at hmk ⊢
  obtain ⟨v, hv⟩ := IsLocalization.map_units (Localization.AtPrime (q.under R)) s
  have hvs : (LocalizedModule.mk x s : LocalizedModule (q.under R).primeCompl (Fin n → S)) =
      (↑v⁻¹ : Localization.AtPrime (q.under R)) • LocalizedModule.mk x 1 := by
    rw [← hs1, ← algebraMap_smul (Localization.AtPrime (q.under R)) (s : R)
      (LocalizedModule.mk x s : LocalizedModule (q.under R).primeCompl (Fin n → S)), ← hv,
      smul_smul, Units.inv_mul, one_smul]
  rw [hvs]
  exact Submodule.smul_mem _ _ hmk

/-- Let `R → S` be a flat ring map of finite presentation with geometrically integral fibres,
let `q ⊆ S` be a prime lying over `r = q ∩ R`, write `p = rS` for the generic point of the fibre
over `r`, let `N` be a finite `S`-module and let `alpha : S^{⊕ n} → N` become injective over
`κ(p)`. If `N_q` is flat over `R` then `alpha_r : S_r^{⊕ n} → N_r` is universally injective as a
map of `R`-modules. -/
@[stacks 05IA "the implication (1) ⟹ (3), the universal injectivity of `α_𝔯` over `R_𝔯`"]
public theorem Module.universallyInjective_localizedMap_of_flat_localizedModule
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] [Module.Flat R S]
    [GeometricallyIntegral (Spec.map (ofHom (algebraMap R S)))]
    (q : Ideal S) [q.IsPrime]
    (N : Type w) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [Module.Finite S N] (n : ℕ) (alpha : (Fin n → S) →ₗ[S] N)
    (halpha : letI := Ideal.isPrime_map_of_geometricallyIntegral R S (q.under R)
      Function.Injective (alpha.rTensor
        (Ideal.map (algebraMap R S) (q.under R)).ResidueField))
    (hflat : Module.Flat R (LocalizedModule q.primeCompl N))
    (Q : Type (max u w)) [AddCommGroup Q] [Module R Q] :
    Function.Injective (((LocalizedModule.map (q.under R).primeCompl
      (alpha.restrictScalars R)).restrictScalars R).rTensor Q) := by
  classical
  have hp : (Ideal.map (algebraMap R S) (q.under R)).IsPrime :=
    Ideal.isPrime_map_of_geometricallyIntegral R S (q.under R)
  have : Module.Projective R S :=
    Algebra.projective_of_geometricallyIntegral_fibres
      (Algebra.isGeometricallyIntegral_tensorProduct_residueField R S)
  have : Module.Projective R (Fin n → S) :=
    Module.Projective.of_equiv' (DFinsupp.linearEquivFunOnFintype :
      (Π₀ _ : Fin n, S) ≃ₗ[R] (Fin n → S))
  have : Module.Projective (Localization.AtPrime (q.under R))
      (LocalizedModule (q.under R).primeCompl (Fin n → S)) :=
    Module.Projective.of_equiv'
      (LocalizedModule.equivTensorProduct (q.under R).primeCompl (Fin n → S)).symm
  have hid := isLocalizedModule_id (q.under R).primeCompl (LocalizedModule q.primeCompl N)
    (Localization.AtPrime (q.under R))
  have : Module.Flat (Localization.AtPrime (q.under R)) (LocalizedModule q.primeCompl N) :=
    Module.Flat.of_isLocalizedModule (Localization.AtPrime (q.under R))
      (q.under R).primeCompl LinearMap.id
  have hunits : ∀ s : (q.under R).primeCompl,
      IsUnit (algebraMap R (Module.End R (LocalizedModule q.primeCompl N)) (s : R)) := fun s =>
    IsLocalizedModule.map_units
      (LinearMap.id : LocalizedModule q.primeCompl N →ₗ[R] LocalizedModule q.primeCompl N) s
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : LocalizedModule (q.under R).primeCompl (Fin n → S) →ₗ[R]
      LocalizedModule q.primeCompl N,
      u₀ ∘ₗ LocalizedModule.mkLinearMap (q.under R).primeCompl (Fin n → S) =
        ((LocalizedModule.mkLinearMap q.primeCompl N).comp alpha).restrictScalars R :=
    ⟨IsLocalizedModule.lift (q.under R).primeCompl
        (LocalizedModule.mkLinearMap (q.under R).primeCompl (Fin n → S))
        (((LocalizedModule.mkLinearMap q.primeCompl N).comp alpha).restrictScalars R) hunits,
      IsLocalizedModule.lift_comp (q.under R).primeCompl
        (LocalizedModule.mkLinearMap (q.under R).primeCompl (Fin n → S))
        (((LocalizedModule.mkLinearMap q.primeCompl N).comp alpha).restrictScalars R) hunits⟩
  have hmapQ : Function.Injective (Submodule.mapQ
      (IsLocalRing.maximalIdeal (Localization.AtPrime (q.under R)) •
        (⊤ : Submodule (Localization.AtPrime (q.under R))
          (LocalizedModule (q.under R).primeCompl (Fin n → S))))
      (IsLocalRing.maximalIdeal (Localization.AtPrime (q.under R)) •
        (⊤ : Submodule (Localization.AtPrime (q.under R)) (LocalizedModule q.primeCompl N)))
      (LinearMap.extendScalarsOfIsLocalization (q.under R).primeCompl
        (Localization.AtPrime (q.under R)) u₀)
      (Submodule.smul_top_le_comap_smul_top _ _)) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective
      (IsLocalRing.maximalIdeal (Localization.AtPrime (q.under R)) •
        (⊤ : Submodule (Localization.AtPrime (q.under R))
          (LocalizedModule (q.under R).primeCompl (Fin n → S)))) z
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hz
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (q.under R)
      (Localization.AtPrime (q.under R)), Ideal.stacks_mem_map_smul_top_iff] at hz ⊢
    exact mapQ_aux R S q N n alpha halpha u₀ hu₀ z hz
  have hengine := Module.Flat.rTensor_injective_of_projective_of_injective_mapQ_maximalIdeal'
    (LinearMap.extendScalarsOfIsLocalization (q.under R).primeCompl
      (Localization.AtPrime (q.under R)) u₀) hmapQ
  have hu₀inj : Function.Injective (u₀.rTensor Q) :=
    (LinearMap.rTensor_injective_iff_extendScalarsOfIsLocalization (q.under R).primeCompl
      (Localization.AtPrime (q.under R))
      (LocalizedModule.mkLinearMap (q.under R).primeCompl Q) u₀).mpr
      (hengine (LocalizedModule (q.under R).primeCompl Q))
  have hfact : u₀ = (IsLocalizedModule.lift (q.under R).primeCompl
      (LocalizedModule.mkLinearMap (q.under R).primeCompl N)
      ((LocalizedModule.mkLinearMap q.primeCompl N).restrictScalars R) hunits) ∘ₗ
      ((LocalizedModule.map (q.under R).primeCompl
        (alpha.restrictScalars R)).restrictScalars R) := by
    rw [← IsLocalizedModule.lift_unique (q.under R).primeCompl
      (LocalizedModule.mkLinearMap (q.under R).primeCompl (Fin n → S)) _ hunits u₀ hu₀]
    refine IsLocalizedModule.lift_unique (q.under R).primeCompl
      (LocalizedModule.mkLinearMap (q.under R).primeCompl (Fin n → S)) _ hunits _ ?_
    refine LinearMap.ext fun y => ?_
    have h1 := LinearMap.congr_fun (IsLocalizedModule.lift_comp (q.under R).primeCompl
      (LocalizedModule.mkLinearMap (q.under R).primeCompl N)
      ((LocalizedModule.mkLinearMap q.primeCompl N).restrictScalars R) hunits) (alpha y)
    simpa [LocalizedModule.map_mk] using h1
  rw [hfact, LinearMap.rTensor_comp] at hu₀inj
  exact Function.Injective.of_comp hu₀inj

/-! ### Elements of `S` outside the generic point of the fibre over `r` -/

/-! ### The kernel criterion for injectivity of a localized map -/

/-! ### The remaining implications between the six conditions -/

end
