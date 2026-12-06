module

public import Mathlib.Algebra.Category.AlgCat.FilteredColimits
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Smooth.Basic
public import StacksFrontier.FieldTheory.Separable.Defs
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import StacksFrontier.RingTheory.CompleteIntersection.RingMap.Criteria
public import StacksFrontier.RingTheory.Etale.IndEtaleFibres
public import StacksFrontier.RingTheory.Flat.DirectLimit
public import StacksFrontier.RingTheory.Flat.FibrewiseCriterion
public import StacksFrontier.RingTheory.FormallySmooth.Field
public import StacksFrontier.RingTheory.GeometricallyReduced.TFAE
public import StacksFrontier.RingTheory.GeometricallyRegular.BaseFieldExtension
public import StacksFrontier.RingTheory.GeometricallyRegular.Defs
public import StacksFrontier.RingTheory.GeometricallyRegular.FaithfullyFlatDescent
public import StacksFrontier.RingTheory.GeometricallyRegular.FieldExtension
public import StacksFrontier.RingTheory.RegularLocalRing.Colimit
public import StacksFrontier.RingTheory.RegularRing.Defs
public import StacksFrontier.RingTheory.Serre.FlatAscent

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

/-!
# Regular ring maps

A ring homomorphism `f : R →+* S` is *regular* if it is flat and, for every prime `p` of `R`, the
fibre `p.Fiber S = p.ResidueField ⊗[R] S` is Noetherian and geometrically regular over
`p.ResidueField`. Regularity is local on the target, is preserved by finite type base change and
by composition when the composite has Noetherian fibres, descends along flat maps surjective on
prime spectra, holds for a filtered colimit of smooth algebras with Noetherian fibres, and for a
field extension is equivalent to separability.

## Main definitions

* `IsRegularRingHom`: the predicate that a ring homomorphism is regular.

## Main results

* `isRegularRingHom_algebraMap_iff`: regularity of an algebra map in terms of the fibres formed
  with the ambient algebra structure.
* `Algebra.IsGeometricallyRegular.isNoetherianRing`: a geometrically regular algebra over a field
  is Noetherian.
* `Algebra.IsGeometricallyRegular.of_isLocalization`: geometric regularity of a `k`-algebra
  passes to every localization of it.
* `IsRegularRingHom.comp_ringEquiv`: a regular ring map composed with a ring equivalence is
  regular.
* `isRegularRingHom_tfae_localizations`: for a ring homomorphism with Noetherian target,
  regularity can be checked on the induced maps of local rings at corresponding prime ideals, or
  only at maximal ideals of the target and their contractions.
* `isRegularRingHom_baseChange`: regularity is preserved by finite type base change.
* `isRegularRingHom_comp`: the composite of two regular ring homomorphisms is regular when the
  composite has Noetherian fibres.
* `isRegularRingHom_of_filteredColimit_smooth`: a filtered colimit of smooth algebras with
  Noetherian fibres is regular over the base.
* `isRegularRingHom_iff_isSeparableExtension`: a field extension is regular if and only if it is
  separable.
* `isRegularRingHom_of_comp_of_flat_of_surjectiveOnSpec`: regularity descends through a flat map
  that is surjective on prime spectra.
* `Stacks.RegularRingHom.isRegularRingHom_of_ringEquiv`: regularity of a structure morphism
  transports along compatible ring isomorphisms of the base and of the algebra.

## References

* [Stacks Project, Tag 07BZ](https://stacks.math.columbia.edu/tag/07BZ)
* [Stacks Project, Tag 07C0](https://stacks.math.columbia.edu/tag/07C0)
* [Stacks Project, Tag 07C1](https://stacks.math.columbia.edu/tag/07C1)
* [Stacks Project, Tag 07QI](https://stacks.math.columbia.edu/tag/07QI)
* [Stacks Project, Tag 07EP](https://stacks.math.columbia.edu/tag/07EP)
* [Stacks Project, Tag 07EQ](https://stacks.math.columbia.edu/tag/07EQ)
* [Stacks Project, Tag 07NT](https://stacks.math.columbia.edu/tag/07NT)
-/

/-! ### Regular ring homomorphisms -/

section

@[expose] public section

universe u v

/-- A ring homomorphism is *regular* if it is flat and, over every prime of its source, its
residue-field fibre is Noetherian and geometrically regular over that residue field. -/
@[stacks 07BZ]
public def IsRegularRingHom {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) : Prop :=
  letI : Algebra R S := f.toAlgebra
  f.Flat ∧ ∀ (p : Ideal R) [p.IsPrime],
    IsNoetherianRing (p.Fiber S) ∧
      Algebra.StacksIsGeometricallyRegular p.ResidueField (p.Fiber S)

/-- For an algebra map, regularity can be checked using the fibres formed with the ambient
algebra structure. -/
public theorem isRegularRingHom_algebraMap_iff
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] :
    IsRegularRingHom (algebraMap R S) ↔
      (algebraMap R S).Flat ∧ ∀ (p : Ideal R) [p.IsPrime],
        IsNoetherianRing (p.Fiber S) ∧
          Algebra.StacksIsGeometricallyRegular p.ResidueField (p.Fiber S) := by
  unfold IsRegularRingHom
  rw [toAlgebra_algebraMap]

/-- A ring homomorphism equal to the algebra map is regular if and only if it is flat and its
fibres, formed with the ambient algebra structure, are Noetherian and geometrically regular. -/
public theorem isRegularRingHom_iff_of_eq_algebraMap
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (f : R →+* S) (hf : f = algebraMap R S) :
    IsRegularRingHom f ↔ f.Flat ∧ ∀ (p : Ideal R) [p.IsPrime],
      IsNoetherianRing (p.Fiber S) ∧
        Algebra.StacksIsGeometricallyRegular p.ResidueField (p.Fiber S) := by
  subst f
  exact isRegularRingHom_algebraMap_iff

end

/-! ### Regularity is local on the target -/

section

section

public section

universe u v w

open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- A geometrically regular algebra over a field is Noetherian. -/
theorem Algebra.StacksIsGeometricallyRegular.isNoetherianRing {k B : Type*} [Field k] [CommRing B]
    [Algebra k B] (h : Algebra.StacksIsGeometricallyRegular k B) : IsNoetherianRing B :=
  isNoetherianRing_of_surjective _ _ (Algebra.TensorProduct.lid k B).toRingEquiv.toRingHom
    (Algebra.TensorProduct.lid k B).surjective

/-- A regular ring map stays regular after composition with a ring equivalence. -/
theorem IsRegularRingHom.comp_ringEquiv {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} (hf : IsRegularRingHom f) (e : S ≃+* T) :
    IsRegularRingHom (e.toRingHom.comp f) := by
  let : Algebra R S := f.toAlgebra
  let : Algebra R T := (e.toRingHom.comp f).toAlgebra
  refine ⟨RingHom.Flat.comp hf.1 (RingHom.Flat.of_bijective e.bijective), fun p _ ↦ ?_⟩
  let ea : S ≃ₐ[R] T := AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl
  let ep : p.Fiber S ≃ₐ[p.ResidueField] p.Fiber T :=
    Algebra.TensorProduct.congr (AlgEquiv.refl) ea
  have hreg : Algebra.StacksIsGeometricallyRegular p.ResidueField (p.Fiber T) := by
    refine ⟨fun K _ _ _ ↦ ?_⟩
    have := (hf.2 p).2.isRegularRing_tensorProduct K
    exact IsRegularRing.of_ringEquiv (R := K ⊗[p.ResidueField] p.Fiber S)
      (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[p.ResidueField] K) ep).toRingEquiv
  exact ⟨hreg.isNoetherianRing, hreg⟩

/-- The algebra structure on the base change `K ⊗[R] B` over `K ⊗[R] A` induced by `A → B`. -/
private abbrev tensorMapAlgebra (R A B K : Type*) [CommRing R] [CommRing A] [CommRing B]
    [CommRing K] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Algebra R K] :
    Algebra (K ⊗[R] A) (K ⊗[R] B) :=
  (Algebra.TensorProduct.map (AlgHom.id R K) (IsScalarTower.toAlgHom R A B)).toRingHom.toAlgebra

/-- The base change `K ⊗[R] B` of a localization `B` of `A` is a localization of `K ⊗[R] A`. -/
private theorem isLocalization_tensorMapAlgebra {R A B K : Type*} [CommRing R] [CommRing A]
    [CommRing B] [CommRing K] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra R K] (M : Submonoid A) [IsLocalization M B] :
    let := tensorMapAlgebra R A B K
    IsScalarTower K (K ⊗[R] A) (K ⊗[R] B) ∧
      IsLocalization (M.map (Algebra.TensorProduct.includeRight (R := R) (A := K))) (K ⊗[R] B) := by
  let := tensorMapAlgebra R A B K
  have : IsScalarTower K (K ⊗[R] A) (K ⊗[R] B) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by simp [RingHom.algebraMap_toAlgebra]
  exact ⟨this, IsLocalization.tensorProduct_tensorProduct_right R K M B
    (by ext x; simp [RingHom.algebraMap_toAlgebra])⟩

/-- Base change of a Noetherian algebra along an essentially finite type algebra is Noetherian. -/
private theorem isNoetherianRing_tensorProduct_of_essFiniteType {R K A : Type*} [CommRing R]
    [CommRing K] [CommRing A] [Algebra R K] [Algebra R A] [Algebra.EssFiniteType R K]
    [IsNoetherianRing A] : IsNoetherianRing (K ⊗[R] A) := by
  have : Algebra.EssFiniteType A (A ⊗[R] K) := Algebra.EssFiniteType.baseChange R K A
  have : IsNoetherianRing (A ⊗[R] K) := Algebra.EssFiniteType.isNoetherianRing A (A ⊗[R] K)
  exact isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm R A K).toRingEquiv

/-- Localizing at a prime disjoint from `M` is the same as localizing the localization `B` at the
extended prime. -/
private noncomputable def atPrimeAlgEquivMap {A : Type*} [CommRing A] (M : Submonoid A)
    (B : Type*) [CommRing B] [Algebra A B] [IsLocalization M B] (q : Ideal A) [q.IsPrime]
    [(q.map (algebraMap A B)).IsPrime] (hdis : Disjoint (M : Set A) (q : Set A)) :
    Localization.AtPrime q ≃ₐ[A] Localization.AtPrime (q.map (algebraMap A B)) :=
  have hQ : (q.map (algebraMap A B)).comap (algebraMap A B) = q :=
    IsLocalization.under_map_of_isPrime_disjoint M B inferInstance hdis
  have : IsLocalization.AtPrime (Localization.AtPrime (q.map (algebraMap A B))) q := by
    simpa only [hQ] using
      (IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
        (T := Localization.AtPrime (q.map (algebraMap A B))) (q.map (algebraMap A B)))
  IsLocalization.algEquiv q.primeCompl _ _

/-- If `A` is a geometrically regular `k`-algebra and the `k`-algebra `B` is a localization of
`A`, then `B` is geometrically regular over `k`. -/
theorem Algebra.StacksIsGeometricallyRegular.of_isLocalization {k : Type u} {A : Type v}
    {B : Type w} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] [Algebra.StacksIsGeometricallyRegular k A]
    (M : Submonoid A) [IsLocalization M B] :
    Algebra.StacksIsGeometricallyRegular k B := by
  refine ⟨fun K _ _ _ ↦ ?_⟩
  let := tensorMapAlgebra k A B K
  have := (isLocalization_tensorMapAlgebra (R := k) (B := B) (K := K) M).2
  exact _root_.IsRegularRing.stacks_of_isLocalization
    (M.map (Algebra.TensorProduct.includeRight (R := k) (A := K))) (K ⊗[k] B)

/-- Geometric regularity over a field is invariant under an algebra equivalence. -/
theorem Algebra.StacksIsGeometricallyRegular.of_algEquiv {k : Type u} {A : Type v}
    {B : Type w} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra.StacksIsGeometricallyRegular k A] (e : A ≃ₐ[k] B) :
    Algebra.StacksIsGeometricallyRegular k B :=
  ⟨fun K _ _ _ ↦ _root_.IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[k] K) e).toRingEquiv⟩

/-- Regularity of a field base change can be checked after localizing the original algebra at
every prime. -/
private theorem regular_tensor_of_regular_tensor_localizations {k : Type u} {A : Type v}
    [Field k] [CommRing A] [Algebra k A] [IsNoetherianRing A]
    (K : Type u) [Field K] [Algebra k K] [Algebra.EssFiniteType k K]
    (h : ∀ (q : Ideal A) [q.IsPrime],
      IsRegularRing (K ⊗[k] Localization.AtPrime q)) :
    IsRegularRing (K ⊗[k] A) := by
  have : IsNoetherianRing (K ⊗[k] A) := isNoetherianRing_tensorProduct_of_essFiniteType
  rw [isRegularRing_iff]
  intro P hP
  let q : Ideal A := P.comap (Algebra.TensorProduct.includeRight (R := k) (A := K)).toRingHom
  let := tensorMapAlgebra k A (Localization.AtPrime q) K
  let M : Submonoid (K ⊗[k] A) :=
    q.primeCompl.map (Algebra.TensorProduct.includeRight (R := k) (A := K))
  have : IsLocalization M (K ⊗[k] Localization.AtPrime q) :=
    (isLocalization_tensorMapAlgebra (R := k) (B := Localization.AtPrime q) (K := K) q.primeCompl).2
  have hdis : Disjoint (M : Set (K ⊗[k] A)) (P : Set (K ⊗[k] A)) :=
    Set.disjoint_left.mpr <| by rintro _ ⟨a, ha, rfl⟩ hxP; exact ha hxP
  let Q : Ideal (K ⊗[k] Localization.AtPrime q) :=
    P.map (algebraMap (K ⊗[k] A) (K ⊗[k] Localization.AtPrime q))
  have : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M _ P inferInstance hdis
  have : IsRegularRing (K ⊗[k] Localization.AtPrime q) := h q
  have : IsRegularLocalRing (Localization.AtPrime Q) :=
    IsRegularRing.isRegularLocalRing_localization Q
  exact IsRegularLocalRing.of_ringEquiv
    (R := Localization.AtPrime Q) (R' := Localization.AtPrime P)
    (atPrimeAlgEquivMap M _ P hdis).symm.toRingEquiv

/-- Geometric regularity of a Noetherian algebra can be tested at all its prime local rings. -/
private theorem geometricallyRegular_of_localizations {k : Type u} {A : Type v}
    [Field k] [CommRing A] [Algebra k A] [IsNoetherianRing A]
    (h : ∀ (q : Ideal A) [q.IsPrime],
      Algebra.StacksIsGeometricallyRegular k (Localization.AtPrime q)) :
    Algebra.StacksIsGeometricallyRegular k A := by
  exact ⟨fun K _ _ _ ↦ regular_tensor_of_regular_tensor_localizations K fun q _ ↦
    (h q).isRegularRing_tensorProduct K⟩

/-- Localizing the right factor of a geometrically regular tensor product preserves geometric
regularity over the field on the left. -/
private theorem geometricallyRegular_tensor_of_isLocalization
    {R : Type u} {S : Type v} {S' : Type w} {k : Type u}
    [CommRing R] [CommRing S] [CommRing S'] [Field k]
    [Algebra R S] [Algebra R S'] [Algebra S S'] [IsScalarTower R S S']
    [Algebra R k] [Algebra.StacksIsGeometricallyRegular k (k ⊗[R] S)]
    (M : Submonoid S) [IsLocalization M S'] :
    Algebra.StacksIsGeometricallyRegular k (k ⊗[R] S') := by
  let := tensorMapAlgebra R S S' k
  obtain ⟨_, _⟩ := isLocalization_tensorMapAlgebra (R := R) (B := S') (K := k) M
  exact Algebra.StacksIsGeometricallyRegular.of_isLocalization
    (k := k) (A := k ⊗[R] S) (B := k ⊗[R] S')
    (M.map (Algebra.TensorProduct.includeRight (R := R) (A := k)))

/-- Tensoring two algebras over a localization gives the same result as tensoring them over the
original ring, as algebras over the first tensor factor. -/
private noncomputable def tensorOverLocalizationAlgEquiv
    {R R' k : Type u} {T : Type v} [CommRing R] [CommRing R'] [CommRing T]
    [Field k] [Algebra R R'] [Algebra R k] [Algebra R T] [Algebra R' k]
    [Algebra R' T] [IsScalarTower R R' k] [IsScalarTower R R' T]
    (M : Submonoid R) [IsLocalization M R'] :
    (k ⊗[R'] T) ≃ₐ[k] (k ⊗[R] T) := by
  letI : TensorProduct.CompatibleSMul R R' k T :=
    IsLocalization.tensorProduct_compatibleSMul M R' k T
  exact Algebra.TensorProduct.equivOfCompatibleSMul R R' k k T

/-- For a localization `R'` of `R`, geometric regularity of a fibre over a prime `r` of `R'` can be
computed from the fibre of `R` over the contraction of `r`. -/
private theorem geometricallyRegular_fiber_iff_residueField_tensor
    {R R' : Type u} {T : Type v} [CommRing R] [CommRing R'] [CommRing T]
    [Algebra R R'] [Algebra R T] (M : Submonoid R) [IsLocalization M R'] (r : Ideal R')
    [r.IsPrime] :
    Algebra.StacksIsGeometricallyRegular (r.comap (algebraMap R R')).ResidueField
        ((r.comap (algebraMap R R')).Fiber T) ↔
      Algebra.StacksIsGeometricallyRegular r.ResidueField (r.ResidueField ⊗[R] T) := by
  let p : Ideal R := r.comap (algebraMap R R')
  have hbij : Function.Bijective (algebraMap p.ResidueField r.ResidueField) :=
    (RingHom.surjectiveOnStalks_of_isLocalization M R').residueFieldMap_bijective p r rfl
  let e : p.ResidueField ≃ₐ[p.ResidueField] r.ResidueField :=
    AlgEquiv.ofBijective (Algebra.ofId _ _) hbij
  let eF : p.Fiber T ≃ₐ[p.ResidueField] (r.ResidueField ⊗[R] T) :=
    Algebra.TensorProduct.congr e (AlgEquiv.refl : T ≃ₐ[R] T)
  have : Algebra.IsSeparable p.ResidueField r.ResidueField := AlgEquiv.Algebra.isSeparable e
  exact Iff.trans ⟨fun _ ↦ Algebra.StacksIsGeometricallyRegular.of_algEquiv eF,
    fun _ ↦ Algebra.StacksIsGeometricallyRegular.of_algEquiv eF.symm⟩
    (Algebra.isGeometricallyRegular_iff_tower_top_of_isSeparable p.ResidueField r.ResidueField _)

/-- Geometric regularity of fibres is preserved by localizing both the source and target. -/
private theorem geometricallyRegular_fiber_of_localizations
    {R R' : Type u} {S S' : Type v}
    [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
    [Algebra R R'] [Algebra R S] [Algebra R S'] [Algebra R' S'] [Algebra S S']
    [IsScalarTower R R' S'] [IsScalarTower R S S']
    (M : Submonoid R) [IsLocalization M R']
    (N : Submonoid S) [IsLocalization N S']
    (r : Ideal R') [r.IsPrime]
    (h : Algebra.StacksIsGeometricallyRegular
      (r.comap (algebraMap R R')).ResidueField
      ((r.comap (algebraMap R R')).Fiber S)) :
    Algebra.StacksIsGeometricallyRegular r.ResidueField (r.Fiber S') := by
  have : Algebra.StacksIsGeometricallyRegular r.ResidueField (r.ResidueField ⊗[R] S) :=
    (geometricallyRegular_fiber_iff_residueField_tensor M r).mp h
  have : Algebra.StacksIsGeometricallyRegular r.ResidueField
      (r.ResidueField ⊗[R] S') :=
    geometricallyRegular_tensor_of_isLocalization N
  exact Algebra.StacksIsGeometricallyRegular.of_algEquiv
    (tensorOverLocalizationAlgEquiv (R := R) (R' := R')
      (k := r.ResidueField) (T := S') M).symm

/-- For a localization of the source, the fibres at corresponding primes agree up to an
isomorphism of residue fields. -/
private theorem geometricallyRegular_fiber_of_localized_source
    {R R' : Type u} {T : Type v} [CommRing R] [CommRing R'] [CommRing T]
    [Algebra R R'] [Algebra R T] [Algebra R' T] [IsScalarTower R R' T]
    (M : Submonoid R) [IsLocalization M R'] (r : Ideal R') [r.IsPrime]
    (h : Algebra.StacksIsGeometricallyRegular r.ResidueField (r.Fiber T)) :
    Algebra.StacksIsGeometricallyRegular
      (r.comap (algebraMap R R')).ResidueField
      ((r.comap (algebraMap R R')).Fiber T) := by
  refine (geometricallyRegular_fiber_iff_residueField_tensor M r).mpr ?_
  exact Algebra.StacksIsGeometricallyRegular.of_algEquiv
    (tensorOverLocalizationAlgEquiv (R := R) (R' := R') (k := r.ResidueField) (T := T) M)

/-- If a localization is geometrically regular, then so is the local ring at any prime that
survives the localization. -/
private theorem geometricallyRegular_atPrime_of_isLocalization
    {k : Type u} {A : Type v} {B : Type w}
    [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B]
    (M : Submonoid A) [IsLocalization M B]
    [Algebra.StacksIsGeometricallyRegular k B]
    (q : Ideal A) [q.IsPrime] (hdis : Disjoint (M : Set A) (q : Set A)) :
    Algebra.StacksIsGeometricallyRegular k (Localization.AtPrime q) := by
  let Q : Ideal B := q.map (algebraMap A B)
  have : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M B q inferInstance hdis
  have : Algebra.StacksIsGeometricallyRegular k (Localization.AtPrime Q) :=
    Algebra.StacksIsGeometricallyRegular.of_isLocalization Q.primeCompl
  exact Algebra.StacksIsGeometricallyRegular.of_algEquiv
    ((atPrimeAlgEquivMap M B q hdis).restrictScalars k).symm

/-- Geometric regularity of a fibre is unchanged when its indexing prime is rewritten. -/
private theorem geometricallyRegular_fiber_congr
    {R : Type u} {T : Type v} [CommRing R] [CommRing T] [Algebra R T]
    {p q : Ideal R} [p.IsPrime] [q.IsPrime] (hpq : p = q)
    (h : Algebra.StacksIsGeometricallyRegular p.ResidueField (p.Fiber T)) :
    Algebra.StacksIsGeometricallyRegular q.ResidueField (q.Fiber T) := by
  cases hpq
  exact h

/-- Geometric regularity of every local homomorphism over maximal target ideals implies geometric
regularity of each fibre of the original homomorphism. -/
private theorem geometricallyRegular_fiber_of_maximal_localizations
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsNoetherianRing S]
    (f : R →+* S)
    (h : ∀ (m : Ideal R) [m.IsPrime] (m' : Ideal S) [m'.IsMaximal]
      (hm : m = m'.comap f),
      IsRegularRingHom (Localization.localRingHom m m' f hm))
    (p : Ideal R) [p.IsPrime] :
    letI : Algebra R S := f.toAlgebra
    Algebra.StacksIsGeometricallyRegular p.ResidueField (p.Fiber S) := by
  let : Algebra R S := f.toAlgebra
  let : Algebra S (p.Fiber S) := Algebra.TensorProduct.rightAlgebra
  have : IsNoetherianRing (p.Fiber S) := p.stacks_isNoetherianRing_fiber S
  refine geometricallyRegular_of_localizations fun Q _ ↦ ?_
  let q : Ideal S := Q.comap
    (Algebra.TensorProduct.includeRight (R := R) (A := p.ResidueField)).toRingHom
  have : q.LiesOver p :=
    Ideal.LiesOver.of_eq_comap p
      (Algebra.TensorProduct.includeRight (R := R) (A := p.ResidueField)) rfl
  have hqp : p = q.comap f := q.over_def p
  obtain ⟨m', hm', hqm'⟩ := Ideal.exists_le_maximal q
    (inferInstance : q.IsPrime).ne_top
  have : m'.IsPrime := hm'.isPrime
  let m : Ideal R := m'.comap f
  have hpm : p ≤ m := by rw [hqp]; exact Ideal.comap_mono hqm'
  let r : Ideal (Localization.AtPrime m) := p.map (algebraMap R (Localization.AtPrime m))
  have : r.IsPrime := Ideal.isPrime_map_of_isLocalizationAtPrime m hpm
  have hr : r.comap (algebraMap R (Localization.AtPrime m)) = p :=
    Ideal.under_map_of_isLocalizationAtPrime m hpm
  let g : Localization.AtPrime m →+* Localization.AtPrime m' :=
    Localization.localRingHom m m' f rfl
  let : Algebra (Localization.AtPrime m) (Localization.AtPrime m') := g.toAlgebra
  have : IsScalarTower R (Localization.AtPrime m) (Localization.AtPrime m') :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (Localization.localRingHom_to_map m m' f rfl x).symm
  have hreg : IsRegularRingHom g := h m m' rfl
  have hgeo : Algebra.StacksIsGeometricallyRegular r.ResidueField
      (r.Fiber (Localization.AtPrime m')) := (hreg.2 r).2
  have : Algebra.StacksIsGeometricallyRegular p.ResidueField
      (p.Fiber (Localization.AtPrime m')) :=
    geometricallyRegular_fiber_congr hr
      (geometricallyRegular_fiber_of_localized_source m.primeCompl r hgeo)
  let := tensorMapAlgebra R S (Localization.AtPrime m') p.ResidueField
  let M : Submonoid (p.Fiber S) :=
    m'.primeCompl.map
      (Algebra.TensorProduct.includeRight (R := R) (A := p.ResidueField))
  obtain ⟨_, _⟩ := isLocalization_tensorMapAlgebra (R := R) (B := Localization.AtPrime m')
    (K := p.ResidueField) m'.primeCompl
  have hdis : Disjoint (M : Set (p.Fiber S)) (Q : Set (p.Fiber S)) :=
    Set.disjoint_left.mpr <| by rintro _ ⟨s, hs, rfl⟩ hxQ; exact hs (hqm' hxQ)
  exact geometricallyRegular_atPrime_of_isLocalization
    (k := p.ResidueField) (A := p.Fiber S)
    (B := p.Fiber (Localization.AtPrime m')) M Q hdis

/-- A regular homomorphism stays regular after localizing at a corresponding pair of prime
ideals. -/
private theorem regular_localRingHom_of_regular
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) [IsNoetherianRing S]
    (h : IsRegularRingHom f)
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (hpq : p = q.comap f) :
    IsRegularRingHom (Localization.localRingHom p q f hpq) := by
  let : Algebra R S := f.toAlgebra
  let g : Localization.AtPrime p →+* Localization.AtPrime q :=
    Localization.localRingHom p q f hpq
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime q) := g.toAlgebra
  have : IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (Localization.localRingHom_to_map p q f hpq x).symm
  exact ⟨RingHom.Flat.localRingHom h.1 q p hpq, fun r _ ↦ ⟨r.stacks_isNoetherianRing_fiber _,
    geometricallyRegular_fiber_of_localizations p.primeCompl q.primeCompl r (h.2 _).2⟩⟩

/-- Flatness can be checked on the local homomorphisms at maximal ideals of the target. -/
private theorem flat_of_flat_localRingHom_maximal
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S)
    (h : ∀ (m : Ideal R) [m.IsPrime] (m' : Ideal S) [m'.IsMaximal]
      (hm : m = m'.comap f),
      (Localization.localRingHom m m' f hm).Flat) : f.Flat := by
  let : Algebra R S := f.toAlgebra
  change Module.Flat R S
  apply Module.flat_of_isLocalized_maximal S S
    (fun P _ ↦ Localization.AtPrime P)
    (fun P _ ↦ Algebra.linearMap S (Localization.AtPrime P))
  intro P hP
  have : P.IsPrime := hP.isPrime
  let p : Ideal R := P.comap f
  let g : Localization.AtPrime p →+* Localization.AtPrime P :=
    Localization.localRingHom p P f rfl
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime P) := g.toAlgebra
  have : IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime P) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (Localization.localRingHom_to_map p P f rfl x).symm
  have : Module.Flat (Localization.AtPrime p) (Localization.AtPrime P) := h p P rfl
  exact Module.Flat.trans R (Localization.AtPrime p) (Localization.AtPrime P)

/-- A ring homomorphism with Noetherian target is regular if and only if all its induced maps on
local rings at corresponding prime ideals are regular, and if and only if this holds for
maximal ideals of the target and their contractions. -/
@[stacks 07C0]
public theorem isRegularRingHom_tfae_localizations
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) [IsNoetherianRing S] :
    List.TFAE [
      IsRegularRingHom f,
      ∀ (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] (h : p = q.comap f),
        IsRegularRingHom (Localization.localRingHom p q f h),
      ∀ (m : Ideal R) [m.IsPrime] (m' : Ideal S) [m'.IsMaximal]
        (h : m = m'.comap f),
        IsRegularRingHom (Localization.localRingHom m m' f h)] :=
  by
    tfae_have 1 → 2 := fun h p _ q _ hpq ↦ regular_localRingHom_of_regular f h p q hpq
    tfae_have 2 → 3 := fun h m _ m' _ hmeq ↦ h m m' hmeq
    tfae_have 3 → 1 := by
      intro h
      let : Algebra R S := f.toAlgebra
      exact ⟨flat_of_flat_localRingHom_maximal f fun m _ m' _ hmeq ↦ (h m m' hmeq).1,
        fun p _ ↦ ⟨p.stacks_isNoetherianRing_fiber _,
          geometricallyRegular_fiber_of_maximal_localizations f h p⟩⟩
    tfae_finish

end

end

end

/-! ### Base change -/

section

section

@[expose] public section

open Algebra
open scoped TensorProduct

universe u v w

/-- The fibre of `C ⊗[B] D` at a prime `P` of an essentially finite type `B`-algebra `D` is
geometrically regular if the fibre of `C` at the contraction of `P` is. -/
private theorem isGeometricallyRegular_fiber_tensorProduct_right
    {B : Type u} {C : Type v} {D : Type w}
    [CommRing B] [CommRing C] [CommRing D] [Algebra B C] [Algebra B D]
    [Algebra.EssFiniteType B D] (P : Ideal D) [P.IsPrime]
    (hg : Algebra.StacksIsGeometricallyRegular (P.comap (algebraMap B D)).ResidueField
      ((P.comap (algebraMap B D)).Fiber C)) :
    let : Algebra D (C ⊗[B] D) := Algebra.TensorProduct.rightAlgebra
    Algebra.StacksIsGeometricallyRegular P.ResidueField (P.Fiber (C ⊗[B] D)) := by
  let : Algebra D (C ⊗[B] D) := Algebra.TensorProduct.rightAlgebra
  let q : Ideal B := P.comap (algebraMap B D)
  have : q.IsPrime := Ideal.IsPrime.comap _
  have : P.LiesOver q := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver q P
  let : Algebra q.ResidueField (q.Fiber C) := Algebra.TensorProduct.leftAlgebra
  let e₁ := Algebra.TensorProduct.congr
    (AlgEquiv.refl : P.ResidueField ≃ₐ[D] P.ResidueField)
    (Algebra.TensorProduct.commRight B D C).symm
  let e₂ := (Algebra.TensorProduct.cancelBaseChange B D P.ResidueField
    P.ResidueField C).trans
    (Algebra.TensorProduct.cancelBaseChange B q.ResidueField P.ResidueField
      P.ResidueField C).symm
  let e : P.Fiber (C ⊗[B] D) ≃ₐ[P.ResidueField]
      P.ResidueField ⊗[q.ResidueField] q.Fiber C :=
    AlgEquiv.ofRingEquiv (f := e₁.toRingEquiv.trans e₂.toRingEquiv) (fun x ↦ by
      change e₂ (e₁ (algebraMap P.ResidueField _ x)) = algebraMap P.ResidueField _ x
      rw [show e₁ (algebraMap P.ResidueField _ x) =
          algebraMap P.ResidueField _ x by
        simp [e₁, Algebra.TensorProduct.algebraMap_apply]]
      exact e₂.commutes x)
  have : Algebra.EssFiniteType q.ResidueField P.ResidueField := by
    have : Algebra.EssFiniteType B P.ResidueField := .comp B D _
    exact .of_comp B _ _
  let : CommRing (P.ResidueField ⊗[q.ResidueField] q.Fiber C) :=
    Algebra.TensorProduct.instCommRing
  have : Algebra.StacksIsGeometricallyRegular P.ResidueField
      (P.ResidueField ⊗[q.ResidueField] q.Fiber C) :=
    Stacks.GeometricallyRegular.SeparableBase.isGeometricallyRegular_tensorProduct
      q.ResidueField P.ResidueField (q.Fiber C)
  exact Algebra.StacksIsGeometricallyRegular.of_algEquiv e.symm

end

end

end

/-! ### Composition -/

section

section

set_option maxRecDepth 4096

open scoped TensorProduct

universe u v w

set_option backward.isDefEq.respectTransparency false in
/-- Regularity ascends along a flat map with regular fibres and Noetherian target. -/
private theorem isRegularRing_of_flat_of_fibers
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing S] [Module.Flat R S] [IsRegularRing R]
    (hfib : ∀ (p : Ideal R) [p.IsPrime], IsRegularRing (p.Fiber S)) :
    IsRegularRing S := by
  rw [isRegularRing_iff]
  intro q hq
  let p : Ideal R := q.comap (algebraMap R S)
  have : p.IsPrime := Ideal.IsPrime.comap _
  have : q.LiesOver p := ⟨rfl⟩
  have hq_mem : q ∈ p.primesOver S := ⟨hq, inferInstance⟩
  let P : PrimeSpectrum (p.Fiber S) :=
    PrimeSpectrum.primesOverOrderIsoFiber R S p ⟨q, hq_mem⟩
  let e : (S ⊗[R] IsLocalRing.ResidueField (Localization.AtPrime p)) ≃ₐ[R] p.Fiber S :=
    Algebra.TensorProduct.comm R S (IsLocalRing.ResidueField (Localization.AtPrime p))
  let q' : Ideal (S ⊗[R] IsLocalRing.ResidueField (Localization.AtPrime p)) :=
    P.asIdeal.comap e.toRingHom
  have : q'.IsPrime := Ideal.IsPrime.comap _
  have hrq : q'.comap
      (algebraMap S (S ⊗[R] IsLocalRing.ResidueField (Localization.AtPrime p))) = q := by
    have hP : P.asIdeal.comap (Algebra.TensorProduct.includeRight
        (R := R) (A := IsLocalRing.ResidueField (Localization.AtPrime p)) (B := S)) = q := by
      have hsymm := (PrimeSpectrum.primesOverOrderIsoFiber R S p).symm_apply_apply ⟨q, hq_mem⟩
      have h1 := PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply_coe
        (R := R) (S := S) (p := p) P
      apply SetLike.ext'
      rw [Ideal.coe_comap, ← h1]
      exact congrArg (fun (x : p.primesOver S) ↦ ((x : Ideal S) : Set S)) hsymm
    have hcomp : e.toRingHom.comp
        (algebraMap S (S ⊗[R] IsLocalRing.ResidueField (Localization.AtPrime p))) =
        (Algebra.TensorProduct.includeRight
          (R := R) (A := IsLocalRing.ResidueField (Localization.AtPrime p))
          (B := S)).toRingHom := by
      ext s
      simp [e]
    change (P.asIdeal.comap e.toRingHom).comap _ = q
    rwa [Ideal.comap_comap, hcomp]
  have : IsRegularRing (p.Fiber S) := hfib p
  have : IsRegularRing (S ⊗[R] IsLocalRing.ResidueField (Localization.AtPrime p)) :=
    IsRegularRing.of_ringEquiv e.symm.toRingEquiv
  have : IsRegularRing (Localization.AtPrime q') :=
    IsRegularRing.stacks_of_isLocalization q'.primeCompl (Localization.AtPrime q')
  have hclosed : IsRegularLocalRing
      ((Localization.AtPrime q) ⧸
        Ideal.map (algebraMap S (Localization.AtPrime q))
          (Ideal.map (algebraMap R S) p)) :=
    IsRegularLocalRing.of_ringEquiv (fibreAlgEquivAux₂ p q' q hrq).toRingEquiv
  let algRpSq : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    (Localization.localRingHom p q (algebraMap R S) rfl).toAlgebra
  have hAM : algebraMap (Localization.AtPrime p) (Localization.AtPrime q) =
      Localization.localRingHom p q (algebraMap R S) rfl := rfl
  have hST : IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q) :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ by
      rw [hAM, Localization.localRingHom_to_map, ← IsScalarTower.algebraMap_apply])
  have hFlat : Module.Flat (Localization.AtPrime p) (Localization.AtPrime q) :=
    inferInstance
  have hLocalHom : IsLocalHom
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) := by
    rw [hAM]
    infer_instance
  have hST2 : IsScalarTower R S (Localization.AtPrime q) :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have hidealeq :
      Ideal.map (algebraMap (Localization.AtPrime p) (Localization.AtPrime q))
          (IsLocalRing.maximalIdeal (Localization.AtPrime p)) =
        Ideal.map (algebraMap S (Localization.AtPrime q))
          (Ideal.map (algebraMap R S) p) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq R (Localization.AtPrime p) (Localization.AtPrime q),
      IsScalarTower.algebraMap_eq R S (Localization.AtPrime q), ← Ideal.map_map]
  rw [← hidealeq] at hclosed
  exact isRegularLocalRing_of_flat_of_regular_closedFibre
    (Localization.AtPrime p) (Localization.AtPrime q)
    (_root_.IsRegularRing.isRegularLocalRing_of_isLocalization p _) hclosed

/-- Fibres of an essentially finite-type base change of a regular map are regular. -/
private theorem isRegularRing_fiber_baseChange_of_essFiniteType
    {B : Type u} {C : Type v} {D : Type*}
    [CommRing B] [CommRing C] [CommRing D] [Algebra B C] [Algebra B D]
    [Algebra.EssFiniteType B D]
    (hg : IsRegularRingHom (algebraMap B C))
    (P : Ideal D) [P.IsPrime] :
    let : Algebra D (C ⊗[B] D) := Algebra.TensorProduct.rightAlgebra
    IsRegularRing (P.Fiber (C ⊗[B] D)) := by
  let : Algebra D (C ⊗[B] D) := Algebra.TensorProduct.rightAlgebra
  have := isGeometricallyRegular_fiber_tensorProduct_right (B := B) (C := C) P
    ((isRegularRingHom_algebraMap_iff.mp hg).2 _).2
  exact IsRegularRing.of_ringEquiv
    ((Algebra.TensorProduct.lid P.ResidueField (P.Fiber (C ⊗[B] D))).toRingEquiv)

/-- Base change of a regular map to an essentially finite-type regular algebra has regular
target when that target is Noetherian. -/
private theorem isRegularRing_baseChange_of_essFiniteType
    {B : Type u} {C : Type v} {D : Type*}
    [CommRing B] [CommRing C] [CommRing D] [Algebra B C] [Algebra B D]
    [Algebra.EssFiniteType B D] [IsRegularRing D] [IsNoetherianRing (C ⊗[B] D)]
    (hg : IsRegularRingHom (algebraMap B C)) :
    IsRegularRing (C ⊗[B] D) := by
  let : Algebra D (C ⊗[B] D) := Algebra.TensorProduct.rightAlgebra
  have : Module.Flat B C := RingHom.flat_algebraMap_iff.mp hg.1
  have : Module.Flat D (C ⊗[B] D) :=
    Module.Flat.of_linearEquiv
      (Algebra.TensorProduct.commRight B D C).symm.toLinearEquiv
  exact isRegularRing_of_flat_of_fibers D (C ⊗[B] D)
    (isRegularRing_fiber_baseChange_of_essFiniteType hg)

set_option backward.isDefEq.respectTransparency false in
/-- The composite of two regular ring homomorphisms is regular if all its fibres are
Noetherian. -/
@[stacks 07QI]
public theorem isRegularRingHom_comp
    {A : Type u} {B : Type v} {C : Type w} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    (hf : IsRegularRingHom f) (hg : IsRegularRingHom g)
    (hNoetherian : ∀ (p : Ideal A) [p.IsPrime],
      let : Algebra A C := (g.comp f).toAlgebra
      IsNoetherianRing (p.Fiber C)) :
    IsRegularRingHom (g.comp f) := by
  let : Algebra A B := f.toAlgebra
  let : Algebra B C := g.toAlgebra
  let : Algebra A C := (g.comp f).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  refine ⟨RingHom.Flat.comp hf.1 hg.1, fun p _ ↦ ⟨hNoetherian p, ?_⟩⟩
  let : Algebra B (p.Fiber B) := Algebra.TensorProduct.rightAlgebra
  have : Algebra.StacksIsGeometricallyRegular p.ResidueField (p.Fiber B) := (hf.2 p).2
  refine ⟨fun K _ _ _ ↦ ?_⟩
  let : CommRing (K ⊗[p.ResidueField] p.Fiber B) :=
    Algebra.TensorProduct.instCommRing
  let : Algebra (p.Fiber B) (K ⊗[p.ResidueField] p.Fiber B) :=
    Algebra.TensorProduct.rightAlgebra
  let hBD : B →+* (K ⊗[p.ResidueField] p.Fiber B) :=
    ((Algebra.TensorProduct.includeRight
        (R := p.ResidueField) (A := K) (B := p.Fiber B)).toRingHom.comp
      (algebraMap B (p.Fiber B)))
  let : Algebra B (K ⊗[p.ResidueField] p.Fiber B) := hBD.toAlgebra
  have : IsRegularRing (K ⊗[p.ResidueField] p.Fiber B) :=
    Algebra.StacksIsGeometricallyRegular.isRegularRing_tensorProduct K
  have : Algebra.EssFiniteType B (p.Fiber B) :=
    (Algebra.EssFiniteType.iff_of_algEquiv
      (Algebra.TensorProduct.commRight A B p.ResidueField)).mp inferInstance
  have : Algebra.EssFiniteType (p.Fiber B)
      (K ⊗[p.ResidueField] p.Fiber B) := by
    let : CommRing (p.Fiber B ⊗[p.ResidueField] K) :=
      Algebra.TensorProduct.instCommRing
    apply (Algebra.EssFiniteType.iff_of_algEquiv
      (Algebra.TensorProduct.commRight p.ResidueField (p.Fiber B) K)).mp
    infer_instance
  have : IsScalarTower B (p.Fiber B) (K ⊗[p.ResidueField] p.Fiber B) :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : Algebra.EssFiniteType B (K ⊗[p.ResidueField] p.Fiber B) := .comp B (p.Fiber B) _
  let : Algebra A K :=
    ((algebraMap p.ResidueField K).comp (algebraMap A p.ResidueField)).toAlgebra
  have : IsScalarTower A p.ResidueField K :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let eDB : (K ⊗[p.ResidueField] p.Fiber B) ≃ₐ[B] B ⊗[A] K :=
    AlgEquiv.ofRingEquiv
      (f := (Algebra.TensorProduct.cancelBaseChange A p.ResidueField K K B).toRingEquiv.trans
        (Algebra.TensorProduct.comm A K B).toRingEquiv) (fun b ↦ by
          change (Algebra.TensorProduct.comm A K B)
            ((Algebra.TensorProduct.cancelBaseChange A p.ResidueField K K B)
              (1 ⊗ₜ[p.ResidueField] (1 ⊗ₜ[A] b))) = b ⊗ₜ[A] 1
          simp)
  let e : (C ⊗[B] (K ⊗[p.ResidueField] p.Fiber B)) ≃+*
      K ⊗[p.ResidueField] p.Fiber C :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : C ≃ₐ[B] C) eDB).toRingEquiv.trans
      ((Algebra.TensorProduct.cancelBaseChange A B C C K).toRingEquiv.trans
        ((Algebra.TensorProduct.comm A C K).toRingEquiv.trans
          (Algebra.TensorProduct.cancelBaseChange A p.ResidueField K K C).symm.toRingEquiv))
  have : IsNoetherianRing (p.Fiber C) := hNoetherian p
  have : IsNoetherianRing (K ⊗[p.ResidueField] p.Fiber C) :=
    isNoetherianRing_tensorProduct_of_essFiniteType
  have : IsNoetherianRing (C ⊗[B] (K ⊗[p.ResidueField] p.Fiber B)) :=
    isNoetherianRing_of_ringEquiv _ e.symm
  have : IsRegularRing (C ⊗[B] (K ⊗[p.ResidueField] p.Fiber B)) :=
    isRegularRing_baseChange_of_essFiniteType hg
  exact IsRegularRing.of_ringEquiv e

end

end

/-! ### Filtered colimits of smooth algebras -/

section

section

set_option maxRecDepth 4096

open CategoryTheory Limits
open scoped TensorProduct

universe u v w

section BaseChange

variable {R : Type u} [CommRing R] {J : Type w} [Category J]
  (K : Type*) [CommRing K] [Algebra R K]

end BaseChange

section Localization

variable {J : Type w} [Category J]
  {F : J ⥤ CommRingCat.{v}} (c : Cocone F) (q : Ideal c.pt) [q.IsPrime]

end Localization

end

end

/-! ### Field extensions -/

section

section

open scoped TensorProduct
open Stacks.GeometricallyReduced.Separability

universe u v

end

end

/-! ### Descent along flat maps surjective on spectra -/

section

section

universe u v w

open TensorProduct

/-- If a composite ring homomorphism is regular and the second homomorphism is flat and
surjective on prime spectra, then the first homomorphism is regular. -/
@[stacks 07NT]
public theorem isRegularRingHom_of_comp_of_flat_of_surjectiveOnSpec
    {A : Type u} {B : Type v} {C : Type w}
    [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    (hgf : IsRegularRingHom (g.comp f))
    (hgflat : g.Flat)
    (hgsurj : Function.Surjective (PrimeSpectrum.comap g)) :
    IsRegularRingHom f := by
  let : Algebra A B := f.toAlgebra
  let : Algebra B C := g.toAlgebra
  let : Algebra A C := (g.comp f).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Flat B C := hgflat
  have : Module.FaithfullyFlat B C := by
    apply Module.FaithfullyFlat.of_comap_surjective
    simpa only [g.algebraMap_toAlgebra] using hgsurj
  have : Module.Flat A C := hgf.1
  refine ⟨Stacks.Flatness.NilpotentFibreCriterion.flat_of_flat_of_faithfullyFlat (R := A) (S := B)
      C, fun p _ ↦ ?_⟩
  have := (hgf.2 p).2
  let : Algebra B (p.Fiber B) := Algebra.TensorProduct.rightAlgebra
  let D := TensorProduct B (p.Fiber B) C
  let e : D ≃ₐ[p.ResidueField] p.Fiber C :=
    Algebra.IsPushout.cancelBaseChangeAlg A p.ResidueField B (p.Fiber B) C
  have : Algebra.StacksIsGeometricallyRegular p.ResidueField D :=
    Algebra.StacksIsGeometricallyRegular.of_algEquiv e.symm
  have hregB : Algebra.StacksIsGeometricallyRegular p.ResidueField (p.Fiber B) :=
    Algebra.StacksIsGeometricallyRegular.of_faithfullyFlat D
  exact ⟨hregB.isNoetherianRing, hregB⟩

end

end

end

namespace Stacks.RegularRingHom

end Stacks.RegularRingHom
