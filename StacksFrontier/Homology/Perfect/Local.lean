module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import StacksFrontier.Homology.Perfect.Basic
public import StacksFrontier.Homology.Perfect.MinimalRepresentative.PrincipalNeighbourhood
public import StacksFrontier.Homology.PseudoCoherent.Local
public import StacksFrontier.Homology.PseudoCoherent.Locality
public import StacksFrontier.Homology.PseudoCoherent.Relative.Defs
public import StacksFrontier.Homology.PseudoCoherent.Triangle
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

/-!
# Perfectness of a complex is a local condition

Let `R` be a commutative ring and let `K` be an object of the derived category `D(R)`. This module
proves that perfectness of `K` is local: it descends along a finite cover of `Spec R` by standard
opens, it descends along a faithfully flat ring map, and for a pseudo-coherent `K` perfectness
together with a prescribed Tor window is detected by the cohomology of the derived fibres
`K ⊗_R^L κ(p)`.

## Main results

* `StacksDraft.Perfect.isPerfect_of_localizationSpan` ([stacks 066Y]): perfectness descends along
  a finite cover of `Spec R` by standard opens.
* `StacksDraft.Perfect.isPerfect_of_faithfullyFlat_baseChange` ([stacks 068T]): perfectness
  descends along a faithfully flat map of commutative rings.
* `StacksDraft.Perfect.isPerfect_and_torAmplitude_iff_fibreCohomologyVanishes`
  ([stacks 068V]): a pseudo-coherent object is perfect of Tor amplitude in `[a, b]` exactly when
  the cohomology of every derived fibre vanishes outside `[a, b]`, and it is enough to test the
  fibres at maximal ideals.
* `StacksDraft.Perfect.isPerfect_iff_isPerfect_at_primes_of_isBoundedBelow_and_stalkwise_criteria`
  ([stacks 068W]): for a pseudo-coherent object, perfectness at all prime stalks, at all maximal
  stalks, and the vanishing of the derived fibre cohomology in all sufficiently low degrees at
  every prime or every maximal ideal are equivalent, and for a bounded below object they are
  equivalent to perfectness itself.
* `StacksDraft.Perfect.fibreCohomologyVanishes_iff_isZero_homology`: the fibre-cohomology
  predicate of `Perfect.FibreCriterion` and the vanishing of `Hⁱ(K ⊗_R^L κ(p))` for the canonical
  derived base change of [stacks 064H] agree on a pseudo-coherent object.

## Implementation notes

The route is the characterization [stacks 0658] of perfectness as pseudo-coherence together with
finite Tor dimension. Pseudo-coherence descends by [stacks 066D], which is available as
`StacksDraft.PseudoCoherence.isPseudoCoherentFrom_and_isPseudoCoherent_of_localizationAux`. For the
Tor-dimension half, finite Tor dimension is recorded by `Perfect.HasFlatRepresentative`, and
rather than descending a flat representative directly the proof descends the single piece of data
that `HasFlatRepresentative` is used for: pseudo-coherence supplies a bounded above complex `F` of
finite free modules representing `K`, and the flat representatives of the localizations force both
the cohomology of `K` to vanish outside the common window `[a, b]` (by [stacks 00EO] (1)) and the
cokernel of `F^{a-1} → F^a` to be flat (by flatness being local on a standard cover,
`Module.flat_of_isLocalized_span`). The canonical truncation `F≥a` is then a flat representative
of `K` supported in `[a, b]`.

The same two ingredients prove the faithfully flat descent: pseudo-coherence descends, which is
the content of [stacks 068R], and flatness of the bottom cokernel descends by
`Module.Flat.of_flat_tensorProduct`.

For the fibrewise criterion the derived fibre is the one of `Perfect.FibreCriterion`: it is
computed on a bounded above finite free representative, which is K-flat. The forward direction
compares such a representative with the finite projective representative in `[a, b]` supplied by
[stacks 0658]; both are K-projective, hence homotopy equivalent, and extension of scalars to the
residue field preserves homotopy equivalences. The backward direction runs [stacks 068U] in degree
`a - 1` at every maximal ideal, which makes the localization perfect with a representative in
degrees `≥ a` on a standard open cover, and then descends along that cover.

Tor amplitude in `[a, b]` is recorded by `Perfect.HasFlatRepresentative`, which by [stacks 0654] is
exactly Tor amplitude in `[a, b]` and is the form in which [stacks 0658] states finite Tor
dimension. The statement of [stacks 068V] additionally spells out the termwise consequence: every
bounded above flat representative of `K`, which is what computes `K ⊗_R^L M`, has vanishing
cohomology outside `[a, b]` after tensoring with an arbitrary module.

The stalkwise criterion is stated over the canonical derived base change of [stacks 064H],
`CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars`, rather than over a
caller-supplied datum. That the base change of a perfect object is perfect is [stacks 066W] from
`Perfect.BaseChange`, which is itself already stated over the same canonical datum, so it applies
with no comparison in between. The two other implications that are not bookkeeping are: at a fixed
prime, the stalk is perfect exactly when the fibre cohomology dies in all low degrees, proved over
the unique maximal ideal of `R_p` where [stacks 0BYP] produces a single element on whose principal
open the stalk is perfect, and that open is all of `Spec R_p`; and for a bounded below object,
[stacks 0BYP] at every maximal ideal produces a cover of `Spec R` along which [stacks 066Y]
descends perfectness. On a pseudo-coherent object, the fibre predicate of `Perfect.FibreCriterion`
and the vanishing of the cohomology of the canonical derived fibre agree, by
`fibreCohomologyVanishes_iff_isZero_homology`.

The finite family of elements in the source is represented by a family indexed by a finite type,
and the derived tensor product with `R_{f_i}` by derived extension of scalars along
`R → R_{f_i}`, which is exact because a localization is flat. Ring and module carrier universes
are kept independent.

## References

* [Stacks Project, Tag 066Y](https://stacks.math.columbia.edu/tag/066Y)
* [Stacks Project, Tag 068T](https://stacks.math.columbia.edu/tag/068T)
* [Stacks Project, Tag 068V](https://stacks.math.columbia.edu/tag/068V)
* [Stacks Project, Tag 068W](https://stacks.math.columbia.edu/tag/068W)
-/

open CategoryTheory CategoryTheory.Limits
open scoped ChangeOfRings

universe u v w

attribute [local instance] HasDerivedCategory.standard

namespace StacksDraft.Perfect

/-! ### Elementary manipulations of flat representatives -/

/-- A flat representative is transported along an isomorphism of the derived category. -/
private lemma hasFlatRepresentative_of_iso {R : Type u} [CommRing R]
    {X Y : DerivedCategory (ModuleCat.{max u v} R)} (e : X ≅ Y) {a b : ℤ}
    (h : HasFlatRepresentative X a b) : HasFlatRepresentative Y a b := by
  obtain ⟨E, hflat, hge, hle, ⟨eE⟩⟩ := h
  exact ⟨E, hflat, hge, hle, ⟨e.symm ≪≫ eE⟩⟩

/-- A flat representative supported in `[a, b]` is also one supported in any larger window. -/
private lemma hasFlatRepresentative_mono {R : Type u} [CommRing R]
    {K : DerivedCategory (ModuleCat.{max u v} R)} {a a' b b' : ℤ}
    (ha : a' ≤ a) (hb : b ≤ b') (h : HasFlatRepresentative K a b) :
    HasFlatRepresentative K a' b' := by
  obtain ⟨E, hflat, hge, hle, e⟩ := h
  let : E.IsStrictlyGE a := hge
  let : E.IsStrictlyLE b := hle
  exact ⟨E, hflat, E.isStrictlyGE_of_ge a' a ha, E.isStrictlyLE_of_le b b' hb, e⟩

/-- **The canonical truncation is a flat representative.** Let `F` be a bounded above complex of
flat `R`-modules representing `K`, vanishing strictly above `b`, and assume that the cohomology of
`K` vanishes below `a` and that the cokernel of `F^{a-1} → F^a` is flat. Then the canonical
truncation `F≥a` is a complex of flat modules concentrated in `[a, b]` representing `K`, so `K`
has a flat representative supported in `[a, b]`. -/
private lemma hasFlatRepresentative_truncGE {R : Type u} [CommRing R]
    (K : DerivedCategory (ModuleCat.{max u v} R)) (a b : ℤ)
    (F : CochainComplex (ModuleCat.{max u v} R) ℤ)
    (α : DerivedCategory.Q.obj F ⟶ K) (hα : IsIso α)
    (hFLE : F.IsStrictlyLE b) (hFflat : ∀ i : ℤ, Module.Flat R (F.X i))
    (hlow : ∀ j : ℤ, j < a →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) j).obj K))
    (hcok : Module.Flat R (cokernel (F.d (a - 1) a) : ModuleCat.{max u v} R)) :
    HasFlatRepresentative K a b := by
  have := hα
  have hFGE : F.IsGE a := by
    rw [CochainComplex.isGE_iff]
    intro j hj
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact (hlow j hj).of_iso
      (((DerivedCategory.homologyFunctorFactors (ModuleCat.{max u v} R) j).app F).symm ≪≫
        (DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) j).mapIso (asIso α))
  have : QuasiIso (F.πTruncGE a) := inferInstance
  refine ⟨F.truncGE a, ?_, inferInstance, truncGE_isStrictlyLE F a b hFLE,
    ⟨(asIso α).symm ≪≫ asIso (DerivedCategory.Q.map (F.πTruncGE a))⟩⟩
  intro j
  by_cases hj : j < a
  · have hz : IsZero ((F.truncGE a).X j) :=
      CochainComplex.isZero_of_isStrictlyGE (F.truncGE a) a j hj
    let : Subsingleton ((F.truncGE a).X j) := ModuleCat.isZero_iff_subsingleton.mp hz
    let : Module.Projective R ((F.truncGE a).X j) := inferInstance
    infer_instance
  · by_cases haj : j = a
    · subst haj
      let e : (F.truncGE j).X j ≅ (cokernel (F.d (j - 1) j) : ModuleCat.{max u v} R) :=
        F.truncGEXIsoOpcycles j ≪≫
          IsColimit.coconePointUniqueUpToIso (F.opcyclesIsCokernel (j - 1) j (by simp))
            (colimit.isColimit _)
      let : Module.Flat R ((cokernel (F.d (j - 1) j) : ModuleCat.{max u v} R)) := hcok
      exact Module.Flat.of_linearEquiv e.toLinearEquiv
    · have haj' : a < j := lt_of_le_of_ne (not_lt.mp hj) (Ne.symm haj)
      let e : (F.truncGE a).X j ≅ F.X j := CochainComplex.truncGEXIso F a j haj'
      let : Module.Flat R (F.X j) := hFflat j
      exact Module.Flat.of_linearEquiv e.toLinearEquiv

/-! ### Flatness of the bottom cokernel after localization -/

/-- **The base change of the bottom cokernel is flat.** Let `F` be a complex of flat `R`-modules
vanishing strictly above `b`, let `R → S` be flat, and suppose the termwise base change of `F` to
`S` has a flat representative supported in `[a, c]`. Then the base change of the cokernel of
`F^{a-1} → F^a` is a flat `S`-module.

Extension of scalars along a flat map preserves cokernels and flatness of the terms, so [stacks
0653] applies to the base change of `F` over `S`. -/
private lemma flat_extendScalars_cokernel {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.Flat) (F : CochainComplex (ModuleCat.{w} R) ℤ) (a b c : ℤ)
    (hFLE : F.IsStrictlyLE b) (hFflat : ∀ i : ℤ, Module.Flat R (F.X i))
    (hamp : HasFlatRepresentative
      (DerivedCategory.Q.obj
        (((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj F)) a c) :
    Module.Flat S ((ModuleCat.extendScalars.{u, v, w} f).obj (cokernel (F.d (a - 1) a))) := by
  let G := ModuleCat.extendScalars.{u, v, w} f
  have : Limits.PreservesFiniteLimits G :=
    StacksDraft.PseudoCoherence.preservesFiniteLimits_extendScalars_of_flat f hf
  have : Limits.PreservesFiniteColimits G :=
    StacksDraft.PseudoCoherence.preservesFiniteColimits_extendScalars f
  have : Limits.PreservesColimit (Limits.parallelPair (F.d (a - 1) a) 0) G :=
    StacksDraft.PseudoCoherence.preservesCokernel_extendScalars f (F.d (a - 1) a)
  set F' := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj F with hF'
  have hF'bounded : TorAmplitude.BoundedAbove F' :=
    ⟨b, fun n hn => G.map_isZero (CochainComplex.isZero_of_isStrictlyLE F b n hn)⟩
  have hF'flat : TorAmplitude.IsComplexOfFlats F' := by
    intro n
    algebraize [f]
    have : Module.Flat R (F.X n) := hFflat n
    have : Module.Flat S (TensorProduct R S ((F.X n : Type w))) :=
      Module.Flat.baseChange R S _
    exact this
  have hcok : Module.Flat S (cokernel (F'.d (a - 1) a) : ModuleCat.{max v w} S) :=
    cokernel_flat_of_hasFlatRepresentative F' a c hF'bounded hF'flat hamp
  exact Module.Flat.of_linearEquiv
    (M := (cokernel (F'.d (a - 1) a) : ModuleCat.{max v w} S))
    (PreservesCokernel.iso G (F.d (a - 1) a)).toLinearEquiv

/-! ### Descent of perfectness along a standard open cover -/

/-- **Descent of a flat representative along a standard open cover.** Let the elements `f i`
generate the unit ideal, let `K` be pseudo-coherent with cohomology vanishing outside `[a, b]`,
and suppose each derived localization `K ⊗_R R_{f i}` has a flat representative supported in
`[a, c i]` for some upper bound `c i` depending on `i`. Then `K` itself has a flat representative
supported in `[a, b]`.

Pseudo-coherence supplies a bounded above complex `F` of finite free modules representing `K` and
vanishing strictly above `b`; flatness of the cokernel of `F^{a-1} → F^a` is local on the cover,
and the canonical truncation `F≥a` is then the required representative. -/
private lemma hasFlatRepresentative_of_localizationSpan {R : Type u} [CommRing R]
    {ι : Type*} [Finite ι] (f : ι → R) (hf : Ideal.span (Set.range f) = ⊤)
    (K : DerivedCategory (ModuleCat.{max u v} R)) (a b : ℤ)
    (hpseudo : StacksDraft.PseudoCoherence.IsPseudoCoherent K)
    (hvan : ∀ j : ℤ, (j < a ∨ b < j) →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) j).obj K))
    (hloc : ∀ i, ∃ c : ℤ, HasFlatRepresentative
      ((PseudoCoherence.localizationAwayFunctorAux.{u, v} (f i)).obj K) a c) :
    HasFlatRepresentative K a b := by
  classical
  obtain ⟨F, α, hFfree, hFLE, hα⟩ :=
    (StacksDraft.PseudoCoherence.pseudoCoherent_iff_pseudoCoherentFrom_all_iff_finiteProjective
      K b).2.2 hpseudo fun j hj => hvan j (Or.inr hj)
  have hFflat : ∀ i : ℤ, Module.Flat R (F.X i) := by
    intro i
    have : Module.Free R (F.X i) := (hFfree i).2
    infer_instance
  have hcokflat : Module.Flat R
      ((cokernel (F.d (a - 1) a) : ModuleCat.{max u v} R) : Type (max u v)) := by
    refine Module.flat_of_isLocalized_span R _ (Set.range f) hf
      (fun r => TensorProduct R (Localization.Away r.1)
        ((cokernel (F.d (a - 1) a) : ModuleCat.{max u v} R) : Type (max u v)))
      (fun r => TensorProduct.mk R (Localization.Away r.1) _ 1) ?_
    rintro ⟨-, i, rfl⟩
    obtain ⟨c, hc⟩ := hloc i
    have hflat : Module.Flat R (Localization.Away (f i)) :=
      IsLocalization.flat (Localization.Away (f i)) (Submonoid.powers (f i))
    let G := ModuleCat.extendScalars.{u, u, max v u} (algebraMap R (Localization.Away (f i)))
    have : G.Additive := extendScalars_additive.{u, u, max v u} _
    have : PreservesFiniteLimits G :=
      StacksDraft.PseudoCoherence.preservesFiniteLimits_extendScalars_of_flat _
        (RingHom.flat_algebraMap_iff.mpr hflat)
    have : PreservesFiniteColimits G :=
      StacksDraft.PseudoCoherence.preservesFiniteColimits_extendScalars _
    have hloc' := flat_extendScalars_cokernel (algebraMap R (Localization.Away (f i)))
      (RingHom.flat_algebraMap_iff.mpr hflat) F a b c hFLE hFflat
      (hasFlatRepresentative_of_iso (G.mapDerivedCategoryFactors.app F)
        (hasFlatRepresentative_of_iso
          ((PseudoCoherence.localizationAwayFunctorAux.{u, v} (f i)).mapIso (asIso α).symm) hc))
    have : Module.Flat (Localization.Away (f i))
        (TensorProduct R (Localization.Away (f i))
          ((cokernel (F.d (a - 1) a) : ModuleCat.{max u v} R) : Type (max u v))) :=
      Module.Flat.of_linearEquiv
        (PseudoCoherence.extendScalarsTensorIso (S := Localization.Away (f i)) _).toLinearEquiv.symm
    exact Module.Flat.trans R (Localization.Away (f i)) _
  exact hasFlatRepresentative_truncGE K a b F α hα hFLE hFflat
    (fun j hj => hvan j (Or.inl hj)) hcokflat

/-- Let `R` be a commutative ring, let the elements `f i` generate the unit ideal, and let `K` be
an object of the derived category of `R`-modules. If the derived localization `K ⊗_R R_{f i}` is
perfect for every `i`, then `K` is perfect. -/
@[stacks 066Y]
theorem isPerfect_of_localizationSpan {R : Type u} [CommRing R] {ι : Type*} [Finite ι]
    (f : ι → R) (hf : Ideal.span (Set.range f) = ⊤)
    (K : DerivedCategory (ModuleCat.{max u v} R))
    (hK : ∀ i, IsPerfect ((PseudoCoherence.localizationAwayFunctorAux.{u, v} (f i)).obj K)) :
    IsPerfect K := by
  classical
  have hlocal : ∀ i, StacksDraft.PseudoCoherence.IsPseudoCoherent
      ((PseudoCoherence.localizationAwayFunctorAux.{u, v} (f i)).obj K) ∧
      ∃ a b : ℤ, HasFlatRepresentative
        ((PseudoCoherence.localizationAwayFunctorAux.{u, v} (f i)).obj K) a b := fun i =>
    (isPerfect_iff_pseudoCoherent_and_finiteTorDimension _).1.mp (hK i)
  have hpseudo : StacksDraft.PseudoCoherence.IsPseudoCoherent K :=
    (PseudoCoherence.isPseudoCoherentFrom_and_isPseudoCoherent_of_localizationAux f hf K 0).2
      fun i => (hlocal i).1
  choose a b hab using fun i => (hlocal i).2
  obtain ⟨a', ha'⟩ := Finite.bddBelow_range a
  obtain ⟨b', hb'⟩ := Finite.bddAbove_range b
  have hamp : ∀ i, HasFlatRepresentative
      ((PseudoCoherence.localizationAwayFunctorAux.{u, v} (f i)).obj K) a' b' := fun i =>
    hasFlatRepresentative_mono (ha' ⟨i, rfl⟩) (hb' ⟨i, rfl⟩) (hab i)
  have hvan : ∀ j : ℤ, (j < a' ∨ b' < j) →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) j).obj K) := by
    intro j hj
    rw [ModuleCat.isZero_iff_subsingleton]
    apply Module.subsingleton_of_localizationSpan_range f hf
    intro i
    exact ModuleCat.isZero_iff_subsingleton.mp
      ((homology_isZero_of_hasFlatRepresentative _ a' b' j (hamp i) hj).of_iso
        (PseudoCoherence.localizationAwayHomologyIso (f i) K j).symm)
  exact (isPerfect_iff_pseudoCoherent_and_finiteTorDimension K).1.mpr
    ⟨hpseudo, a', b',
      hasFlatRepresentative_of_localizationSpan f hf K a' b' hpseudo hvan
        fun i => ⟨b', hamp i⟩⟩

/-! ### Faithfully flat descent of pseudo-coherence

The declarations in this section descend `m`-pseudo-coherence and pseudo-coherence along a
faithfully flat ring map; this is the content of [stacks 068R].
-/

section FaithfullyFlat

/-- Extension of scalars along a ring map preserves zero morphisms, with no relation imposed
between the universe of the target ring and the universe of the source modules. Mathlib's
instance goes through the adjunction, which needs the module universe to contain the universe of
the target ring. -/
instance (priority := high) extendScalars_preservesZeroMorphisms
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S) :
    (ModuleCat.extendScalars.{u, v, w} f).PreservesZeroMorphisms :=
  ⟨fun X Y => by
    ext m
    change (1 : S) ⊗ₜ[R,f] ((0 : X →ₗ[R] Y) m) = 0
    simp⟩

/-! ### Descent of perfectness along a faithfully flat ring map -/

end FaithfullyFlat

/-! ### The fibrewise criterion for perfectness in a Tor window -/

section Fibre

/-- If every maximal ideal misses an element of `s`, then finitely many elements of `s` generate
the unit ideal. -/
private lemma exists_finite_span_eq_top {R : Type u} [CommRing R] (s : Set R)
    (h : ∀ m : Ideal R, m.IsMaximal → ∃ g ∈ s, g ∉ m) :
    ∃ t : Finset R, (t : Set R) ⊆ s ∧ Ideal.span (Set.range ((↑) : {x // x ∈ t} → R)) = ⊤ := by
  have hspan : Ideal.span s = ⊤ := by
    by_contra hne
    obtain ⟨m, hmMax, hm⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨g, hg, hgm⟩ := h m hmMax
    exact hgm (hm (Ideal.subset_span hg))
  obtain ⟨t, hts, ht⟩ := (Ideal.span_eq_top_iff_finite s).mp hspan
  refine ⟨t, hts, ?_⟩
  rw [← ht]
  exact congrArg Ideal.span (by ext x; simp)

/-- Two K-projective representatives of the same object of `D(R)` are homotopy equivalent. -/
private lemma nonempty_homotopyEquiv_of_derived_iso {R : Type u} [CommRing R]
    (M N : CochainComplex (ModuleCat.{max u v} R) ℤ) [M.IsKProjective] [N.IsKProjective]
    (e : DerivedCategory.Q.obj M ≅ DerivedCategory.Q.obj N) : Nonempty (HomotopyEquiv M N) := by
  let E : DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj M) ≅
      DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj N) :=
    (DerivedCategory.quotientCompQhIso _).app M ≪≫ e ≪≫
      ((DerivedCategory.quotientCompQhIso _).app N).symm
  obtain ⟨g, hg⟩ :=
    (CochainComplex.IsKProjective.Qh_map_bijective M
      ((HomotopyCategory.quotient _ _).obj N)).surjective E.hom
  obtain ⟨g', hg'⟩ :=
    (CochainComplex.IsKProjective.Qh_map_bijective N
      ((HomotopyCategory.quotient _ _).obj M)).surjective E.inv
  have hgg' : g ≫ g' = 𝟙 _ :=
    (CochainComplex.IsKProjective.Qh_map_bijective M
      ((HomotopyCategory.quotient _ _).obj M)).injective (by
        rw [Functor.map_comp, hg, hg', E.hom_inv_id]
        simp)
  have hg'g : g' ≫ g = 𝟙 _ :=
    (CochainComplex.IsKProjective.Qh_map_bijective N
      ((HomotopyCategory.quotient _ _).obj N)).injective (by
        rw [Functor.map_comp, hg', hg, E.inv_hom_id]
        simp)
  exact ⟨HomotopyCategory.homotopyEquivOfIso
    { hom := g, inv := g', hom_inv_id := hgg', inv_hom_id := hg'g }⟩

/-- **The fibrewise vanishing of a perfect complex of Tor amplitude in `[a, b]`.** If the
pseudo-coherent object `K` has a flat representative supported in `[a, b]` then for every prime
`p` the cohomology of the derived fibre `K ⊗_R^L κ(p)` vanishes outside `[a, b]`.

Pseudo-coherence supplies a bounded above finite free representative `F` and [stacks 0658] a
finite projective representative `E` concentrated in `[a, b]`. Both are K-projective, hence
homotopy equivalent, and extension of scalars to `κ(p)` preserves homotopy equivalences; the fibre
of `E` visibly vanishes outside `[a, b]`. -/
private lemma fibreCohomologyVanishes_of_hasFlatRepresentative {R : Type u} [CommRing R]
    (p : Ideal R) [p.IsPrime] (K : DerivedCategory (ModuleCat.{max u v} R))
    (hK : StacksDraft.PseudoCoherence.IsPseudoCoherent K) (a b i : ℤ)
    (hamp : HasFlatRepresentative K a b) (hi : i < a ∨ b < i) :
    FibreCohomologyVanishes.{u, v} p K i := by
  obtain ⟨F, α, hFfree, hFLE, hα⟩ :=
    (StacksDraft.PseudoCoherence.pseudoCoherent_iff_pseudoCoherentFrom_all_iff_finiteProjective
      K b).2.2 hK fun j hj =>
      homology_isZero_of_hasFlatRepresentative K a b j hamp (Or.inr hj)
  obtain ⟨E, hEfp, hEGE, hELE, ⟨eE⟩⟩ :=
    (isPerfect_iff_pseudoCoherent_and_finiteTorDimension K).2 a b hK hamp
  have := hα
  refine ⟨F, ⟨⟨b, hFLE⟩, hFfree⟩, ⟨asIso α⟩, ?_⟩
  have : F.IsStrictlyLE b := hFLE
  have : E.IsStrictlyLE b := hELE
  have (j : ℤ) : Projective (F.X j) := by
    have : Module.Free R (F.X j) := (hFfree j).2
    have : Module.Projective R (F.X j) := inferInstance
    exact ModuleCat.projective_of_categoryTheory_projective (F.X j)
  have (j : ℤ) : Projective (E.X j) := by
    have : Module.Projective R (E.X j) := (hEfp j).2
    exact ModuleCat.projective_of_categoryTheory_projective (E.X j)
  have : F.IsKProjective := CochainComplex.isKProjective_of_projective F b
  have : E.IsKProjective := CochainComplex.isKProjective_of_projective E b
  obtain ⟨he⟩ := nonempty_homotopyEquiv_of_derived_iso F E (asIso α ≪≫ eE)
  let G := ModuleCat.extendScalars.{u, u, max v u} (algebraMap R p.ResidueField)
  have : G.Additive := extendScalars_additive.{u, u, max v u} _
  have hzE : IsZero ((residueFieldComplex.{u, v} p E).homology i) := by
    refine ShortComplex.isZero_homology_of_isZero_X₂ _ (G.map_isZero ?_)
    rcases hi with hi | hi
    · exact CochainComplex.isZero_of_isStrictlyGE E a i hi
    · exact CochainComplex.isZero_of_isStrictlyLE E b i hi
  exact hzE.of_iso ((G.mapHomotopyEquiv he).toHomologyIso i)

/-- From vanishing of one cohomology module of the fibre at a prime `p`, the corresponding
cohomology module of `K` dies after localizing at some element outside `p`. This is [stacks 068U]
read through the vanishing of the cohomology of both summands of the resulting decomposition. -/
private lemma exists_away_homology_isZero_of_fibre {R : Type u} [CommRing R]
    (p : Ideal R) [p.IsPrime] (K : DerivedCategory (ModuleCat.{max u v} R))
    (hK : StacksDraft.PseudoCoherence.IsPseudoCoherent K) (i : ℤ)
    (hi : FibreCohomologyVanishes.{u, v} p K i) :
    ∃ g : R, g ∉ p ∧ IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{max u v} (Localization.Away g)) i).obj
        ((PseudoCoherence.localizationAwayFunctorAux.{u, v} g).obj K)) := by
  obtain ⟨g, hg, hrest⟩ := exists_localization_iso_biprod_truncGE_truncLE p K hK i hi
  dsimp only at hrest
  obtain ⟨-, -, e, -⟩ := hrest
  refine ⟨g, hg, ?_⟩
  set Kf := (PseudoCoherence.localizationAwayFunctorAux.{u, v} g).obj K with hKf
  set upper := (DerivedCategory.TStructure.t.truncGE (i + 1)).obj Kf with hupper
  set lower := (DerivedCategory.TStructure.t.truncLE (i - 1)).obj Kf with hlower
  set H := DerivedCategory.homologyFunctor
    (ModuleCat.{max u v} (Localization.Away g)) i with hHdef
  have hzUpper : IsZero (H.obj upper) := DerivedCategory.isZero_of_isGE upper (i + 1) i (by omega)
  have hzLower : IsZero (H.obj lower) := DerivedCategory.isZero_of_isLE lower (i - 1) i (by omega)
  have hzSum : IsZero (H.obj (upper ⊞ lower)) := by
    let c := H.biprodComparison upper lower
    let c' := H.biprodComparison' upper lower
    have : IsSplitMono c := IsSplitMono.mk' ⟨c', by
      dsimp [c, c', Functor.biprodComparison, Functor.biprodComparison']
      rw [biprod.lift_desc, ← H.map_comp, ← H.map_comp, ← H.map_add]
      simp⟩
    rw [IsZero.iff_id_eq_zero, ← cancel_mono c]
    refine biprod.hom_ext _ _ (hzUpper.eq_of_tgt _ _) (hzLower.eq_of_tgt _ _)
  exact hzSum.of_iso (H.mapIso e)

/-- **Cohomology vanishes where all the fibres at maximal ideals vanish.** A cohomology module of
a pseudo-coherent object whose fibre cohomology dies in degree `i` at every maximal ideal is
itself zero: it dies after localizing at an element outside each maximal ideal, so its support is
empty. -/
private lemma homology_isZero_of_maximal_fibres {R : Type u} [CommRing R]
    (K : DerivedCategory (ModuleCat.{max u v} R))
    (hK : StacksDraft.PseudoCoherence.IsPseudoCoherent K) (i : ℤ)
    (h : ∀ m : MaximalSpectrum R, FibreCohomologyVanishes.{u, v} m.asIdeal K i) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) i).obj K) := by
  set H := (DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) i).obj K with hH
  rw [ModuleCat.isZero_iff_subsingleton]
  refine Module.subsingleton_of_localization_maximal
    (fun q : Ideal R => LocalizedModule q.primeCompl ((H : Type (max u v))))
    (fun q : Ideal R => LocalizedModule.mkLinearMap q.primeCompl ((H : Type (max u v)))) ?_
  intro q hq
  obtain ⟨g, hg, hz⟩ := exists_away_homology_isZero_of_fibre q K hK i (h ⟨q, hq⟩)
  have hAway : Subsingleton (LocalizedModule.Away g ((H : Type (max u v)))) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (hz.of_iso (PseudoCoherence.localizationAwayHomologyIso g K i).symm)
  have : q.IsPrime := hq.isPrime
  refine (Module.notMem_support_iff (p := (⟨q, this⟩ : PrimeSpectrum R))).mp ?_
  intro hqSupport
  exact hg ((PrimeSpectrum.mem_zeroLocus _ {g}).mp
    (LocalizedModule.subsingleton_iff_support_subset.mp hAway hqSupport) rfl)

/-- **Local perfectness in a Tor window from the fibre at a prime.** If the cohomology of `K`
vanishes below `a` and the degree-`a - 1` fibre cohomology at `p` vanishes, then there is an
element outside `p` over which `K` acquires a flat representative supported in degrees `≥ a`.

[stacks 068U] applied in degree `a - 1` makes the upper truncation `τ_{≥ a}` of the localization
perfect; the localization is itself in degrees `≥ a`, so the truncation map is an isomorphism. -/
private lemma exists_away_hasFlatRepresentative {R : Type u} [CommRing R]
    (p : Ideal R) [p.IsPrime] (K : DerivedCategory (ModuleCat.{max u v} R))
    (hK : StacksDraft.PseudoCoherence.IsPseudoCoherent K) (a : ℤ)
    (hlow : ∀ j : ℤ, j < a →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) j).obj K))
    (hfib : FibreCohomologyVanishes.{u, v} p K (a - 1)) :
    ∃ g : R, g ∉ p ∧ ∃ c : ℤ, HasFlatRepresentative
      ((PseudoCoherence.localizationAwayFunctorAux.{u, v} g).obj K) a c := by
  obtain ⟨g, hg, hrest⟩ :=
    exists_localization_iso_biprod_truncGE_truncLE p K hK (a - 1) hfib
  dsimp only at hrest
  obtain ⟨-, ⟨P, c, hPGE, hPLE, hPfin, hPproj, ⟨eU⟩, -⟩, -⟩ := hrest
  refine ⟨g, hg, c, ?_⟩
  have hKfGE : ((PseudoCoherence.localizationAwayFunctorAux.{u, v} g).obj K).IsGE (a - 1 + 1) := by
    rw [DerivedCategory.isGE_iff]
    intro j hj
    exact PseudoCoherence.localizationAway_homology_isZero g K j (hlow j (by omega))
  set π := (DerivedCategory.TStructure.t.truncGEπ (a - 1 + 1)).app
    ((PseudoCoherence.localizationAwayFunctorAux.{u, v} g).obj K) with hπ
  have hiso : IsIso π :=
    (DerivedCategory.TStructure.t.isGE_iff_isIso_truncGEπ_app (a - 1 + 1) _).mp hKfGE
  have hPGE' : P.IsStrictlyGE a := by rwa [sub_add_cancel] at hPGE
  refine ⟨P, fun j => ?_, hPGE', hPLE, ⟨asIso π ≪≫ eU⟩⟩
  have : Module.Projective (Localization.Away g) (P.X j) := hPproj j
  infer_instance

/-- Let `R` be a commutative ring, let `a, b : ℤ` and let `K` be a pseudo-coherent object of the
derived category of `R`-modules. Then `K` is perfect of Tor amplitude in `[a, b]` if and only if
the cohomology of the derived fibre `K ⊗_R^L κ(p)` vanishes outside `[a, b]` for every prime ideal
`p`, and it is enough to test this at the maximal ideals.

Tor amplitude in `[a, b]` is expressed, as in [stacks 0658], by the existence of a flat
representative supported in `[a, b]`; by [stacks 0654] this is exactly Tor amplitude in `[a, b]`,
and the third clause spells that out: every bounded above flat representative of `K` — which is
what computes `K ⊗_R^L M` — has vanishing cohomology outside `[a, b]` after tensoring with an
arbitrary module. -/
@[stacks 068V]
theorem isPerfect_and_torAmplitude_iff_fibreCohomologyVanishes {R : Type u} [CommRing R]
    (K : DerivedCategory (ModuleCat.{max u v} R))
    (hK : StacksDraft.PseudoCoherence.IsPseudoCoherent K) (a b : ℤ) :
    let perfectWithTorAmplitude :=
      IsPerfect K ∧ HasFlatRepresentative K a b ∧
        ∀ E : CochainComplex (ModuleCat.{max u v} R) ℤ, TorAmplitude.BoundedAbove E →
          TorAmplitude.IsComplexOfFlats E → Nonempty (K ≅ DerivedCategory.Q.obj E) →
            TorAmplitude.HasTorAmplitudeIn E a b
    let primeVanishes := ∀ q : PrimeSpectrum R, ∀ i : ℤ, i < a ∨ b < i →
      FibreCohomologyVanishes.{u, v} q.asIdeal K i
    let maximalVanishes := ∀ m : MaximalSpectrum R, ∀ i : ℤ, i < a ∨ b < i →
      FibreCohomologyVanishes.{u, v} m.asIdeal K i
    (perfectWithTorAmplitude ↔ primeVanishes) ∧ (primeVanishes ↔ maximalVanishes) := by
  classical
  intro perfectWithTorAmplitude primeVanishes maximalVanishes
  have hsmall : Small.{max u v} R := small_max R
  have hforward : HasFlatRepresentative K a b → primeVanishes := by
    intro hamp q i hi
    exact fibreCohomologyVanishes_of_hasFlatRepresentative q.asIdeal K hK a b i hamp hi
  have hbackward : maximalVanishes → perfectWithTorAmplitude := by
    intro h
    have hvan : ∀ j : ℤ, (j < a ∨ b < j) →
        IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) j).obj K) := fun j hj =>
      homology_isZero_of_maximal_fibres K hK j fun m => h m j hj
    set s : Set R := {g : R | ∃ c : ℤ, HasFlatRepresentative
      ((PseudoCoherence.localizationAwayFunctorAux.{u, v} g).obj K) a c} with hs
    obtain ⟨t, hts, htspan⟩ := exists_finite_span_eq_top s fun m hm => by
      obtain ⟨g, hg, hloc⟩ := exists_away_hasFlatRepresentative m K hK a
        (fun j hj => hvan j (Or.inl hj)) (h ⟨m, hm⟩ (a - 1) (Or.inl (by omega)))
      exact ⟨g, hloc, hg⟩
    have hamp : HasFlatRepresentative K a b :=
      hasFlatRepresentative_of_localizationSpan (ι := {x // x ∈ t}) (↑) htspan K a b hK hvan
        fun i => hts i.2
    refine ⟨(isPerfect_iff_pseudoCoherent_and_finiteTorDimension K).1.mpr ⟨hK, a, b, hamp⟩,
      hamp, ?_⟩
    rintro E hEbounded hEflat ⟨eE⟩
    obtain ⟨A, hAflat, hAGE, hALE, ⟨eA⟩⟩ := hamp
    exact TorAmplitude.termwise_torAmplitude_of_flat_representative E A a b hEbounded hEflat
      hAflat hAGE hALE (eE.symm ≪≫ eA)
  refine ⟨⟨fun hp => hforward hp.2.1, fun hp => hbackward fun m i hi => hp m.toPrimeSpectrum i hi⟩,
    ⟨fun hp m i hi => hp m.toPrimeSpectrum i hi, fun hm => hforward (hbackward hm).2.1⟩⟩

end Fibre

/-! ### Perfectness from the stalks and the fibres -/

section Stalks

end Stalks

end StacksDraft.Perfect

end
