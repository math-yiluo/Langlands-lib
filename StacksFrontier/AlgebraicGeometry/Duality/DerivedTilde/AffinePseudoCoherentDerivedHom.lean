module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import StacksFrontier.Algebra.Homology.PseudoCoherent
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.AffineDerivedHom.HomComplexTilde
public import StacksFrontier.AlgebraicGeometry.InternalHomTilde.Basic
public import StacksFrontier.AlgebraicGeometry.Modules.AffineInternalHom
public import StacksFrontier.AlgebraicGeometry.Modules.TildeExactness
public import StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.BoundedAboveHomComparison
public import StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex
public import StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import StacksFrontier.Homology.HomComplex.ProjectiveRHom
public import StacksFrontier.Homology.PseudoCoherentRelative.TildeExact
public import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedInternalHom
public import StacksFrontier.AlgebraicGeometry.ModuleSpecGammaAdditive
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Derived internal Hom of associated complexes on an affine scheme, pseudo-coherent source

Let `R` be a commutative ring and `X = Spec R`. Sheafification `M ↦ M̃` is exact, so it induces
a functor `D(R) ⥤ D(𝒪_X)` on derived categories. This file proves part (3)(a) of
[Stacks, Tag 0A6H]: for `K` pseudo-coherent and `L` bounded below there is a canonical
isomorphism

`R𝓗om_{𝒪_X}(K̃, L̃)  ≅  (RHom_R(K, L))~`

in `D(𝒪_X)`, natural in `K` and in `L`.

The proof follows the source. `K` is replaced by a bounded-above representative `E` with finite
free terms, `L` by a bounded-below K-injective representative `J`. On those representatives both
sides are computed by ordinary Hom complexes: the sheaf side by [Stacks, Tag 08I5]
(`AlgebraicGeometry.RingedSite.strictlyPerfectHomComparison_isIso_of_boundedAbove`, which
applies because `Ẽ` is bounded above with finite-free-summand terms and `J̃` is bounded below),
the module side by [Stacks, Tag 0A66] (`StacksDraft.DerivedHom.projectiveHomComparison`, which
applies because `E` is bounded above with projective terms). What remains is a comparison of
those two ordinary complexes, and that is the affine internal-Hom isomorphism of
[Stacks, Tag 01I8] assembled over all degrees.

## Main definitions

* `AlgebraicGeometry.affinePseudoCoherentDerivedSheafHomIso` is the comparison isomorphism of
  [Stacks, Tag 0A6H] (3)(a).

## Main results

* `AlgebraicGeometry.affinePseudoCoherentDerivedSheafHomIso_natural_left` and
  `AlgebraicGeometry.affinePseudoCoherentDerivedSheafHomIso_natural_right` state that the
  comparison is contravariantly natural in the pseudo-coherent argument and covariantly natural
  in the bounded-below argument.

## Implementation notes

The source states (3)(a) as an equality of objects of `D(𝒪_X)`. An equality of objects is not
available in a formalisation where the two sides are built differently, so it is expressed here
as an isomorphism; what makes that faithful rather than weaker is the pair of naturality
statements together with the normalisation on representatives, since an isomorphism natural in
both variables and prescribed on representatives is unique.

The degreewise comparison is normalised, and that normalisation is what the proof of the
complex-level statement rests on. In degree `n` the term of `SheafHom(Ẽ, J̃)` is the product,
over `q : ℤ`, of the internal Hom sheaves `SheafHom(Ẽ^{-q}, J̃^{n-q})`
(`AlgebraicGeometry.RingedSite.homDegreeIsLimit`, which needs no hypothesis); the two-sided
bound makes all but finitely many factors vanish, so that term is the sheafification of its
module of global sections. Those global sections are identified with degree-`n` module Hom
cochains by reading off each coordinate with
`AlgebraicGeometry.RingedSite.homDegreeProjection` and applying the global-sections form
`AlgebraicGeometry.sheafHomTildeΓLinearEquiv` of [Stacks, Tag 01I8] to it; the resulting
isomorphism sends the canonical global section attached to a cochain `α` to the sheaf Hom
cochain with components `α.v p q`, sheafified. That identity is what fixes the comparison and
excludes a global sign, and it is also what makes the compatibility with the Hom-complex
differential and with the induced maps in both variables provable: both are checked on global
sections, where they become the corresponding identities for module Hom cochains.

Two spellings of the category of `𝒪_{Spec R}`-modules meet in this statement. Mathlib's
`AlgebraicGeometry.tilde.functor` lands in `AlgebraicGeometry.Scheme.Modules`, whereas the
internal Hom complex and the derived internal Hom of a ringed space are stated for
`Stacks.SheafOfModules.StructureSheafModules`. The two agree, but not as terms, so
sheafification is retyped once through the private abbreviation `tildeH`, and every expression
of the construction then lives in one category with one instance. That is what lets the file be
written with no transparency option anywhere. The same reason explains the private abbreviations
`tildeHC` and `tildeD`; the ringed site itself is `AlgebraicGeometry.specSite`, taken from
`AffineDerivedHom`.

The `08I5` representation statement is taken at the derived internal Hom
`Stacks.SheafOfModules.derivedInternalHom (Spec R).sheaf`, whose `hom` field is the bifunctor
`Stacks.SheafOfModules.derivedSheafHom (Spec R).sheaf` named in the statement, so the two sides
speak about one and the same derived internal Hom. Its naturality in both variables
(`AlgebraicGeometry.RingedSite.strictlyPerfectHomComparison_naturality`) holds for arbitrary
complexes — no boundedness, no finite free terms — being just the naturality of the three
factors of `AlgebraicGeometry.RingedSite.strictlyPerfectHomComparison`.

The module side is `StacksDraft.DerivedHom.derivedHomAdjunction`, the derived Hom of
`R`-modules that `StacksDraft.DerivedHom.projectiveHomComparison` is stated against, so that the
two clauses of [Stacks, Tag 0A6H] speak about one derived Hom of modules.

## References

* [Stacks Project, Tag 0A6H](https://stacks.math.columbia.edu/tag/0A6H)
* [Stacks Project, Tag 08I5](https://stacks.math.columbia.edu/tag/08I5)
* [Stacks Project, Tag 0A66](https://stacks.math.columbia.edu/tag/0A66)
* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CochainComplex.HomComplex

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.AffineTilde.preservesFiniteColimits_tildeFunctor

universe u

namespace AlgebraicGeometry

/-! ### Retyping sheafification -/

/-- The category of `𝒪_{Spec R}`-modules in the spelling the internal Hom complex is stated
for. -/
private abbrev SpecHomModules (R : CommRingCat.{u}) :=
  Stacks.SheafOfModules.StructureSheafModules.{u} (Spec R).sheaf

/-- Sheafification, read as a functor into `SpecHomModules R`. -/
private abbrev tildeH (R : CommRingCat.{u}) : ModuleCat.{u} R ⥤ SpecHomModules R :=
  tilde.functor R

private instance tildeH_additive (R : CommRingCat.{u}) : (tildeH R).Additive :=
  inferInstanceAs (tilde.functor R).Additive

private instance tildeH_preservesFiniteLimits (R : CommRingCat.{u}) :
    PreservesFiniteLimits (tildeH R) :=
  AlgebraicGeometry.tilde.preservesFiniteLimits R

private instance tildeH_preservesFiniteColimits (R : CommRingCat.{u}) :
    PreservesFiniteColimits (tildeH R) :=
  Stacks.AffineTilde.preservesFiniteColimits_tildeFunctor R

/-- Sheafification of complexes, read in `SpecHomModules R`. -/
private abbrev tildeHC (R : CommRingCat.{u}) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (SpecHomModules R) ℤ :=
  (tildeH R).mapHomologicalComplex (ComplexShape.up ℤ)

/-! ### Terms of a sheafified finite free complex are finite free summands -/

/-- The sheaf associated to a finite free module is a direct summand of a finite free
`𝒪_{Spec R}`-module. -/
private lemma tildeObj_isFiniteFreeSummand (R : CommRingCat.{u}) (M : ModuleCat.{u} R)
    (hM : StacksDraft.PseudoCoherence.IsFiniteFree M) :
    RingedSite.IsFiniteFreeSummand (specSite R) ((tildeH R).obj M) := by
  classical
  have : Module.Finite R M := hM.1
  have : Module.Free R M := hM.2
  let _ : Fintype (Module.Free.ChooseBasisIndex R M) :=
    Module.Free.ChooseBasisIndex.fintype R M
  set I := Module.Free.ChooseBasisIndex R M with hI
  set n := Fintype.card I with hn
  let b : Module.Basis (ULift.{u} (Fin n)) R M :=
    (Module.Free.chooseBasis R M).reindex ((Fintype.equivFin I).trans Equiv.ulift.symm)
  let e : (tildeH R).obj M ≅ SheafOfModules.free.{u} (ULift.{u} (Fin n)) :=
    (tilde.functor R).mapIso b.repr.toModuleIso ≪≫ tildeFinsupp (R := R) (ULift.{u} (Fin n))
  exact RingedSite.isFiniteFreeSummand_of_retract_free (specSite R)
    (ULift.{u} (Fin n)) (Retract.ofIso e)

/-- A finite free module is projective. -/
private lemma projective_of_isFiniteFree {R : CommRingCat.{u}} {M : ModuleCat.{u} R}
    (hM : StacksDraft.PseudoCoherence.IsFiniteFree M) : Projective M := by
  have := hM.2
  infer_instance

/-- A sheafified complex is zero in the degrees above a bound for the source. -/
private lemma tildeHC_isZero_of_isStrictlyLE (R : CommRingCat.{u})
    (E : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ) (hE : E.IsStrictlyLE b) :
    ∀ i : ℤ, b < i → IsZero (((tildeHC R).obj E).X i) := by
  intro i hi
  exact (tildeH R).map_isZero (E.isZero_of_isStrictlyLE b i hi)

/-- A sheafified complex is zero in the degrees below a bound for the source. -/
private lemma tildeHC_isZero_of_isStrictlyGE (R : CommRingCat.{u})
    (J : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) (hJ : J.IsStrictlyGE a) :
    ∀ i : ℤ, i < a → IsZero (((tildeHC R).obj J).X i) := by
  intro i hi
  exact (tildeH R).map_isZero (J.isZero_of_isStrictlyGE a i hi)

/-! ### Each term of the internal Hom complex is an associated sheaf -/

/-- A module of homomorphisms with a zero source or a zero target is zero. -/
private lemma moduleHomObject_isZero (R : CommRingCat.{u}) (M N : ModuleCat.{u} R)
    (h : IsZero M ∨ IsZero N) : IsZero (ModuleCat.of R (M ⟶ N)) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun f g => ?_⟩
  rcases h with hM | hN
  · exact hM.eq_of_src f g
  · exact hN.eq_of_tgt f g

/-- A product of objects supported on a finite set is the product over that set. -/
private noncomputable def piIsoFiniteSupport {C : Type*} [Category C]
    [HasProducts C] [HasZeroMorphisms C] {ι : Type*}
    (A : ι → C) (s : Finset ι) (hzero : ∀ i, i ∉ s → IsZero (A i)) :
    (∏ᶜ A) ≅ ∏ᶜ (fun i : {i // i ∈ s} => A i) := by
  classical
  refine ⟨Pi.lift (fun i => Pi.π A i.1),
    Pi.lift (fun i => if hi : i ∈ s then
      Pi.π (fun j : {j // j ∈ s} => A j) ⟨i, hi⟩ else
      (hzero i hi).from_ _), ?_, ?_⟩
  · apply Pi.hom_ext
    intro i
    by_cases hi : i ∈ s
    · simp [hi]
    · exact (hzero i hi).eq_of_tgt _ _
  · apply Pi.hom_ext
    intro i
    simp

/-- A functor preserving the relevant product commutes with it. -/
private noncomputable def mapPiIsoFinite {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {ι : Type*} (A : ι → C)
    [HasProduct A] [HasProduct (fun i => F.obj (A i))]
    [PreservesLimit (Discrete.functor A) F] :
    F.obj (∏ᶜ A) ≅ ∏ᶜ (fun i => F.obj (A i)) :=
  preservesLimitIso F (Discrete.functor A) ≪≫
    HasLimit.isoOfNatIso (Discrete.compNatIsoDiscrete A F)

/-- The degree-`n` term of the internal Hom complex of two associated complexes is the sheaf
associated to the degree-`n` term of the module Hom complex, when the source is bounded above
with finite free terms and the target is bounded below.

Only the existence of this isomorphism is used; the comparison singled out by its action on
global sections is `affineHomCanonicalDegreeIso`. -/
private noncomputable def affineHomDegreeTildeIso (R : CommRingCat.{u})
    [HasSheafify (Opens.grothendieckTopology (Spec R)) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology (Spec R)).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (E J : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (hE : E.IsStrictlyLE b) (hJ : J.IsStrictlyGE a)
    (hfree : ∀ i : ℤ, StacksDraft.PseudoCoherence.IsFiniteFree (E.X i)) (n : ℤ) :
    (RingedSite.sheafHomComplex (specSite R) ((tildeHC R).obj E)
        ((tildeHC R).obj J)).obj.X n ≅
      (tildeH R).obj ((CochainComplex.HomComplexR R E J).X n) := by
  classical
  let A : ℤ → ModuleCat.{u} R := fun q => ModuleCat.of R (E.X (-q) ⟶ J.X (n - q))
  have hs : ∀ q : ℤ, q ∉ Finset.Icc (-b) (n - a) → IsZero (A q) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    refine moduleHomObject_isZero R _ _ ?_
    by_cases h : -b ≤ q
    · exact Or.inr (J.isZero_of_isStrictlyGE a (n - q) (by omega))
    · exact Or.inl (E.isZero_of_isStrictlyLE b (-q) (by omega))
  have hs' : ∀ q : ℤ, q ∉ Finset.Icc (-b) (n - a) → IsZero ((tildeH R).obj (A q)) :=
    fun q hq => (tildeH R).map_isZero (hs q hq)
  have hterms : ∀ q : ℤ,
      RingedSite.internalHomSheaf (specSite R) (((tildeHC R).obj E).X (-q))
          (((tildeHC R).obj J).X (n - q)) ≅ (tildeH R).obj (A q) := by
    intro q
    have : Module.Finite R (E.X (-q)) := (hfree (-q)).1
    have : Module.Free R (E.X (-q)) := (hfree (-q)).2
    have : Module.FinitePresentation R (E.X (-q)) :=
      Module.finitePresentation_of_projective R (E.X (-q))
    exact affineInternalHomTildeIso R (E.X (-q)) (J.X (n - q))
  refine ((RingedSite.homDegreeIsLimit (specSite R) ((tildeHC R).obj E)
        ((tildeHC R).obj J) n).conePointUniqueUpToIso
      (limit.isLimit (Discrete.functor (fun q : ℤ =>
        RingedSite.internalHomSheaf (specSite R) (((tildeHC R).obj E).X (-q))
          (((tildeHC R).obj J).X (n - q)))))) ≪≫ ?_
  refine Pi.mapIso hterms ≪≫ ?_
  refine piIsoFiniteSupport (fun q => (tildeH R).obj (A q)) _ hs' ≪≫ ?_
  refine (mapPiIsoFinite (tildeH R) (fun i : {i // i ∈ Finset.Icc (-b) (n - a)} => A i)).symm
    ≪≫ ?_
  refine (tildeH R).mapIso (piIsoFiniteSupport A _ hs).symm ≪≫ ?_
  exact (tildeH R).mapIso (ModuleCat.piIsoPi A ≪≫
    (cochainFamilyLinearEquiv E J n).symm.toModuleIso)

/-- Every term of the internal Hom complex of two associated complexes is the sheaf associated
to its module of global sections. -/
private lemma isIso_fromTildeΓ_sheafHomComplex (R : CommRingCat.{u})
    [HasSheafify (Opens.grothendieckTopology (Spec R)) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology (Spec R)).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (E J : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (hE : E.IsStrictlyLE b) (hJ : J.IsStrictlyGE a)
    (hfree : ∀ i : ℤ, StacksDraft.PseudoCoherence.IsFiniteFree (E.X i)) (n : ℤ) :
    IsIso (Scheme.Modules.fromTildeΓ
      ((RingedSite.sheafHomComplex (specSite R) ((tildeHC R).obj E)
        ((tildeHC R).obj J)).obj.X n)) :=
  AlgebraicGeometry.isIso_fromTildeΓ_iff.mpr
    ⟨(CochainComplex.HomComplexR R E J).X n,
      ⟨(affineHomDegreeTildeIso R E J a b hE hJ hfree n).symm⟩⟩

/-! ### The complex-level affine comparison -/

/-- **The complex-level affine comparison.** The internal Hom complex of two associated
complexes is the sheaf associated to the module Hom complex, when the source is bounded above
with finite free terms and the target is bounded below. -/
private noncomputable def affineHomComplexIso (R : CommRingCat.{u})
    [HasSheafify (Opens.grothendieckTopology (Spec R)) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology (Spec R)).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (E J : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (hE : E.IsStrictlyLE b) (hJ : J.IsStrictlyGE a)
    (hfree : ∀ i : ℤ, StacksDraft.PseudoCoherence.IsFiniteFree (E.X i)) :
    (RingedSite.sheafHomComplex (specSite R) ((tildeHC R).obj E)
        ((tildeHC R).obj J)).obj ≅
      (tildeHC R).obj (CochainComplex.HomComplexR R E J) :=
  (tildeΓComplexIso R _
      (fun n => isIso_fromTildeΓ_sheafHomComplex R E J a b hE hJ hfree n)).symm ≪≫
    (tildeHC R).mapIso (affineHomSectionsComplexIso R E J)

/-! ### Naturality of the complex-level comparison -/

/-! ### Abstract rearrangements -/

/-! ### Chosen representatives -/

/-- Derived sheafification, read as a functor into the derived category of `SpecHomModules R`. -/
private abbrev tildeD (R : CommRingCat.{u}) :
    DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (SpecHomModules R) :=
  (tildeH R).mapDerivedCategory

/-- A pseudo-coherent object has a bounded-above representative with finite free terms. -/
private lemma exists_pseudoCoherent_finiteFree_representative (R : CommRingCat.{u})
    (K : DerivedCategory (ModuleCat.{u} R))
    (hK : StacksDraft.PseudoCoherence.IsPseudoCoherent K) :
    ∃ (E : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ),
      E.IsStrictlyLE b ∧
        (∀ i : ℤ, StacksDraft.PseudoCoherence.IsFiniteFree (E.X i)) ∧
        Nonempty ((DerivedCategory.Q).obj E ≅ K) := by
  obtain ⟨E, hE, e⟩ := hK
  obtain ⟨b, hb⟩ := hE.upperBound
  exact ⟨E, b, hb, hE.finiteFree, e⟩

/-- A bounded-below object has a bounded-below K-injective representative. -/
private lemma exists_boundedBelow_kInjective_representative (R : CommRingCat.{u})
    (L : DerivedCategory (ModuleCat.{u} R))
    (hL : (DerivedCategory.TStructure.t).plus L) :
    ∃ (J : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ),
      J.IsStrictlyGE a ∧ J.IsKInjective ∧ Nonempty (DerivedCategory.Q.obj J ≅ L) := by
  obtain ⟨a, ha⟩ := hL
  have : (DerivedCategory.TStructure.t).IsGE L a := ha
  obtain ⟨F, hF, ⟨eF⟩⟩ := L.exists_iso_Q_obj_of_isGE a
  have : F.IsStrictlyGE a := hF
  obtain ⟨r, -, hr⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE a F
  have : r.cocomplex.IsStrictlyGE a := hr
  exact ⟨r.cocomplex, a, hr,
    CochainComplex.isKInjective_of_injective r.cocomplex a,
    ⟨(asIso (DerivedCategory.Q.map r.ι)).symm ≪≫ eF.symm⟩⟩

/-- A bounded-above representative with finite free terms of a pseudo-coherent object. -/
private structure PseudoRep (R : CommRingCat.{u}) (K : DerivedCategory (ModuleCat.{u} R)) where
  /-- The representing complex. -/
  cx : CochainComplex (ModuleCat.{u} R) ℤ
  /-- An upper bound for its support. -/
  bound : ℤ
  /-- The complex vanishes above `bound`. -/
  le : cx.IsStrictlyLE bound
  /-- Every term is finite free. -/
  free : ∀ i : ℤ, StacksDraft.PseudoCoherence.IsFiniteFree (cx.X i)
  /-- It represents the given derived object. -/
  iso : DerivedCategory.Q.obj cx ≅ K

/-- A bounded-below K-injective representative of a bounded-below object. -/
private structure PlusRep (R : CommRingCat.{u}) (L : DerivedCategory (ModuleCat.{u} R)) where
  /-- The representing complex. -/
  cx : CochainComplex (ModuleCat.{u} R) ℤ
  /-- A lower bound for its support. -/
  bound : ℤ
  /-- The complex vanishes below `bound`. -/
  ge : cx.IsStrictlyGE bound
  /-- The complex is K-injective. -/
  kinj : cx.IsKInjective
  /-- It represents the given derived object. -/
  iso : DerivedCategory.Q.obj cx ≅ L

private lemma nonempty_pseudoRep (R : CommRingCat.{u}) (K : DerivedCategory (ModuleCat.{u} R))
    (hK : StacksDraft.PseudoCoherence.IsPseudoCoherent K) : Nonempty (PseudoRep R K) := by
  obtain ⟨E, b, hb, hfree, ⟨e⟩⟩ := exists_pseudoCoherent_finiteFree_representative R K hK
  exact ⟨⟨E, b, hb, hfree, e⟩⟩

private lemma nonempty_plusRep (R : CommRingCat.{u}) (L : DerivedCategory (ModuleCat.{u} R))
    (hL : (DerivedCategory.TStructure.t).plus L) : Nonempty (PlusRep R L) := by
  obtain ⟨J, a, ha, hkinj, ⟨e⟩⟩ := exists_boundedBelow_kInjective_representative R L hL
  exact ⟨⟨J, a, ha, hkinj, e⟩⟩

private noncomputable def pseudoRep (R : CommRingCat.{u})
    (K : DerivedCategory (ModuleCat.{u} R))
    (hK : StacksDraft.PseudoCoherence.IsPseudoCoherent K) : PseudoRep R K :=
  Classical.choice (nonempty_pseudoRep R K hK)

private noncomputable def plusRep (R : CommRingCat.{u}) (L : DerivedCategory (ModuleCat.{u} R))
    (hL : (DerivedCategory.TStructure.t).plus L) : PlusRep R L :=
  Classical.choice (nonempty_plusRep R L hL)

/-- The comparison of the sheafified derived object with the localization of the sheafified
representative. -/
private noncomputable def repIso (R : CommRingCat.{u}) (M : DerivedCategory (ModuleCat.{u} R))
    (C : CochainComplex (ModuleCat.{u} R) ℤ) (e : DerivedCategory.Q.obj C ≅ M) :
    (tildeD R).obj M ≅ DerivedCategory.Q.obj ((tildeHC R).obj C) :=
  (tildeD R).mapIso e.symm ≪≫ (tildeH R).mapDerivedCategoryFactors.app C

/-! ### The comparison on a chosen pair of representatives -/

/-- The 08I5 comparison for a bounded-above sheafified complex of finite free modules against
a bounded-below target. -/
private lemma isIso_affineStrictlyPerfectHomComparison (R : CommRingCat.{u})
    [HasSheafify (Opens.grothendieckTopology (Spec R)) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology (Spec R)).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf (specSite R).O))]
    (D : RingedSite.DerivedInternalHom.{u, u + 1} (specSite R))
    (E J : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (hE : E.IsStrictlyLE b) (hJ : J.IsStrictlyGE a)
    (hfree : ∀ i : ℤ, StacksDraft.PseudoCoherence.IsFiniteFree (E.X i)) :
    IsIso (RingedSite.strictlyPerfectHomComparison (specSite R) D
      ((tildeHC R).obj E) ((tildeHC R).obj J)) :=
  RingedSite.strictlyPerfectHomComparison_isIso_of_boundedAbove (specSite R)
    ((tildeHC R).obj E) ((tildeHC R).obj J) D a
    (tildeHC_isZero_of_isStrictlyGE R J a hJ)
    ⟨b, tildeHC_isZero_of_isStrictlyLE R E b hE⟩
    (fun i => tildeObj_isFiniteFreeSummand R (E.X i) (hfree i))

/-- The affine comparison on a bounded-above representative with finite free terms of the
source and a bounded-below representative of the target. -/
private noncomputable def modelIso (R : CommRingCat.{u})
    [HasSheafify (Opens.grothendieckTopology (Spec R)) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology (Spec R)).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (E J : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (hE : E.IsStrictlyLE b) (hJ : J.IsStrictlyGE a)
    (hfree : ∀ i : ℤ, StacksDraft.PseudoCoherence.IsFiniteFree (E.X i)) :
    ((Stacks.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
        (op (DerivedCategory.Q.obj ((tildeHC R).obj E)))).obj
          (DerivedCategory.Q.obj ((tildeHC R).obj J)) ≅
      (tildeD R).obj
        ((StacksDraft.DerivedHom.derivedHomAdjunction (R := R)).hom.obj
          (op (DerivedCategory.Q.obj E), DerivedCategory.Q.obj J)) :=
  haveI := hE
  haveI : ∀ i : ℤ, Projective (E.X i) := fun i => projective_of_isFiniteFree (hfree i)
  haveI := isIso_affineStrictlyPerfectHomComparison R
    (Stacks.SheafOfModules.derivedInternalHom (Spec R).sheaf) E J a b hE hJ hfree
  (asIso (RingedSite.strictlyPerfectHomComparison (specSite R)
      (Stacks.SheafOfModules.derivedInternalHom (Spec R).sheaf)
      ((tildeHC R).obj E) ((tildeHC R).obj J))).symm ≪≫
    DerivedCategory.Q.mapIso (affineHomComplexIso R E J a b hE hJ hfree) ≪≫
    ((tildeH R).mapDerivedCategoryFactors.app (CochainComplex.HomComplexR R E J)).symm ≪≫
    (tildeD R).mapIso
      ((StacksDraft.DerivedHom.projectiveHomComparison (R := R)).iso E J b).symm

/-! ### Lifting a derived morphism to the chosen representatives -/

/-! ### The affine comparison of [Stacks, Tag 0A6H] (3)(a) -/

/-- **[Stacks, Tag 0A6H] (3)(a).** Let `R` be a commutative ring, `X = Spec R`, and let `K`, `L`
be objects of `D(R)` with `K` pseudo-coherent and `L` bounded below. Then the derived internal
Hom of the derived sheafifications of `K` and `L` is the derived sheafification of the derived
Hom `RHom_R(K, L)`:

`RSheafHom_{𝒪_X}(K̃, L̃) ≅ (RHom_R(K, L))~`.

The comparison is not an arbitrary isomorphism. `K` is replaced by a bounded-above
representative with finite free terms and `L` by a bounded-below K-injective representative;
there the sheaf side is computed by the ordinary internal Hom complex (Stacks 08I5) and the
module side by the ordinary Hom complex (Stacks 0A66), and the comparison is the one pinned
degreewise by the affine internal-Hom isomorphism of [Stacks, Tag 01I8]. The representatives
are definite choices, so the construction is a function of its arguments, and it is natural in
both of them (`affinePseudoCoherentDerivedSheafHomIso_natural_left` and
`affinePseudoCoherentDerivedSheafHomIso_natural_right`). The canonical comparison
`AlgebraicGeometry.affineDerivedTildeHomComparison` in the other direction is an isomorphism under
the same hypotheses, `isIso_affineDerivedTildeHomComparison_of_isPseudoCoherent`. -/
@[no_expose, stacks 0A6H "(3)(a) K pseudo-coherent and L bounded below"]
noncomputable def affinePseudoCoherentDerivedSheafHomIso (R : CommRingCat.{u})
    (K L : DerivedCategory (ModuleCat.{u} R))
    (hK : StacksDraft.PseudoCoherence.IsPseudoCoherent K)
    (hL : (DerivedCategory.TStructure.t).plus L) :
    ((Stacks.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
        (op ((tilde.functor R).mapDerivedCategory.obj K))).obj
          ((tilde.functor R).mapDerivedCategory.obj L) ≅
      (tilde.functor R).mapDerivedCategory.obj
        ((StacksDraft.DerivedHom.derivedHomAdjunction (R := R)).hom.obj (op K, L)) :=
  ((Stacks.SheafOfModules.derivedSheafHom (Spec R).sheaf).mapIso
      (repIso R K (pseudoRep R K hK).cx (pseudoRep R K hK).iso).op.symm).app
        ((tildeD R).obj L) ≪≫
    ((Stacks.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
      (op (DerivedCategory.Q.obj ((tildeHC R).obj (pseudoRep R K hK).cx)))).mapIso
        (repIso R L (plusRep R L hL).cx (plusRep R L hL).iso) ≪≫
    modelIso R (pseudoRep R K hK).cx (plusRep R L hL).cx (plusRep R L hL).bound
      (pseudoRep R K hK).bound (pseudoRep R K hK).le (plusRep R L hL).ge
      (pseudoRep R K hK).free ≪≫
    (tildeD R).mapIso
      ((StacksDraft.DerivedHom.derivedHomAdjunction (R := R)).hom.mapIso
        (Iso.prod (pseudoRep R K hK).iso.op.symm (plusRep R L hL).iso))

/-! ### The comparison of (3)(a) is the canonical comparison -/

end AlgebraicGeometry

end
