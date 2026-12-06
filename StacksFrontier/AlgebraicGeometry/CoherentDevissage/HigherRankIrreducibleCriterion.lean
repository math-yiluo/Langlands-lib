module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
public import StacksFrontier.AlgebraicGeometry.CoherentDevissage.IdealPushforwardCriterion
public import StacksFrontier.AlgebraicGeometry.CoherentSubquotients.Basic
public import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.IdealPowerSupport
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Support
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CoherentAdicPro
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.IdealPowerQuotient
public import StacksFrontier.AlgebraicGeometry.StalkBridge.Basic
public import StacksFrontier.AlgebraicGeometry.IrreducibleDevissage.GenericIdealPushforward
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.Defs
public import StacksFrontier.AlgebraicGeometry.PushforwardCoherent
import StacksFrontier.AlgebraicGeometry.ReflexiveExtensionGate.Basic
public import StacksFrontier.AlgebraicGeometry.RegularImmersion.Basic
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.EmbeddedPointStep
public import StacksFrontier.Topology.Sheaves.ClosedImmersion.AbelianPushforwardExact

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The higher-rank devissage criterion over one irreducible closed subset

[Stacks, Tag 01YL] refines the criterion of [Stacks, Tag 01YG] to modules supported inside one
irreducible closed subset `Z₀` of a Noetherian scheme `X`, with generic point `ξ`. Its
hypotheses on a property `P` of coherent modules are

1. `P` is stable under extensions: in a short exact sequence of coherent modules, if the two
   outer terms have `P` then so does the middle one;
2. `P` descends from a nonempty finite direct sum: if `P` holds for a sum of `r` copies of `F`
   with `r ≥ 1`, then `P` holds for `F`;
3. `P` holds for the direct image of every quasi-coherent sheaf of ideals on every integral
   closed subscheme strictly inside `Z₀`;
4. there is one coherent `G` with support exactly `Z₀`, with `G_ξ` annihilated by the maximal
   ideal of the local ring at `ξ`, and such that for every quasi-coherent sheaf of ideals `J`
   with `J_ξ` the whole local ring there is a quasi-coherent `G' ⊆ J·G` with `G'_ξ = G_ξ` for
   which `P` holds.

The conclusion is that `P` holds for every coherent module on `X` whose support is contained in
`Z₀`. The proof is the source's: condition (1) propagates `P` along a finite filtration, which
with (3) and the filtration of [Stacks, Tag 01YF] — consumed through the criterion of
[Stacks, Tag 01YG] applied to "`P`, or the support is not inside `Z₀`" — settles every module
supported strictly inside `Z₀`; [Stacks, Tag 01YE] embeds a direct image `i_*(ℐ^{⊕r})` of an
ideal on the integral subscheme carried by `Z₀` into `G` isomorphically near `ξ`; shrinking `ℐ`
to `ℐ'`, the quotient is killed by a power of the ideal cutting out its support by
[Stacks, Tag 01Y9], so (4)(c) produces `G'` inside that power multiple of `G` and inside
`i_*((ℐ')^{⊕r})`, whence `P` for `i_*((ℐ')^{⊕r})` by (1) and for `i_*ℐ'` by (2); intersecting an
arbitrary ideal with `ℐ` transfers `P` to every `i_*ℐ''`; and [Stacks, Tag 01YG] finishes.

## Main results

* `Stacks.AlgebraicGeometry.HigherRankIrreducibleDevissage.property_irreducible_higher_rank`:
  **[Stacks, Tag 01YL]**, in the corrected form described below.
* `Stacks.AlgebraicGeometry.HigherRankIrreducibleDevissage.hasIrreducibleHigherRankCriterion`:
  the same statement in the form the library already consumes it,
  `Stacks.AlgebraicGeometry.Tag01YMHigherRank.HasIrreducibleHigherRankCriterion`, which until now
  was carried as an open hypothesis by every downstream use of this tag.

## Implementation notes

**The correction: `P` is also assumed for the zero module, and the source statement is false
without it.** The theorem below carries `hzero : P (⊤_ X.Modules)`, which the source's list of
four conditions does not contain and does not imply. The conclusion is asserted for every
coherent module whose support is contained in `Z₀`, and the zero module is one; the source's own
proof covers it by the filtration of [Stacks, Tag 01YF], which for the zero module has no steps
at all, so `P` on the zero module has to come from the hypotheses. Condition (1) only ever
concludes about the middle term of a sequence whose outer terms already have `P`, so it cannot
produce it; condition (2) applied to the zero module is circular; and condition (3) is vacuous
exactly when `Z₀` has no integral closed subscheme strictly inside it, that is when `Z₀` is a
single closed point. For such a `Z₀` — take `X` the spectrum of a field and `Z₀` its one point —
the property `fun F => ¬ IsZero F` satisfies (1), (2), (3) vacuously and (4) with `G` the
structure sheaf, and fails for the zero module, whose support is contained in `Z₀`. The same
correction is already carried by the statements of the companion tags [Stacks, Tag 01YG] and
[Stacks, Tag 01YI], for the same reason, and by the library's own restatement of this tag in
`StacksFrontier/AlgebraicGeometry/HigherRank/Basic.lean`. The `stacks` attribute records it.

**Even where `Z₀` is not a point the hypothesis cannot be dropped here.** Condition (3) applied
to the zero ideal on a proper integral closed subscheme gives `P` for a direct image that is a
zero object, but `P` is an arbitrary predicate on modules, not an isomorphism-invariant one, and
transporting it to the terminal object is exactly what needs `hzero` together with (1).

**Clause (4)(c) asks only for a quasi-coherent subsheaf, as the source does.** The statement
attached to the tag and the library's own restatement in
`StacksFrontier/AlgebraicGeometry/HigherRank/Basic.lean` both demand that the subsheaf `G'` inside
`J·G` be coherent, which is a stronger demand on the user of the criterion and so a weaker theorem.
Coherence is not needed as a hypothesis: `G'` is a submodule
of the coherent `G` on a Noetherian scheme, so
`Stacks.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_mono` derives it from quasi-coherence.
`hasIrreducibleHigherRankCriterion` therefore has to weaken its input before applying the theorem
below, which is where that one line goes.

**The local `implicit_reducible` attributes are what keeps the proofs free of transparency
options.** `X.Modules` carries two category instances — its own and the one inherited from
`SheafOfModules X.ringCatSheaf` — and a stalk is written both as `TopCat.Presheaf.stalk` and as
a value of `TopCat.Presheaf.stalkFunctor`; the spellings are definitionally equal only after
unfolding `TopCat.Sheaf`, `Scheme.Modules`, its category instance, `Scheme.Modules.presheaf` and
`Scheme.Modules.pushforward`. Declaring those locally implicit-reducible makes the rewrites
match, as in [Stacks, Tag 01YH]'s file.

## References

* [Stacks Project, Tag 01Y9](https://stacks.math.columbia.edu/tag/01Y9)
* [Stacks Project, Tag 01YE](https://stacks.math.columbia.edu/tag/01YE)
* [Stacks Project, Tag 01YF](https://stacks.math.columbia.edu/tag/01YF)
* [Stacks Project, Tag 01YG](https://stacks.math.columbia.edu/tag/01YG)
* [Stacks Project, Tag 01YL](https://stacks.math.columbia.edu/tag/01YL)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Opposite

universe u

namespace Stacks.AlgebraicGeometry.HigherRankIrreducibleDevissage

attribute [local implicit_reducible] TopCat.Presheaf.stalk TopCat.Presheaf.stalkFunctor
attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules
attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules.Hom
attribute [local instance_reducible] TopCat.Sheaf

/-- Alias of `Stacks.AlgebraicGeometry.CoherentDevissage.supp_subset_of_mono`. -/
private alias supp_of_mono := Stacks.AlgebraicGeometry.CoherentDevissage.supp_subset_of_mono

/-- An epimorphism of sheaves of modules is locally surjective as a morphism of the underlying
sheaves of abelian groups. -/
lemma isLocallySurjective_toSheaf_of_epi
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}}
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {M N : SheafOfModules.{u} R} (f : M ⟶ N) [Epi f] :
    Presheaf.IsLocallySurjective J ((SheafOfModules.toSheaf R).map f).hom := by
  have : PreservesColimit (span f f) (SheafOfModules.toSheaf R) := by
    let L := PresheafOfModules.sheafification (R := R) (𝟙 R.obj)
    let adj := PresheafOfModules.sheafificationAdjunction (R := R) (𝟙 R.obj)
    let Rt := SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
    let K : WalkingSpan ⥤ PresheafOfModules R.obj := span f f ⋙ Rt
    have : PreservesColimit K (L ⋙ SheafOfModules.toSheaf R) :=
      preservesColimit_of_natIso K
        (PresheafOfModules.sheafificationCompToSheaf (R := R) (𝟙 R.obj)).symm
    let e : span f f ≅ K ⋙ L :=
      (Functor.rightUnitor (span f f)).symm ≪≫
        Functor.isoWhiskerLeft (span f f) (asIso adj.counit).symm ≪≫
        (Functor.associator (span f f) Rt L).symm
    have : PreservesColimit (K ⋙ L) (SheafOfModules.toSheaf R) :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves L (colimit.isColimit K))
        (isColimitOfPreserves (L ⋙ SheafOfModules.toSheaf R) (colimit.isColimit K))
    exact preservesColimit_of_iso_diagram (SheafOfModules.toSheaf R) e.symm
  have := preserves_epi_of_preservesColimit (SheafOfModules.toSheaf R) f
  exact (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat
    ((SheafOfModules.toSheaf R).map f)).mpr inferInstance

/-- An epimorphism of modules on a scheme is surjective on the stalk at every point. -/
lemma epi_stalk_surjective {X : Scheme.{u}} {F G : X.Modules}
    (f : F ⟶ G) [Epi f] (x : X) :
    Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor Ab x).map
      (Scheme.Modules.Hom.mapPresheaf f))) := by
  have hloc : Presheaf.IsLocallySurjective (Opens.grothendieckTopology (TopCat.of X))
      ((SheafOfModules.toSheaf X.ringCatSheaf).map f).hom :=
    @isLocallySurjective_toSheaf_of_epi (Opens (TopCat.of X)) _
      (Opens.grothendieckTopology (TopCat.of X)) X.ringCatSheaf _ _ F G f ‹Epi f›
  exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp hloc x

/-- The target of an epimorphism is supported inside the support of its source. -/
theorem supp_of_epi {X : Scheme.{u}} {F G : X.Modules} (f : F ⟶ G)
    [Epi f] : SheafOfModules.supp G ⊆ SheafOfModules.supp F := by
  intro x hx
  have hG : Nontrivial (G.presheaf.stalk x) :=
    (SheafOfModules.mem_supp_iff_nontrivial_stalk G x).mp hx
  by_contra hF
  have hFsub : Subsingleton (F.presheaf.stalk x) := not_nontrivial_iff_subsingleton.mp
    fun h => hF ((SheafOfModules.mem_supp_iff_nontrivial_stalk F x).mpr h)
  have hsurj := epi_stalk_surjective f x
  have hGsub : Subsingleton (G.presheaf.stalk x) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨c, hc⟩ := hsurj (a - b)
    rw [hFsub.elim c 0] at hc
    have hdiff : (0 : G.presheaf.stalk x) = a - b := by simpa using hc
    exact sub_eq_zero.mp hdiff.symm
  exact (not_nontrivial_iff_subsingleton.mpr hGsub) hG

/-- The direct image of a module along a closed immersion is supported inside the image of that
immersion: off the image the stalk of the direct image vanishes. -/
theorem supp_pushforward_subset_range {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (F : Z.Modules) :
    SheafOfModules.supp ((Scheme.Modules.pushforward i).obj F) ⊆ Set.range i.base := by
  intro x hx
  by_contra hxrange
  have hzero : IsZero (TopCat.Presheaf.stalk
      ((closedInclusionPushforward (TopCat.of Z) (TopCat.of X) i.base).obj
        ((SheafOfModules.toSheaf Z.ringCatSheaf).obj F)).1 x) :=
    closedInclusion_pushforward_stalk_isZero_of_not_mem_range
      (TopCat.of Z) (TopCat.of X) i.base i.isClosedEmbedding
      ((SheafOfModules.toSheaf Z.ringCatSheaf).obj F) x hxrange
  have hzero' : IsZero ((show TopCat.Presheaf Ab.{u} (TopCat.of X) from
      ((Scheme.Modules.pushforward i).obj F).val.presheaf).stalk x) := hzero
  obtain ⟨a, ha⟩ := hx
  exact ha ((AddCommGrpCat.subsingleton_of_isZero hzero').elim a 0)

section

/-- **Coherent modules on a scheme form a weak Serre class**: they are stable under kernels,
cokernels, biproducts and extensions. -/
local instance isWeakSerreClass_isCoherent {X : Scheme.{u}} :
    ObjectProperty.IsWeakSerreClass (fun M : X.Modules => M.IsCoherent) := by
  have h : (fun M : X.Modules => M.IsCoherent) =
      fun M : X.Modules => Stacks.SheafOfModules.IsCoherent M :=
    funext fun M => propext (ProperMapping.isCoherent_iff M)
  rw [h]
  exact @Stacks.SheafOfModules.coherentModules_isWeakSerreClass
    (TopCat.of X) _ X.ringCatSheaf

/-- The cokernel of a morphism of coherent modules is coherent. -/
lemma coherent_cokernel {X : Scheme.{u}} {F G : X.Modules}
    (f : F ⟶ G) (hF : F.IsCoherent) (hG : G.IsCoherent) :
    (cokernel f).IsCoherent :=
  (show ObjectProperty X.Modules from fun M => M.IsCoherent).prop_cokernel f hF hG

/-- The terminal module on a scheme is coherent, being a zero object. -/
lemma coherent_terminal (X : Scheme.{u}) : (⊤_ X.Modules).IsCoherent :=
  (show ObjectProperty X.Modules from fun M => M.IsCoherent).prop_of_isZero
    (IsTerminal.isZero terminalIsTerminal)

/-- A quasi-coherent ideal of the structure sheaf of a scheme of finite type over a locally
Noetherian scheme is coherent. -/
private lemma isCoherent_ideal_of_quasicoherent {X Z : Scheme.{u}} [IsLocallyNoetherian X]
    (i : Z ⟶ X) [LocallyOfFiniteType i] (H : (SheafOfModules.unit Z.ringCatSheaf).Submodule)
    [H.toSheafOfModules.IsQuasicoherent] : H.toSheafOfModules.IsCoherent := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  have : (SheafOfModules.unit Z.ringCatSheaf).IsCoherent :=
    CoherenceCriteria.structureSheaf_isCoherent Z
  have : Mono H.ι := SheafOfModules.Submodule.instMonoι H
  exact CoherentSubquotients.isCoherent_of_mono H.ι

private theorem coherent_pushforward_ideal {X Z : Scheme.{u}} [IsLocallyNoetherian X]
    (i : Z ⟶ X) [IsClosedImmersion i]
    (H : (SheafOfModules.unit Z.ringCatSheaf).Submodule)
    [H.toSheafOfModules.IsQuasicoherent] :
    ((Scheme.Modules.pushforward i).obj H.toSheafOfModules).IsCoherent :=
  have := isCoherent_ideal_of_quasicoherent i H
  PushforwardCoherent.pushforward_isCoherent_of_isFinite i H.toSheafOfModules

/-- A morphism of modules which restricts to an isomorphism over an open `U` is an isomorphism
on the stalk at every point of `U`. -/
lemma stalk_isIso_of_restrict_isIso {X : Scheme.{u}}
    {F G : X.Modules} (f : F ⟶ G) (U : X.Opens) (x : X) (hx : x ∈ U)
    [IsIso ((Scheme.Modules.restrictFunctor U.ι).map f)] :
    IsIso ((TopCat.Presheaf.stalkFunctor Ab x).map
      (Scheme.Modules.Hom.mapPresheaf f)) :=
  (NatIso.isIso_map_iff (Scheme.Modules.restrictStalkNatIso U.ι (⟨x, hx⟩ : U)) f).mp
    (by dsimp only [Functor.comp_map]; infer_instance)

/-- The structure sheaf of an integral scheme is supported everywhere: the germ of `1` at any
point is nonzero. -/
lemma unit_mem_supp {Z : Scheme.{u}} [IsIntegral Z] (x : Z) :
    x ∈ SheafOfModules.supp (SheafOfModules.unit Z.ringCatSheaf) := by
  let O : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
  refine ⟨O.presheaf.germ ⊤ x (by trivial) (1 : Γ(Z, ⊤)), ?_⟩
  intro h
  have h' : O.presheaf.germ ⊤ x (by trivial) (1 : Γ(Z, ⊤)) =
      O.presheaf.germ ⊤ x (by trivial) (0 : Γ(Z, ⊤)) :=
    h.trans (map_zero _).symm
  obtain ⟨W, hxW, k, l, hW⟩ := O.presheaf.germ_eq x (by trivial) (by trivial)
    (1 : Γ(Z, ⊤)) (0 : Γ(Z, ⊤)) h'
  have : Nonempty W := ⟨⟨x, hxW⟩⟩
  change (Z.presheaf.map k.op) 1 = (Z.presheaf.map l.op) 0 at hW
  simp at hW

/-- A zero module has empty support. -/
lemma supp_eq_empty_of_isZero {X : Scheme.{u}} {F : X.Modules}
    (hF : IsZero F) : SheafOfModules.supp F = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  let T := Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x
  have hz : IsZero (T.obj F) := T.map_isZero hF
  obtain ⟨s, hs⟩ := hx
  exact hs ((AddCommGrpCat.subsingleton_of_isZero hz).elim s 0)

/-- If a morphism is surjective on the stalk at `x` and the target is supported at `x`, then so
is the source. -/
lemma mem_supp_of_stalk_surjective {X : Scheme.{u}} {F G : X.Modules}
    (f : F ⟶ G) (x : X)
    (hf : Function.Surjective (((TopCat.Presheaf.stalkFunctor Ab x).map
      (Scheme.Modules.Hom.mapPresheaf f)).hom))
    (hx : x ∈ SheafOfModules.supp G) : x ∈ SheafOfModules.supp F := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hf s
  refine ⟨t, fun h => hs ?_⟩
  rw [← ht, h]
  exact map_zero _

/-- A direct image along a closed immersion is supported at `i x` exactly when the module is
supported at `x`, the comparison map of stalks being an isomorphism. -/
lemma mem_supp_pushforward_iff {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (F : Z.Modules) (x : Z) :
    i x ∈ SheafOfModules.supp ((Scheme.Modules.pushforward i).obj F) ↔
      x ∈ SheafOfModules.supp F := by
  let a := TopCat.Presheaf.stalkPushforward Ab.{u} i.base F.presheaf x
  have : IsIso a :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
      (C := Ab.{u}) i.isClosedEmbedding.isInducing F.presheaf x
  have ha := (AddCommGrpCat.mono_iff_injective a).mp (IsIso.mono_of_iso a)
  have ha' := (AddCommGrpCat.epi_iff_surjective a).mp (IsIso.epi_of_iso a)
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨a.hom s, fun h => hs (ha (h.trans (map_zero _).symm))⟩
  · rintro ⟨s, hs⟩
    obtain ⟨t, ht⟩ := ha' s
    refine ⟨t, fun h => hs ?_⟩
    rw [← ht, h]
    exact map_zero _

private lemma isZero_coproduct {C : Type*} [Category C] [HasZeroMorphisms C]
    {ι : Type*} (F : ι → C) [HasCoproduct F] (hF : ∀ j, IsZero (F j)) :
    IsZero (∐ F) :=
  (IsZero.iff_id_eq_zero _).mpr (Sigma.hom_ext _ _ fun j => (hF j).eq_of_src _ _)

/-- Direct image along a closed immersion carries a morphism which is an isomorphism on the
stalk at `x` to one which is an isomorphism on the stalk at `i x`. -/
private lemma stalk_pushforward_map_isIso {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] {F G : Z.Modules} (f : F ⟶ G) (x : Z)
    [IsIso ((TopCat.Presheaf.stalkFunctor Ab x).map
      (Scheme.Modules.Hom.mapPresheaf f))] :
    IsIso ((TopCat.Presheaf.stalkFunctor Ab (i x)).map
      (Scheme.Modules.Hom.mapPresheaf ((Scheme.Modules.pushforward i).map f))) := by
  let a := TopCat.Presheaf.stalkPushforward Ab.{u} i.base F.presheaf x
  let b := TopCat.Presheaf.stalkPushforward Ab.{u} i.base G.presheaf x
  have ha : IsIso a := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    (C := Ab.{u}) i.isClosedEmbedding.isInducing F.presheaf x
  have hb : IsIso b := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    (C := Ab.{u}) i.isClosedEmbedding.isInducing G.presheaf x
  let c := (TopCat.Presheaf.stalkFunctor Ab.{u} (i x)).map
    (Scheme.Modules.Hom.mapPresheaf ((Scheme.Modules.pushforward i).map f))
  let d := (TopCat.Presheaf.stalkFunctor Ab.{u} x).map (Scheme.Modules.Hom.mapPresheaf f)
  have hd : IsIso d := inferInstance
  have h : c ≫ b = a ≫ d :=
    (TopCat.Presheaf.stalkPushforward_naturality i.base
      (Scheme.Modules.Hom.mapPresheaf f) x).symm
  have hi : IsIso (c ≫ b) := h ▸ (@IsIso.comp_isIso _ _ _ _ _ a d ha hd)
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ c b hb hi

end

private theorem property_of_iso {X : Scheme.{u}} (P : X.Modules → Prop)
    (hzero : P (⊤_ X.Modules))
    (hext : ∀ (S : ShortComplex X.Modules), S.ShortExact →
      S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent →
      P S.X₁ → P S.X₃ → P S.X₂)
    {F G : X.Modules} (e : F ≅ G) (hF : F.IsCoherent) (hG : G.IsCoherent)
    (hP : P F) : P G := by
  let S : ShortComplex X.Modules :=
    ShortComplex.mk e.hom (0 : G ⟶ ⊤_ X.Modules) (by simp)
  have hExact : S.Exact := (S.exact_iff_epi rfl).2
    (by dsimp [S]; infer_instance)
  let : Epi (0 : G ⟶ ⊤_ X.Modules) :=
    ⟨fun f g _ => (IsTerminal.isZero terminalIsTerminal).eq_of_src f g⟩
  have hShort : S.ShortExact := ShortComplex.ShortExact.mk' hExact
    (by dsimp [S]; infer_instance) (by dsimp [S]; infer_instance)
  exact hext S hShort hF hG (coherent_terminal X) hP hzero

private theorem property_of_support_subset {X : Scheme.{u}} [IsNoetherian X]
    (P : X.Modules → Prop) (T : Set X)
    (hzero : P (⊤_ X.Modules))
    (hext : ∀ (S : ShortComplex X.Modules), S.ShortExact →
      S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent →
      P S.X₁ → P S.X₃ → P S.X₂)
    (hideal : ∀ {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
      (H : (SheafOfModules.unit Z.ringCatSheaf).Submodule),
      H.toSheafOfModules.IsQuasicoherent →
      SheafOfModules.supp ((Scheme.Modules.pushforward i).obj H.toSheafOfModules) ⊆ T →
      P ((Scheme.Modules.pushforward i).obj H.toSheafOfModules)) :
    ∀ (F : X.Modules), F.IsCoherent → SheafOfModules.supp F ⊆ T → P F := by
  let Q : X.Modules → Prop := fun F => P F ∨ ¬ SheafOfModules.supp F ⊆ T
  have hQext : ∀ (S : ShortComplex X.Modules), S.ShortExact →
      S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent →
      Q S.X₁ → Q S.X₃ → Q S.X₂ := by
    intro S hS h1 h2 h3 hP1 hP3
    have : Mono S.f := hS.mono_f
    have : Epi S.g := hS.epi_g
    rcases hP1 with hP1 | hP1
    · rcases hP3 with hP3 | hP3
      · exact Or.inl (hext S hS h1 h2 h3 hP1 hP3)
      · exact Or.inr fun hT => hP3 ((supp_of_epi S.g).trans hT)
    · exact Or.inr fun hT => hP1 ((supp_of_mono S.f).trans hT)
  have hQideal : ∀ {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
      [IsIntegral Z] (H : (SheafOfModules.unit Z.ringCatSheaf).Submodule),
      H.toSheafOfModules.IsQuasicoherent →
      Q ((Scheme.Modules.pushforward i).obj H.toSheafOfModules) := by
    intro Z i hi hZ H hH
    by_cases hs : SheafOfModules.supp
        ((Scheme.Modules.pushforward i).obj H.toSheafOfModules) ⊆ T
    · exact Or.inl (hideal i H hH hs)
    · exact Or.inr hs
  exact fun F hF hFT => (CoherentDevissage.property_of_isCoherent X Q (Or.inl hzero) hQext
    hQideal F hF).resolve_right (not_not_intro hFT)

/-! ### [Stacks, Tag 01YL] -/

end Stacks.AlgebraicGeometry.HigherRankIrreducibleDevissage

end
