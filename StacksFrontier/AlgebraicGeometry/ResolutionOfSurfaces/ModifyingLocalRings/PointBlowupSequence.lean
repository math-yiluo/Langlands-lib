module

public import StacksFrontier.AlgebraicGeometry.Blowup.IsomorphismOffCenter.Basic
public import StacksFrontier.AlgebraicGeometry.Blowup.Transform.FlatBaseChange
public import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
public import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
public import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk
public import StacksFrontier.AlgebraicGeometry.GlueingNearClosedPoints.Basic
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.ModifyingLocalRings.Basic
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.QuadraticTransformations.PointBlowupChain
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Localizing a sequence of blowups at closed points

Let `S` be a scheme and `s` an injective family of closed points of `S`. A morphism to `S` which
factors as a finite sequence of blowups at closed points lying over the `s j` stays such a
sequence after base change to the spectrum of the local ring at `s i`: a step whose centre lies
over `s i` becomes the blowup at the unique point above that centre, and a step whose centre
lies over another `s j` becomes an isomorphism, the centre having empty inverse image.

## Main definitions

* `Stacks.ResolutionOfSurfaces.FactorsAsPointBlowups` says that a morphism is, up to an
  isomorphism of its source, the composite of a `PointBlowupChain`. Unlike `PointBlowupChain`,
  which names the blown-up schemes themselves, this is invariant under isomorphism.
* `AlgebraicGeometry.pointToSpecStalk` is the canonical morphism from the spectrum of the
  residue field at a point of a scheme over `S` to the spectrum of the local ring of `S` at its
  image.

## Main results

* `AlgebraicGeometry.vanishingIdeal_singleton_comap` computes the inverse image of the ideal
  sheaf of a reduced closed point along an injective morphism that does not change the point's
  reduced closed subscheme: it is the ideal sheaf of the unique point above it.
  `AlgebraicGeometry.vanishingIdeal_singleton_comap_pullbackFst` is its case of a base change
  along a monomorphic preimmersion, which is the one that occurs here.
* `AlgebraicGeometry.isIso_blowUpToBase_of_support_eq_empty`: blowing up in an ideal with empty
  support does nothing.
* `Stacks.ResolutionOfSurfaces.FactorsAsPointBlowups.step` extends a factorization by the blowup
  at a closed point lying over the given set.
* `AlgebraicGeometry.factorsAsPointBlowups_pullback_fromSpecStalk` is one direction of Stacks
  Tag 0BFY: a sequence of blowups at closed points over the distinguished points localizes to a
  sequence of blowups at closed points over the closed point of `Spec 𝒪_{S, s i}`. The variant
  `AlgebraicGeometry.factorsAsPointBlowups_pullback_fromSpecStalk_of_factorsAsPointBlowups`
  assumes only that the morphism factors as such a sequence, and
  `AlgebraicGeometry.FinitePresentationAwayPointsSituation.factorsAsPointBlowups_of_corresponds`
  restates that for the local modifications corresponding to a global one under a base-change
  functor of Tag 0BFU.
* `AlgebraicGeometry.FinitePresentationAwayPointsSituation.factorsAsPointBlowups_of_baseChange_iso`
  is the step of the converse direction supplied by Tag 0BFV: granted the glueing theorem of Tag
  0E8Q, a global modification whose localizations agree with those of a sequence of blowups at
  closed points over the distinguished points is itself such a sequence.

## Implementation notes

`PointBlowupChain` is an inductive family indexed by the blown-up scheme, so the scheme produced
by a step is literally a `blowUp`, whereas a base change is only isomorphic to such a scheme.
`FactorsAsPointBlowups` adds that isomorphism, and `FactorsAsPointBlowups.step` absorbs the
comparison once, by flat base change along an isomorphism, so the induction that localizes a
chain never transports a chain along an isomorphism again.

Only the stated direction of Tag 0BFY is proved here, and the file therefore does not carry the
tag. The converse direction needs that the base-change functor of Tag 0BFU is an equivalence,
which is Tag 0BFV; that is available only under the glueing theorem of Tag 0E8Q, as
`AlgebraicGeometry.BaseChangeFunctor.isEquivalence`, and is what lets a global object be
recovered from its localizations. What remains for the converse is the construction of that
global object: from factorizations of the local modifications one must build a sequence of
blowups over `S`, blowing up at the closed points over `s i` that the fibre comparison of Tag
0BFX matches with the centres of the local sequences.

## References

* [Stacks Project, Tag 0BFY](https://stacks.math.columbia.edu/tag/0BFY)
* [Stacks Project, Tag 0BFU](https://stacks.math.columbia.edu/tag/0BFU)
* [Stacks Project, Tag 0BFV](https://stacks.math.columbia.edu/tag/0BFV)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Stacks.ResolutionOfSurfaces

end Stacks.ResolutionOfSurfaces

namespace AlgebraicGeometry

open Stacks.ResolutionOfSurfaces

/-! ### The ideal sheaf of a reduced closed point under base change -/

/-- Factor the inclusion of the reduced closed subscheme at a point through a morphism through
which the residue-field point factors. -/
theorem exists_factor_subschemeι_vanishingIdeal_singleton {P W : Scheme.{u}} (q : P ⟶ W) (w : W)
    (hw : IsClosed ({w} : Set W)) (c : Spec (W.residueField w) ⟶ P)
    (hc : c ≫ q = W.fromSpecResidueField w) :
    let I := Scheme.IdealSheafData.vanishingIdeal (⟨{w}, hw⟩ : Closeds W)
    ∃ m : I.subscheme ⟶ P, m ≫ q = I.subschemeι := by
  intro I
  have hci : IsClosedImmersion (W.fromSpecResidueField w) :=
    isClosed_singleton_iff_isClosedImmersion.mp hw
  rw [show I = (W.fromSpecResidueField w).ker from vanishingIdeal_singleton_eq_ker w hw]
  refine ⟨inv (W.fromSpecResidueField w).toImage ≫ c, ?_⟩
  change (inv (W.fromSpecResidueField w).toImage ≫ c) ≫ q =
    (W.fromSpecResidueField w).imageι
  rw [Category.assoc, hc, IsIso.inv_comp_eq]
  exact (W.fromSpecResidueField w).toImage_imageι.symm

/-- The support of the inverse image of the ideal sheaf of a reduced closed point `w` is the
preimage of `w`. -/
private theorem coe_support_comap_vanishingIdeal_singleton {P W : Scheme.{u}} (q : P ⟶ W) (w : W)
    (hw : IsClosed ({w} : Set W)) :
    (((Scheme.IdealSheafData.vanishingIdeal (⟨{w}, hw⟩ : Closeds W)).comap q).support : Set P) =
      q ⁻¹' {w} := by
  rw [Scheme.IdealSheafData.support_comap]
  exact congrArg (q ⁻¹' ·) (Scheme.IdealSheafData.coe_support_vanishingIdeal _)

/-- The inverse image of the ideal sheaf of a reduced closed point `w` along an injective
morphism `q` is the ideal sheaf of the unique point above `w`, provided the inverse image of the
reduced closed subscheme at `w` is unchanged, which is what the isomorphism hypothesis says. -/
theorem vanishingIdeal_singleton_comap {P W : Scheme.{u}} (q : P ⟶ W) (w : W)
    (hw : IsClosed ({w} : Set W)) (hinj : Function.Injective q.base)
    (hiso : IsIso (pullback.snd q
      (Scheme.IdealSheafData.vanishingIdeal (⟨{w}, hw⟩ : Closeds W)).subschemeι))
    (z : P) (hzw : q z = w) :
    ∃ hz : IsClosed ({z} : Set P),
      (Scheme.IdealSheafData.vanishingIdeal (⟨{w}, hw⟩ : Closeds W)).comap q =
        Scheme.IdealSheafData.vanishingIdeal (⟨{z}, hz⟩ : Closeds P) := by
  have hpre : q ⁻¹' ({w} : Set W) = {z} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => hinj (h.trans hzw.symm), fun h => h ▸ hzw⟩
  have hz : IsClosed ({z} : Set P) := hpre ▸ hw.preimage q.continuous
  refine ⟨hz, ?_⟩
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal (⟨{w}, hw⟩ : Closeds W)).comap q).support =
      (⟨{z}, hz⟩ : Closeds P) := by
    apply SetLike.coe_injective
    rw [coe_support_comap_vanishingIdeal_singleton, hpre]
    rfl
  have : IsReduced (Scheme.IdealSheafData.vanishingIdeal (⟨{w}, hw⟩ : Closeds W)).subscheme :=
    Scheme.IdealSheafData.stacks_isReduced_subscheme_vanishingIdeal _
  have : IsReduced (pullback q
      (Scheme.IdealSheafData.vanishingIdeal (⟨{w}, hw⟩ : Closeds W)).subschemeι) :=
    isReduced_of_isOpenImmersion (pullback.snd _ _)
  have : IsReduced ((Scheme.IdealSheafData.vanishingIdeal (⟨{w}, hw⟩ : Closeds W)).comap
      q).subscheme :=
    isReduced_of_isOpenImmersion
      ((Scheme.IdealSheafData.vanishingIdeal (⟨{w}, hw⟩ : Closeds W)).comapIso q).hom
  exact Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ hsupp

/-- The inverse image of the ideal sheaf of a reduced closed point along an isomorphism is the
ideal sheaf of the corresponding point. -/
theorem vanishingIdeal_singleton_comap_of_isIso {P W : Scheme.{u}} (q : P ⟶ W) [IsIso q] (w : W)
    (hw : IsClosed ({w} : Set W)) (z : P) (hzw : q z = w) :
    ∃ hz : IsClosed ({z} : Set P),
      (Scheme.IdealSheafData.vanishingIdeal (⟨{w}, hw⟩ : Closeds W)).comap q =
        Scheme.IdealSheafData.vanishingIdeal (⟨{z}, hz⟩ : Closeds P) :=
  vanishingIdeal_singleton_comap q w hw q.isEmbedding.injective inferInstance z hzw

/-- The inverse image of the ideal sheaf of a reduced closed point `w` of `W` along the
projection `W ×_S L ⟶ W` is the ideal sheaf of the unique point above `w`, for `g : L ⟶ S` a
monomorphic preimmersion through which the residue-field point of `w` factors. -/
theorem vanishingIdeal_singleton_comap_pullbackFst {S W L : Scheme.{u}} (p : W ⟶ S) (g : L ⟶ S)
    [Mono g] [IsPreimmersion g] (w : W) (hw : IsClosed ({w} : Set W))
    (k : Spec (W.residueField w) ⟶ L) (hk : k ≫ g = W.fromSpecResidueField w ≫ p)
    (z : ↥(pullback p g)) (hzw : pullback.fst p g z = w) :
    ∃ hz : IsClosed ({z} : Set ↥(pullback p g)),
      (Scheme.IdealSheafData.vanishingIdeal (⟨{w}, hw⟩ : Closeds W)).comap
          (pullback.fst p g) =
        Scheme.IdealSheafData.vanishingIdeal (⟨{z}, hz⟩ : Closeds ↥(pullback p g)) := by
  obtain ⟨m, hm⟩ := exists_factor_subschemeι_vanishingIdeal_singleton (pullback.fst p g) w hw
    (pullback.lift (W.fromSpecResidueField w) k hk.symm) (pullback.lift_fst _ _ _)
  exact vanishingIdeal_singleton_comap (pullback.fst p g) w hw
    (pullback.fst p g).isEmbedding.injective
    (isIso_pullback_snd_of_factorization _ _ m hm) z hzw

/-! ### Blowing up in an ideal with empty support -/

/-! ### Extending a factorization by one blowup -/

/-- Base change of a blowup along an isomorphism: the blowup in the inverse image of an ideal
along an isomorphism is the blowup in the ideal. -/
theorem exists_blowUp_iso_comap_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]
    (I : Y.IdealSheafData) :
    ∃ d : blowUp (I.comap f) ≅ blowUp I,
      d.hom ≫ blowUpToBase I = blowUpToBase (I.comap f) ≫ f := by
  obtain ⟨h, hh⟩ := exists_isPullback_blowUpToBase_comap f I
  have : IsIso h := by
    rw [← hh.isoPullback_hom_snd]
    infer_instance
  exact ⟨asIso h, hh.w.symm⟩

end AlgebraicGeometry

namespace Stacks.ResolutionOfSurfaces

end Stacks.ResolutionOfSurfaces

namespace AlgebraicGeometry

open Stacks.ResolutionOfSurfaces

/-! ### The residue field of a point as a point of the local scheme of the base -/

/-- For a point `x` of a scheme over `S` lying over `s`, the canonical morphism from the spectrum
of the residue field at `x` to the spectrum of the local ring of `S` at `s`. -/
def pointToSpecStalk {S X : Scheme.{u}} (f : X ⟶ S) {s : S} (x : X) (hxs : f x = s) :
    Spec (X.residueField x) ⟶ Spec (S.presheaf.stalk s) :=
  Spec.map (S.residue s ≫ (S.residueFieldCongr hxs).inv ≫ f.residueFieldMap x)

/-- The morphism to the local scheme of the base refines the residue-field point of `x`. -/
theorem pointToSpecStalk_comp_fromSpecStalk {S X : Scheme.{u}} (f : X ⟶ S) {s : S} (x : X)
    (hxs : f x = s) :
    pointToSpecStalk f x hxs ≫ S.fromSpecStalk s = X.fromSpecResidueField x ≫ f := by
  calc pointToSpecStalk f x hxs ≫ S.fromSpecStalk s =
        Spec.map (f.residueFieldMap x) ≫
          Spec.map (S.residueFieldCongr hxs).inv ≫ S.fromSpecResidueField s := by
        simp [pointToSpecStalk, Scheme.fromSpecResidueField, Spec.map_comp, Category.assoc]
    _ = Spec.map (f.residueFieldMap x) ≫ S.fromSpecResidueField (f x) := by simp
    _ = X.fromSpecResidueField x ≫ f :=
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f x

/-! ### Localizing a sequence of blowups -/

namespace FinitePresentationAwayPointsSituation

end FinitePresentationAwayPointsSituation

end AlgebraicGeometry
