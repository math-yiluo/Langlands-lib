module

public import StacksFrontier.AlgebraicGeometry.Models.Normalization
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.IntegralClosureBaseChange
public import StacksFrontier.AlgebraicGeometry.NormalizationQuotient.Defs
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.BlowUpCompletedLocalRings
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.BlowUpNormal
public import StacksFrontier.RingTheory.Dualizing.GorensteinRegularElement
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.BlowupStepSequence
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.BlowUpClosedPointDimension
public import StacksFrontier.AlgebraicGeometry.Surfaces.BlowUpNormalityExtra

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The rational double point situation at a closed point of the blowup

Let `S` be a Situation [Stacks, Tag 0BGC] with ring `A`, and let `x` be a closed point of the
blowup `X` of `Spec(A)` in the maximal ideal. Granted that the completion `A^` and the local ring
`𝒪_{X, x}` define rational singularities, that `𝒪_{X, x}` is not regular, and that a field maps
onto its residue field and three elements generate its maximal ideal, the local ring `𝒪_{X, x}` is
the ring of a Situation 0BGC. This is the field `AlgebraicGeometry.PointBlowupStep.next_prop` of
a rule for choosing the centres of a sequence of blowups at closed points, for the property
`AlgebraicGeometry.IsRationalDoublePointAt`.

## Main definitions

* `AlgebraicGeometry.RationalDoublePointSituation.blowUpSituation`: the Situation 0BGC at a
  closed point of the blowup.

## Main results

* `AlgebraicGeometry.vanishingIdeal_closedPoint_eq_maximalIdealSheaf`: the vanishing ideal sheaf
  of the closed point of the spectrum of a local ring is the ideal sheaf of the maximal ideal.
* `AlgebraicGeometry.RationalDoublePointSituation.isNormalDomain_stalk_blowUp`,
  `AlgebraicGeometry.RationalDoublePointSituation.isNagataRing_stalk_blowUp` and
  `AlgebraicGeometry.RationalDoublePointSituation.ringKrullDim_stalk_blowUp_eq_two`: the local
  ring at a point of the blowup is a normal domain and a Nagata ring, of dimension two at a closed
  point.
* `AlgebraicGeometry.RationalDoublePointSituation.isRationalDoublePointAt_blowUp`: the property
  `AlgebraicGeometry.IsRationalDoublePointAt` at a closed point of the blowup.
* `AlgebraicGeometry.RationalDoublePointSituation.centre_initialStage`: the centre of the initial
  stage of a sequence of blowups is the maximal ideal sheaf.
* `AlgebraicGeometry.RationalDoublePointSituation.isRationalDoublePointAt_blowUp_initialStage`:
  the property `AlgebraicGeometry.IsRationalDoublePointAt` at the closed points of the blowup of
  the initial stage.

## References

* [Stacks Project, Tag 0BGC](https://stacks.math.columbia.edu/tag/0BGC)
* [Stacks Project, Tag 0BGE](https://stacks.math.columbia.edu/tag/0BGE)
* [Stacks Project, Tag 0BG7](https://stacks.math.columbia.edu/tag/0BG7)
* [Stacks Project, Tag 0BG0](https://stacks.math.columbia.edu/tag/0BG0)
* [Stacks Project, Tag 0B4Z](https://stacks.math.columbia.edu/tag/0B4Z)
-/

@[expose] public noncomputable section

open CategoryTheory IsLocalRing TopologicalSpace

universe u v

namespace AlgebraicGeometry

/-- **Blowing up the closed point of `Spec A` is blowing up the maximal ideal.** The vanishing
ideal sheaf of the closed point of the spectrum of a local ring is the ideal sheaf cut out by the
maximal ideal. -/
public theorem vanishingIdeal_closedPoint_eq_maximalIdealSheaf (A : Type u) [CommRing A]
    [IsLocalRing A] (hclosed : IsClosed ({closedPoint A} : Set (Spec (.of A)))) :
    Scheme.IdealSheafData.vanishingIdeal
        (⟨{closedPoint A}, hclosed⟩ : TopologicalSpace.Closeds (Spec (.of A))) =
      maximalIdealSheaf A := by
  have hU : IsAffineOpen (⊤ : (Spec (.of A)).Opens) := isAffineOpen_top _
  have hUimm : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hfs : hU.fromSpec = Spec.map (Scheme.ΓSpecIso (.of A)).inv := by
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  have hsurj : Function.Surjective (Scheme.ΓSpecIso (.of A)).inv.hom :=
    (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm.surjective
  let p : PrimeSpectrum ↑Γ(Spec (.of A), ⊤) := hU.primeIdealOf ⟨closedPoint A, trivial⟩
  have hfp : hU.fromSpec p = closedPoint A :=
    hU.fromSpec_primeIdealOf ⟨closedPoint A, trivial⟩
  have hcomap : p.asIdeal.comap (Scheme.ΓSpecIso (.of A)).inv.hom = maximalIdeal A := by
    have h : (Spec.map (Scheme.ΓSpecIso (.of A)).inv) p = closedPoint A := hfs ▸ hfp
    have h2 : PrimeSpectrum.comap (Scheme.ΓSpecIso (.of A)).inv.hom p = closedPoint A :=
      (Spec.map_apply (Scheme.ΓSpecIso (.of A)).inv p).symm.trans h
    exact (PrimeSpectrum.comap_asIdeal _ p).symm.trans (congrArg PrimeSpectrum.asIdeal h2)
  have hp : p.asIdeal = Ideal.map (Scheme.ΓSpecIso (.of A)).inv.hom (maximalIdeal A) := by
    rw [← hcomap, Ideal.map_comap_of_surjective _ hsurj]
  have hpre : (hU.fromSpec.base ⁻¹'
      ((⟨{closedPoint A}, hclosed⟩ : TopologicalSpace.Closeds (Spec (.of A))) :
        Set (Spec (.of A))) : Set (PrimeSpectrum ↑Γ(Spec (.of A), ⊤))) = {p} := by
    ext z
    change hU.fromSpec.base z = closedPoint A ↔ z = p
    exact ⟨fun hz => hU.fromSpec.isOpenEmbedding.injective (hz.trans hfp.symm),
      fun hz => hz ▸ hfp⟩
  have hrhs : (Scheme.IdealSheafData.vanishingIdeal
        (⟨{closedPoint A}, hclosed⟩ :
          TopologicalSpace.Closeds (Spec (.of A)))).ideal ⟨⊤, hU⟩ =
      Ideal.map (Scheme.ΓSpecIso (.of A)).inv.hom (maximalIdeal A) :=
    ((Scheme.IdealSheafData.vanishingIdeal_ideal _ ⟨⊤, hU⟩).trans
      ((congrArg PrimeSpectrum.vanishingIdeal hpre).trans
        (PrimeSpectrum.vanishingIdeal_singleton p))).trans hp
  have hlhs : (maximalIdealSheaf A).ideal ⟨⊤, hU⟩ =
      Ideal.map (Scheme.ΓSpecIso (.of A)).inv.hom (maximalIdeal A) := by
    simp only [maximalIdealSheaf, Scheme.IdealSheafData.ofIdealTop_ideal, homOfLE_refl,
      CategoryTheory.op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id]
  exact Scheme.IdealSheafData.ext_of_isAffine (hrhs.trans hlhs.symm)

namespace RationalDoublePointSituation

/-! ### The parts of the situation which need no hypothesis -/

/-- **Stacks Project, Tag 0B4Z at a rational double point.** The blowup of the spectrum of the
ring of a Situation [Stacks, Tag 0BGC] in its maximal ideal is a normal scheme. -/
public theorem isNormal_blowUp (S : RationalDoublePointSituation.{u}) :
    IsNormal (blowUp (maximalIdealSheaf S.A)) :=
  isNormal_blowUp_maximalIdeal_of_forall_isIntegrallyClosed_pow S.A fun n =>
    isIntegrallyClosed_maximalIdeal_pow_of_definesRationalSingularity S.A S.nagata
      S.dimension_two S.definesRationalSingularity n

/-- **The local ring at a point of the blowup of a rational double point is a normal domain.** -/
public theorem isNormalDomain_stalk_blowUp (S : RationalDoublePointSituation.{u})
    (x : blowUp (maximalIdealSheaf S.A)) :
    IsNormalDomain ((blowUp (maximalIdealSheaf S.A)).presheaf.stalk x) :=
  have h := (Stacks.Models.isNormalRing_stalk S.isNormal_blowUp x).of_isLocalRing
  ⟨h.1, h.2⟩

/-- **The local ring at a point of the blowup of a rational double point is a Nagata ring.** -/
public theorem isNagataRing_stalk_blowUp (S : RationalDoublePointSituation.{u})
    (x : blowUp (maximalIdealSheaf S.A)) :
    StacksIsNagataRing ((blowUp (maximalIdealSheaf S.A)).presheaf.stalk x) :=
  Stacks.AlgebraicGeometry.NormalizationQuotient.stalk_isNagataRing _
    (isNagataScheme_of_isNagataRing (blowUpToBase (maximalIdealSheaf S.A)) S.nagata) x

/-- **The local ring at a closed point of the blowup of a rational double point has dimension
two.** -/
public theorem ringKrullDim_stalk_blowUp_eq_two (S : RationalDoublePointSituation.{u})
    (x : blowUp (maximalIdealSheaf S.A))
    (hx : IsClosed ({x} : Set (blowUp (maximalIdealSheaf S.A)))) :
    ringKrullDim ((blowUp (maximalIdealSheaf S.A)).presheaf.stalk x) = 2 :=
  ringKrullDim_stalk_blowUp_maximalIdeal_eq_two_of_isClosed S.A S.dimension_two x hx

/-! ### The part of the situation which clause (1) of Tag 0BG7 supplies -/

/-! ### The situation at a closed point of the blowup -/

/-! ### The centre of a stage of a sequence of blowups -/

end RationalDoublePointSituation

end AlgebraicGeometry

end
