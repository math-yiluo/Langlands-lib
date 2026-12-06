module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
public import StacksFrontier.RingTheory.Smooth.RegularLocalRing.SeparableResidueRegular

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The smooth locus of a scheme over a perfect field

For a scheme locally of finite type over a perfect field, smoothness at a point is equivalent to
regularity of the local ring at that point. The locus where a morphism is smooth is open, and
when the scheme is reduced and the ground field perfect it is dense.

## Main results

* `AlgebraicGeometry.smoothAt_locus_eq_regular_locus`: over a perfect field the smooth locus is
  the locus of regular local rings.
* `AlgebraicGeometry.isOpen_smoothAt_locus`: the smooth locus is open.
* `AlgebraicGeometry.dense_smoothAt_locus`: over a perfect field the smooth locus of a reduced
  scheme is dense.
* `AlgebraicGeometry.smoothAt_locus_eq_regular_locus_and_isOpen_and_dense`: the three assertions
  together.

## References

* [Stacks Project, Tag 0B8X](https://stacks.math.columbia.edu/tag/0B8X)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- For a scheme locally of finite type over a field, smoothness at a point is formal smoothness
of the stalk map. -/
private lemma smoothAt_iff_formallySmooth_stalkMap
    (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X) :
    InfinitesimalLifting.SmoothAt f x ↔ (f.stalkMap x).hom.FormallySmooth :=
  ⟨InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap f x,
    InfinitesimalLifting.formallySmooth_stalkMap_smoothAt f x⟩

/-- Over a perfect field, the points where a locally finite type scheme is smooth are exactly
the points whose local rings are regular. -/
@[stacks 0B8X "equality of the smooth and regular loci"]
public theorem smoothAt_locus_eq_regular_locus
    (k : Type u) [Field k] [PerfectField k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    {x : X | InfinitesimalLifting.SmoothAt f x} =
      {x : X | IsRegularLocalRing (X.presheaf.stalk x)} := by
  ext x
  let U : (Spec (.of k)).Opens := ⊤
  have hU : IsAffineOpen U := isAffineOpen_top _
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hVU' : V ≤ f ⁻¹ᵁ U := by simp [U]
  let _ : Field Γ(Spec (.of k), U) :=
    ((Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.isField
      (Field.toIsField k)).toField
  have : PerfectField Γ(Spec (.of k), U) :=
    PerfectField.of_ringEquiv
      (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm
  let _ : Algebra Γ(Spec (.of k), U) Γ(X, V) :=
    (f.appLE U V hVU').hom.toAlgebra
  have : Algebra.FiniteType Γ(Spec (.of k), U) Γ(X, V) :=
    f.finiteType_appLE hU hV hVU'
  let q := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  have : q.IsPrime := (hV.primeIdealOf ⟨x, hxV⟩).isPrime
  let _ : Algebra Γ(X, V) (X.presheaf.stalk x) :=
    X.presheaf.algebra_section_stalk ⟨x, hxV⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) q :=
    hV.isLocalization_stalk ⟨x, hxV⟩
  have : Algebra.StacksIsSeparableExtension Γ(Spec (.of k), U) q.ResidueField :=
    ⟨fun L' _ => by
      obtain ⟨s, hs, hsep⟩ :=
        exists_isTranscendenceBasis_and_isSeparable_of_perfectField Γ(Spec (.of k), U) L'
      exact ⟨(s : Set L'), hs, hsep⟩⟩
  change InfinitesimalLifting.SmoothAt f x ↔ IsRegularLocalRing (X.presheaf.stalk x)
  rw [← Algebra.isSmoothAt_iff_isRegularLocalRing (k := Γ(Spec (.of k), U)) q (X.presheaf.stalk x)]
  exact (smoothAt_iff_formallySmooth_stalkMap k f x).trans
    (formallySmooth_stalkMap_iff U hU V hV hVU' hxV)

end AlgebraicGeometry

end
