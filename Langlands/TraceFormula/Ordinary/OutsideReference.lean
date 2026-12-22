import Langlands.TraceFormula.Ordinary.OutsideOrientation

/-! # Transport of Satake coefficients between reference chambers -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Classical Langlands.GMFamily
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Stabilization.Global

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
open OutsideSplitting OutsideEstimate

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V T : Finset (FinitePlace F)} {p : U.Family V}

/-- The inverse character, now using the coordinate of the opposite root. -/
def Weight.reverse (D : Weight U) : Weight U :=
  { D.inverse with scale := D.scale, nonzero := D.nonzero }

theorem HasL.reverse {D : Weight U} {f : PartialL} (hf : HasL D p f)
    (hi : HasL D.inverse p f.reflect) : HasL D.reverse p f.reverse := by
  rw [hasL_iff] at hi ⊢
  exact ⟨hf.1, hi.2⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a L : Submodule ℝ E} {R P P' : Finset E} {D : P → Weight U} {f : E → PartialL}

private theorem neg_mem (hR : IsRootSet R) (hP : P ∈ parabolics R a)
    (hP' : P' ∈ parabolics R a) (β : P') (hb : β.val ∉ P) : -β.val ∈ P :=
  (Chamber.neg_mem_iff hR hP (chamber_root hP' β.property).1 (chamber_root hP' β.property).2).mpr hb

/-- Transport the adjoint tests to a second reference chamber. -/
def reorient (hR : IsRootSet R) (hP : P ∈ parabolics R a)
    (hP' : P' ∈ parabolics R a) (D : P → Weight U) (β : P') : Weight U :=
  if h : β.val ∈ P then D ⟨β.val, h⟩ else (D ⟨-β.val, neg_mem hR hP hP' β h⟩).reverse

theorem StarCompatible.reorient (hs : StarCompatible D p) (hR : IsRootSet R)
    (hP : P ∈ parabolics R a) (hP' : P' ∈ parabolics R a) :
    StarCompatible (reorient hR hP hP' D) p := by
  intro β v hv
  unfold Satake.reorient
  split
  · exact hs _ v hv
  · exact (hs _ v hv).inverse

theorem Products.reorient (hf : Products D p f) (hR : IsRootSet R)
    (hP : P ∈ parabolics R a) (hP' : P' ∈ parabolics R a)
    (hs : StarCompatible D p) (hu : Unitary p) :
    Products (reorient hR hP hP' D) p (Chamber.reorient P f) := by
  intro β
  by_cases h : β.val ∈ P
  · simpa only [Satake.reorient, Chamber.reorient, dite_eq_left h, ite_eq_left h] using
      hf ⟨β.val, h⟩
  · let oppositeRoot : P := ⟨-β.val, neg_mem hR hP hP' β h⟩
    simpa only [Satake.reorient, Chamber.reorient, dite_eq_right h, ite_eq_right h] using
      (hf oppositeRoot).reverse (hf.inverse hs hu oppositeRoot)

theorem FiniteOrder.reorient (hp : FiniteOrder D p) (hR : IsRootSet R)
    (hP : P ∈ parabolics R a) (hP' : P' ∈ parabolics R a)
    (hs : StarCompatible D p) (hu : Unitary p) : FiniteOrder (reorient hR hP hP' D) p := by
  obtain ⟨f, hf, hg⟩ := hp
  exact ⟨_, hf.reorient hR hP hP' hs hu, Chamber.finiteOrder_reorient hR hP hP' hg⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- Independence from the choice of reference chamber and meromorphic continuations. -/
theorem r_reorient (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hP' : P' ∈ parabolics R a) (hp : FiniteOrder D p) (hs : StarCompatible D p) (hu : Unitary p)
    (hL : L ∈ leviSpaces R a) (hp' : FiniteOrder (reorient hR hP hP' D) p) :
    r R a D p hp L = r R a (reorient hR hP hP' D) p hp' L := by
  rw [r_eq hR ha hP' hp' hL (hp.choose_spec.1.reorient hR hP hP' hs hu)]
  exact Chamber.coefficient_reorient hR ha hP hP' hL hp.choose_spec.2

/-- Both terms of the splitting for an enlarged omitted set can be computed
using a new reference chamber. -/
theorem change_reorient (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hP' : P' ∈ parabolics R a) (hp : FiniteOrder D p) (hs : StarCompatible D p) (hu : Unitary p)
    (hL : L ∈ leviSpaces R a) (h : V ⊆ T) :
    r R a D p hp L = combine R a
      (r R a (reorient hR hP hP' D) (p.restrict h) ((hp.reorient hR hP hP' hs hu).restrict h))
      (finiteCoefficient (T \ V) (blocks (reorient hR hP hP' D) p) R a P') L :=
  (r_reorient hR ha hP hP' hp hs hu hL (hp.reorient hR hP hP' hs hu)).trans
    (change hR ha hP' _ hL h)

end Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
