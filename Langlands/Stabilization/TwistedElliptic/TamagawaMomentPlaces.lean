import Langlands.Global.Arithmetic.ConjugateReciprocalIrreduciblePlaceProof
import Langlands.GroupScheme.Torus.FiniteGaloisSplitMaximal
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.GroupScheme.Reductive.GeometricSimplyConnected
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Split completions and nontriviality for the local moment construction -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

universe u

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

private theorem id_borel_of_trivial (h : IsConnectedReductive G) (ht : ¬ HasNontrivialPoints G) :
    IsBorelSubgroup (𝟙 G) := by
  refine ⟨IsClosedSubgroup.of_iso (Iso.refl G), h.smooth, h.connectedSpace, ?_, ?_⟩
  · have ha := mt (hasNontrivialPoints_baseChange_iff G (toAlgebraicClosure F)).mp ht
    unfold HasNontrivialPoints at ha
    push Not at ha
    unfold IsSolvableGroupScheme
    apply Group.isSolvable_of_comm
    intro x y
    exact (ha _ (x * y)).trans (ha _ (y * x)).symm
  · intro H j f hj _ _ _ hf
    have : IsClosedImmersion j.hom.hom.left := hj
    have : Mono j.hom.hom := Over.mono_of_mono_left _
    refine ⟨⟨j, hf, Grp.hom_ext _ _ ?_⟩⟩
    apply (cancel_mono j.hom.hom).1
    rw [← Grp.comp_hom_hom, Category.assoc, hf, Category.comp_id, Grp.id_hom_hom,
      Category.id_comp]

/-- The identity inclusion would be a geometric Borel if every point were trivial. -/
theorem nontrivial_of_not_quasiSplit (h : IsConnectedReductive G) (hn : ¬ IsQuasiSplit G) :
    HasNontrivialPoints G := by
  by_contra ht
  apply hn
  refine ⟨h, G, 𝟙 G, id_borel_of_trivial h ht, ?_⟩
  rw [CategoryTheory.Functor.map_id]
  exact id_borel_of_trivial (connectedReductiveFieldExtensionStatement F (AlgebraicClosure F) G h)
    (mt (hasNontrivialPoints_baseChange_iff G (toAlgebraicClosure F)).mp ht)

variable [NumberField F]

/-- A maximal torus over the number field splits at a place avoiding any finite set. -/
theorem exists_moment_place (h : IsConnectedReductive G) (S : Finset (FinitePlace F)) :
    ∃ v : FinitePlace F, v ∉ S ∧ HasSplitMaximalTorus
      ((GroupScheme.baseChange (Spec.algebraMap F (FiniteCompletion F v))).obj G) := by
  have : IsAffineHom G.X.hom := h.isAffineHom
  have : Smooth G.X.hom := h.smooth
  obtain ⟨T, i, hi⟩ := maximalTorusExistence F G
  obtain ⟨E, _, _, hfin, hgal, hT⟩ := torusFiniteGaloisSplitting F T.toGrp hi.1
  let _ : NumberField E := NumberField.of_module_finite F E
  obtain ⟨v, hv, ⟨φ⟩⟩ := ConjugateReciprocal.exists_algHom_finiteCompletion E S
  let b := Spec.algebraMap F (FiniteCompletion F v)
  refine ⟨v, hv, (CommGroupScheme.baseChange b).obj T, (GroupScheme.baseChange b).map i, ?_,
    (maximalTorusBaseChange F (FiniteCompletion F v) G T i hi.1 hi.2.1).mp hi⟩
  let c := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have hc : c ≫ Spec.map (CommRingCat.ofHom (algebraMap F E)) = b := by
    rw [← Spec.map_comp]
    change Spec.map _ = Spec.map (CommRingCat.ofHom (algebraMap F (FiniteCompletion F v)))
    congr 1
    ext x : 2
    exact φ.commutes x
  change IsSplitTorus ((GroupScheme.baseChange b).obj T.toGrp)
  rw [← hc]
  exact IsSplitTorus.of_iso
    (GroupScheme.baseChangeCompIso (Spec.map (CommRingCat.ofHom (algebraMap F E))) c T.toGrp)
    (hT.baseChange c)

end Langlands.Stabilization.TwistedElliptic.TraceDensity
