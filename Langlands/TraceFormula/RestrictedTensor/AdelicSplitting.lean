import Langlands.TraceFormula.IsotypicTrace.PlaceProduct
import Langlands.Global.AdelicOpenIwasawaCompact
import Langlands.Global.InfiniteAdelicModularCharacter
import Mathlib.GroupTheory.NoncommPiCoprod

/-! # A finite family of split factors of the adelic point group -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.TraceFormula.RestrictedTensor

set_option backward.isDefEq.respectTransparency false

universe uIndex uLocal uGroup

section Splitting

variable {I : Type uIndex} [Fintype I] [DecidableEq I] {L : I → Type uLocal}
  [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
  {A : Type uGroup} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  (proj : ∀ i, A →ₜ* L i) (inc : ∀ i, L i →ₜ* A)
  (hpair : Pairwise fun i j => ∀ x y, Commute (inc i x) (inc j y))

/-- Projection onto all the specified local coordinates. -/
def projectFactors : A →ₜ* (∀ i, L i) where
  toFun a i := proj i a
  map_one' := funext fun i => (proj i).map_one
  map_mul' a b := funext fun i => (proj i).map_mul a b
  continuous_toFun := continuous_pi fun i => (proj i).continuous

/-- The continuous insertion of a tuple of commuting local coordinates. -/
def insertFactors : (∀ i, L i) →ₜ* A where
  toMonoidHom := MonoidHom.noncommPiCoprod (fun i => (inc i).toMonoidHom) hpair
  continuous_toFun := by
    let l : List I := Finset.univ.toList
    have hl : l.toFinset = Finset.univ := Finset.toList_toFinset _
    have hlN : l.Nodup := Finset.nodup_toList _
    have hc := continuous_list_prod (f := fun i (z : ∀ i, L i) => inc i (z i)) l
      (fun i _ => (inc i).continuous.comp (continuous_apply i))
    change Continuous (fun z => MonoidHom.noncommPiCoprod (fun i => (inc i).toMonoidHom) hpair z)
    convert hc using 1
    funext z
    rw [MonoidHom.noncommPiCoprod_apply, ← hl]
    exact Finset.noncommProd_toFinset l (fun i => (inc i).toMonoidHom (z i)) _ hlN

@[simp]
theorem insertFactors_single (i : I) (y : L i) :
    insertFactors inc hpair (Pi.mulSingle i y) = inc i y :=
  MonoidHom.noncommPiCoprod_mulSingle _ (hcomm := hpair) _ _

/-- The subgroup with trivial projections at every specified coordinate. -/
def awayFactors : Subgroup A := (projectFactors proj).toMonoidHom.ker

omit [Fintype I] [DecidableEq I] [IsTopologicalGroup A] in
theorem mem_awayFactors (g : A) : g ∈ awayFactors proj ↔ ∀ i, proj i g = 1 := by
  change (fun i => proj i g) = 1 ↔ _
  exact funext_iff

variable (hproj : ∀ i (x : L i) j, proj j (inc i x) = Pi.mulSingle i x j)
  (haway : ∀ i (x : L i) (z : A), proj i z = 1 → Commute (inc i x) z)

include hproj in
theorem project_insertFactors (z : ∀ i, L i) : projectFactors proj (insertFactors inc hpair z) = z := by
  have h : (projectFactors proj).toMonoidHom.comp (insertFactors inc hpair).toMonoidHom =
      MonoidHom.id (∀ i, L i) := by
    apply MonoidHom.pi_ext
    intro i x
    change projectFactors proj (insertFactors inc hpair (Pi.mulSingle i x)) = Pi.mulSingle i x
    rw [insertFactors_single]
    exact funext (hproj i x)
  exact congrArg (fun T : (∀ i, L i) →* (∀ i, L i) => T z) h

include haway in
theorem commute_insertFactors_away (z : ∀ i, L i) (r : awayFactors proj) :
    Commute (insertFactors inc hpair z) (r : A) :=
  (MonoidHom.commute_noncommPiCoprod (fun i => (inc i).toMonoidHom) (hcomm := hpair)
    (fun i x => (haway i x r ((mem_awayFactors proj r).mp r.2 i)).symm) z).symm

include hproj in
private theorem tail_mem (g : A) :
    (insertFactors inc hpair (projectFactors proj g))⁻¹ * g ∈ awayFactors proj := by
  change (projectFactors proj) (_⁻¹ * g) = 1
  rw [map_mul, map_inv, project_insertFactors proj inc hpair hproj, inv_mul_cancel]

include hproj haway in
/-- The selected coordinates and their common kernel give a topological group product. -/
def splitFactors : (∀ i, L i) × awayFactors proj ≃ₜ* A where
  toFun p := insertFactors inc hpair p.1 * p.2
  invFun g := (projectFactors proj g, ⟨(insertFactors inc hpair (projectFactors proj g))⁻¹ * g,
    tail_mem proj inc hpair hproj g⟩)
  left_inv p := by
    have hp : projectFactors proj (insertFactors inc hpair p.1 * p.2) = p.1 := by
      rw [map_mul, project_insertFactors proj inc hpair hproj,
        show projectFactors proj p.2 = 1 from p.2.2, mul_one]
    refine Prod.ext hp (Subtype.ext ?_)
    change (insertFactors inc hpair (projectFactors proj (insertFactors inc hpair p.1 * p.2)))⁻¹ *
      (insertFactors inc hpair p.1 * p.2) = (p.2 : A)
    rw [hp, inv_mul_cancel_left]
  right_inv _ := mul_inv_cancel_left _ _
  map_mul' p q := by
    have hcomm := commute_insertFactors_away proj inc hpair haway q.1 p.2
    change insertFactors inc hpair (p.1 * q.1) * ((p.2 : A) * q.2) =
      (insertFactors inc hpair p.1 * p.2) * (insertFactors inc hpair q.1 * q.2)
    rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc (p.2 : A),
      ← hcomm.eq, mul_assoc]
  continuous_toFun := ((insertFactors inc hpair).continuous.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := (projectFactors proj).continuous.prodMk
    ((((insertFactors inc hpair).continuous.comp (projectFactors proj).continuous).inv.mul
      continuous_id).subtype_mk _)

@[simp]
theorem splitFactors_apply (p : (∀ i, L i) × awayFactors proj) :
    splitFactors proj inc hpair hproj haway p = insertFactors inc hpair p.1 * p.2 := rfl

theorem project_splitFactors (z : ∀ i, L i) (r : awayFactors proj) :
    projectFactors proj (splitFactors proj inc hpair hproj haway (z, r)) = z := by
  rw [splitFactors_apply, map_mul, project_insertFactors proj inc hpair hproj,
    show projectFactors proj r = 1 from r.2, mul_one]

/-- A function invariant by each local insertion is invariant by their finite product. -/
theorem right_invariant_insertFactors (w : A → ℂ) (hw : ∀ g i x, w (g * inc i x) = w g)
    (a : A) (z : ∀ i, L i) : w (a * insertFactors inc hpair z) = w a := by
  change w (a * MonoidHom.noncommPiCoprod (fun i => (inc i).toMonoidHom) hpair z) = _
  rw [MonoidHom.noncommPiCoprod_apply]
  apply Finset.noncommProd_induction (p := fun c => ∀ g, w (g * c) = w g) _ _ _ _ _ _ a
  · intro x y hx hy g
    rw [← mul_assoc, hy, hx]
  · simp
  · exact fun i _ g => hw g i (z i)

end Splitting

section Adelic

universe u

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]

local notation "Adeles" => AdelicGroupPoints F G

/-- Inserting a finite-place point leaves the infinite component equal to the identity. -/
theorem infinite_of_finitePlace (v : Langlands.Global.FinitePlace F)
    (y : PlaceGroupPoints F G (.inr v)) : infinite F G (ofPlace F G (.inr v) y) = 1 := by
  apply (InfiniteAdelicGroupPoints.completions F G).injective
  funext w
  change InfiniteAdelicGroupPoints.atPlace F G w (infinite F G (ofPlace F G (.inr v) y)) =
    InfiniteAdelicGroupPoints.atPlace F G w 1
  rw [← atInfinitePlace_eq_atPlace_infinite, map_one]
  exact atPlace_ofPlace_of_ne F G _ _ (by simp) _

/-- Inserting an archimedean point leaves each finite coordinate equal to the identity. -/
theorem finitePlace_of_infinite (v : Langlands.Global.FinitePlace F)
    (y : InfiniteAdelicGroupPoints F G) : atPlace F G (.inr v) (ofInfinite F G y) = 1 := by
  have hev (g : Adeles) (a : Γ(G.X.left, ⊤)) :
      G.affinePointEvaluation (CommAlgCat.of F (FiniteAdeleRing (𝓞 F) F)) (finite F G g) a =
        (G.affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) g a).2 :=
    G.affinePointEvaluation_map (CommAlgCat.ofHom
      (AlgHom.snd F (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))) g a
  apply G.affinePointEvaluation_injective
  funext a
  change G.affinePointEvaluation (placeCompletion F (.inr v))
    (atPlace F G (.inr v) (ofInfinite F G y)) a =
      G.affinePointEvaluation (placeCompletion F (.inr v)) 1 a
  rw [← map_one (atPlace F G (.inr v)), atPlace_evaluation, atPlace_evaluation]
  change (G.affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) (ofInfinite F G y) a).2 v =
    (G.affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) 1 a).2 v
  rw [← hev, ← hev, finite_ofInfinite, map_one]

/-- The archimedean insertion commutes with any point trivial in its infinite component. -/
theorem commute_infinite_of_projection_one (x : InfiniteAdelicGroupPoints F G) (z : Adeles)
    (hz : infinite F G z = 1) : Commute (ofInfinite F G x) z := by
  have h : ofFinite F G (finite F G z) = z := by
    rw [ofFinite_eq_pair, ← hz, pair_projections]
  rw [← h]
  exact factors_commute F G x _

variable {F G} {places : Finset (Langlands.Global.FinitePlace F)}

/-- The selected archimedean group and the finite-place groups. -/
def SelectedGroup : Option places → Type u
  | none => InfiniteAdelicGroupPoints F G
  | some p => PlaceGroupPoints F G (.inr p.1)

instance selectedGroup (p : Option places) : Group (SelectedGroup (G := G) p) :=
  match p with
  | none => inferInstanceAs (Group (InfiniteAdelicGroupPoints F G))
  | some p => inferInstanceAs (Group (PlaceGroupPoints F G (.inr p.1)))

instance selectedTopology (p : Option places) : TopologicalSpace (SelectedGroup (G := G) p) :=
  match p with
  | none => inferInstanceAs (TopologicalSpace (InfiniteAdelicGroupPoints F G))
  | some p => inferInstanceAs (TopologicalSpace (PlaceGroupPoints F G (.inr p.1)))

instance selectedTopologicalGroup (p : Option places) : IsTopologicalGroup (SelectedGroup (G := G) p) :=
  match p with
  | none => inferInstanceAs (IsTopologicalGroup (InfiniteAdelicGroupPoints F G))
  | some p => inferInstanceAs (IsTopologicalGroup (PlaceGroupPoints F G (.inr p.1)))

instance selectedT2 (p : Option places) : T2Space (SelectedGroup (G := G) p) :=
  match p with
  | none => inferInstanceAs (T2Space (InfiniteAdelicGroupPoints F G))
  | some p => inferInstanceAs (T2Space (PlaceGroupPoints F G (.inr p.1)))

instance selectedSecondCountable [LocallyOfFiniteType G.X.hom] (p : Option places) :
    SecondCountableTopology (SelectedGroup (G := G) p) :=
  match p with
  | none => inferInstanceAs (SecondCountableTopology (InfiniteAdelicGroupPoints F G))
  | some p => inferInstanceAs (SecondCountableTopology (PlaceGroupPoints F G (.inr p.1)))

instance selectedLocallyCompact [LocallyOfFiniteType G.X.hom]
    [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
    (p : Option places) : LocallyCompactSpace (SelectedGroup (G := G) p) :=
  match p with
  | none => inferInstanceAs (LocallyCompactSpace (InfiniteAdelicGroupPoints F G))
  | some p => inferInstanceAs (LocallyCompactSpace (PlaceGroupPoints F G (.inr p.1)))

instance selectedMeasurable
    [∀ v : Langlands.Global.FinitePlace F, MeasurableSpace (PlaceGroupPoints F G (.inr v))]
    (p : Option places) : MeasurableSpace (SelectedGroup (G := G) p) :=
  match p with
  | none => inferInstanceAs (MeasurableSpace (InfiniteAdelicGroupPoints F G))
  | some p => inferInstanceAs (MeasurableSpace (PlaceGroupPoints F G (.inr p.1)))

instance selectedBorel
    [∀ v : Langlands.Global.FinitePlace F, MeasurableSpace (PlaceGroupPoints F G (.inr v))]
    [∀ v : Langlands.Global.FinitePlace F, BorelSpace (PlaceGroupPoints F G (.inr v))]
    (p : Option places) : BorelSpace (SelectedGroup (G := G) p) :=
  match p with
  | none => inferInstanceAs (BorelSpace (InfiniteAdelicGroupPoints F G))
  | some p => inferInstanceAs (BorelSpace (PlaceGroupPoints F G (.inr p.1)))

/-- The projection onto an indexed local group. -/
def selectedProjection : (p : Option places) → Adeles →ₜ* SelectedGroup (G := G) p
  | none => infinite F G
  | some p => atPlace F G (.inr p.1)

/-- The inclusion of an indexed local group. -/
def selectedInsertion : (p : Option places) → SelectedGroup (G := G) p →ₜ* Adeles
  | none => ofInfinite F G
  | some p => ofPlaceContinuous F G (.inr p.1)

@[simp]
theorem selectedProjection_insert (p : Option places) (x : SelectedGroup (G := G) p) :
    selectedProjection p (selectedInsertion p x) = x := by
  cases p with
  | none => exact infinite_ofInfinite F G x
  | some p => exact atPlace_ofPlace_same F G (.inr p.1) x

theorem selectedProjection_insert_of_ne {p q : Option places} (h : q ≠ p)
    (x : SelectedGroup (G := G) p) : selectedProjection q (selectedInsertion p x) = 1 := by
  cases p with
  | none =>
    cases q with
    | none => exact (h rfl).elim
    | some q => exact finitePlace_of_infinite F G q.1 x
  | some p =>
    cases q with
    | none => exact infinite_of_finitePlace F G p.1 x
    | some q =>
      apply atPlace_ofPlace_of_ne
      intro eq
      exact h (congrArg some (Subtype.ext (Sum.inr.inj eq)))

theorem selectedInsertion_commute_of_one (p : Option places) (x : SelectedGroup (G := G) p)
    (z : Adeles) (hz : selectedProjection p z = 1) : Commute (selectedInsertion p x) z := by
  cases p with
  | none => exact commute_infinite_of_projection_one F G x z hz
  | some p => exact IsotypicTrace.ofPlace_mul_comm F G p.1 x hz

/-- The specified Haar measures on the local groups. -/
def selectedMeasure
    [∀ v : Langlands.Global.FinitePlace F, MeasurableSpace (PlaceGroupPoints F G (.inr v))]
    (μInf : MeasureTheory.Measure (InfiniteAdelicGroupPoints F G))
    (μp : ∀ p : places, MeasureTheory.Measure (PlaceGroupPoints F G (.inr p.1))) :
    (p : Option places) → MeasureTheory.Measure (SelectedGroup (G := G) p)
  | none => μInf
  | some p => μp p

instance selectedMeasure_isHaar
    [LocallyOfFiniteType G.X.hom]
    [∀ v : Langlands.Global.FinitePlace F, MeasurableSpace (PlaceGroupPoints F G (.inr v))]
    [∀ v : Langlands.Global.FinitePlace F, BorelSpace (PlaceGroupPoints F G (.inr v))]
    (μInf : MeasureTheory.Measure (InfiniteAdelicGroupPoints F G)) [μInf.IsHaarMeasure]
    (μp : ∀ p : places, MeasureTheory.Measure (PlaceGroupPoints F G (.inr p.1)))
    [∀ p, (μp p).IsHaarMeasure] (p : Option places) : (selectedMeasure μInf μp p).IsHaarMeasure :=
  match p with
  | none => inferInstanceAs μInf.IsHaarMeasure
  | some p => inferInstanceAs (μp p).IsHaarMeasure

end Adelic

end Langlands.TraceFormula.RestrictedTensor
