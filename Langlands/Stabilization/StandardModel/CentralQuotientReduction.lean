import Langlands.Stabilization.StandardModel.CentralClassWeights
import Langlands.Stabilization.StandardModel.SigmaConnected

/-! # Induction over proper connected centralizers in a central quotient -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.CentralQuotientReduction

open Endoscopy.Parameter Coefficient SigmaRecursion SigmaReductions CentralFibres CentralClassWeights

/-- Geometric facts about finite central isogenies and semisimple centralizers. -/
structure Geometry (D : Choices) : Prop where
  weyl : ∀ {n m : ℕ} {A : Subgroup (ComplexGL n)} {B : Subgroup (ComplexGL m)}
    (ha : Eligible A) (hb : Eligible B) (q : A →* B), CentralQuotient q →
    iWeight (D.weyl A ha) = iWeight (D.weyl B hb)
  elliptic : ∀ {n m : ℕ} {A : Subgroup (ComplexGL n)} {B : Subgroup (ComplexGL m)},
    Eligible A → Eligible B → ∀ q : A →* B, CentralQuotient q →
    ∀ s : A, Elliptic A s.val ↔ Elliptic B (q s).val
  image : ∀ {n m : ℕ} {A : Subgroup (ComplexGL n)} {B : Subgroup (ComplexGL m)},
    Eligible A → Eligible B → ∀ q : A →* B, CentralQuotient q →
    ∀ s : A, Proper s → (L s).map q = L (q s)
  reductive : ∀ {n : ℕ} {A : Subgroup (ComplexGL n)}, Eligible A →
    ∀ s : A, Proper s → Reductive (neutral (cent A s.val))

variable {n m : ℕ} {A : Subgroup (ComplexGL n)} {B : Subgroup (ComplexGL m)}
  {D : Choices} {q : A →* B}

theorem neutral_idem (A : Subgroup (ComplexGL n)) : neutral (neutral A) = neutral A := by
  let T := Subgroup.connectedComponentOfOne A
  let f : T → neutral A := fun x => ⟨x.val.val,⟨x.val,x.property,rfl⟩⟩
  have hf : Continuous f :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let _ : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_connectedComponent (x := (1 : A)))
  refine le_antisymm (neutral_le_self _) ?_
  rintro _ ⟨x,hx,rfl⟩
  let y : T := ⟨x,hx⟩
  have hm := hf.mapsTo_connectedComponent 1
    (show y ∈ connectedComponent (1 : T) by
      rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  exact ⟨f y,hm,rfl⟩

private theorem smaller (geo : Geometry D) (ha : Eligible A) {s : A} (hs : Proper s) :
    Eligible (neutral (cent A s.val)) :=
  ⟨geo.reductive ha s hs, neutral_idem _, hs.1.2⟩

private def dim (A : Subgroup (ComplexGL n)) := Module.finrank ℂ (matrixSpan A)

private def Below (D : Choices) (A : Subgroup (ComplexGL n)) : Prop :=
  ∀ {U : Subgroup (ComplexGL n)} {l : ℕ} {V : Subgroup (ComplexGL l)},
    dim U < dim A → Eligible U → Eligible V → ∀ p : U →* V, CentralQuotient p →
      value D U = value D V * (Nat.card p.ker : ℝ)⁻¹

private theorem weight_at_image (geo : Geometry D) (ha : Eligible A) (hb : Eligible B)
    (hq : CentralQuotient q) (ih : Below D A) {s : A} (hs : Proper s) :
    (Nat.card q.ker : ℝ) * term (value D) s =
      ((C s).relIndex (N q s) : ℝ) * term (value D) (q s) := by
  let _ := ker_finite ha hq
  have hs' := (proper_iff ha hb hq s (geo.elliptic ha hb q hq s)).mp hs
  have hlt : dim (neutral (cent A s.val)) < dim A :=
    Submodule.finrank_lt_finrank_of_lt (span_lt_of_cent_ne ha.2.1 _ hs.2)
  have he := geo.image ha hb q hq s hs
  obtain ⟨p,hp,hk⟩ := CentralClassWeights.restrict hq s he
  have hi := ih hlt (smaller geo ha hs) (smaller geo hb hs') p hp
  rw [hk] at hi
  have hw := weighted_index hq.1 hq.2.1 (L_le s) (value D (neutral (cent B (q s).val)))
  rw [he,← hi,← order ha.2.1,← order hb.2.1] at hw
  exact hw

private theorem weight (geo : Geometry D) (ha : Eligible A) (hb : Eligible B)
    (hq : CentralQuotient q) (ih : Below D A) {s : A} (hs : Proper s) {t : B}
    (he : IsConj (q s) t) :
    (Nat.card q.ker : ℝ) * term (value D) s =
      ((C s).relIndex (N q s) : ℝ) * term (value D) t := by
  obtain ⟨b,hb'⟩ := isConj_iff.mp he
  have hw := weight_at_image geo ha hb (post_central hq b) ih hs
  have ht : post q b s = t := hb'
  rw [post_ker,post_N,ht] at hw
  exact hw

private theorem off (geo : Geometry D) (ha : Eligible A) (hb : Eligible B)
    (hq : CentralQuotient q) (ih : Below D A) :
    offDiagonal (value D) A (D.reps A ha) = offDiagonal (value D) B (D.reps B hb) := by
  let _ := ker_finite ha hq
  have hR := D.elliptic A ha
  have hS := D.elliptic B hb
  rw [sum_rep _ hR,sum_rep _ hS]
  choose y hy using fun j => hq.1 (rep hS j)
  have he (s : A) := proper_iff ha hb hq s (geo.elliptic ha hb q hq s)
  refine sum_classes hq.1 hq.2.1 (rep hR) y (fun i => term (value D) (rep hR i))
    (fun j => term (value D) (rep hS j)) ?_ ?_ ?_
  · intro i
    simp_rw [hy]
    exact unique_rep hb.2.1 hS ((he _).mp (rep_proper hR i))
  · intro j z
    have hp : Proper (z.val * y j) := by
      apply (he _).mpr
      rw [map_mul,MonoidHom.mem_ker.mp z.property,one_mul,hy]
      exact rep_proper hS j
    simp_rw [isConj_comm (h := z.val * y j)]
    exact unique_rep ha.2.1 hR hp
  · intro i j hij
    rw [hy] at hij
    exact weight geo ha hb hq ih (rep_proper hR i) hij

private theorem finite_step (geo : Geometry D) {A : Subgroup (ComplexGL n)}
    {m : ℕ} {B : Subgroup (ComplexGL m)} {q : A →* B} (ha : Eligible A) (hb : Eligible B)
    (hq : CentralQuotient q) :
    iWeight (D.weyl A ha) = iWeight (D.weyl B hb) ∧
    offDiagonal (value D) A (D.reps A ha) = offDiagonal (value D) B (D.reps B hb) := by
  have ih : Below D A := by
    intro X l Y hlt hx hy p hp
    let _ := ker_finite hx hp
    obtain ⟨hi,ho⟩ := finite_step geo hx hy hp
    exact quotient_step D hx hy hp hi ho
  exact ⟨geo.weyl ha hb q hq,off geo ha hb hq ih⟩
termination_by dim A
decreasing_by exact hlt

theorem finite_input (geo : Geometry D) : FiniteCenterInput D :=
  fun _ _ ha hb _ hq => finite_step geo ha hb hq

theorem reduce (ht : SigmaUnionReduction.TorusConjugacy) (he : EnumerationInput)
    (t : TorusComparisonStatement) (q : CentralQuotientRealizations) (D : Choices)
    (geo : Geometry D) (hd : SigmaConnected.Disconnected (value D)) : SigmaStatement :=
  SigmaConnected.reduce ht he t q D (finite_input geo) hd

end Langlands.Stabilization.StandardModel.CentralQuotientReduction
