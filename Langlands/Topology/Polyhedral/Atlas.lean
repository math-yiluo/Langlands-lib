import Langlands.Topology.CellularSheaf.Polytopal
import Langlands.Topology.Polyhedral.AffineEquiv

/-! # Dimensions and carrier sums on polytopal face charts -/

noncomputable section
open Set
open scoped Classical
namespace Langlands.Topology.CellularSheaf

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

namespace SubdivisionAtlas
variable (A : SubdivisionAtlas P Q)

/-- The maximal face of the finite complex modelling the old face `p`. -/
def topFace (p : P) : (A.chart p).old.Face :=
  (A.chart p).coarseIndex.symm ⟨p,le_rfl⟩

theorem le_topFace (p : P) (F : (A.chart p).old.Face) : F ≤ A.topFace p := by
  rw [topFace, OrderIso.le_symm_apply]
  exact ((A.chart p).coarseIndex F).property

/-- The dimension in the old face's own chart. -/
def coarseDim (p : P) : ℕ := (A.topFace p).dim

/-- Compute the dimension of a fine cell in the chart of its carrier. -/
def fineDim (q : Q) : ℕ :=
  ((A.chart (A.carrier q)).fineIndex.symm ⟨q, (A.mem_patch q _).mpr le_rfl⟩).dim

theorem fineDim_eq {q : Q} {p : P} (hq : A.carrier q = p) (h : q ∈ A.patch p) :
    A.fineDim q = ((A.chart p).fineIndex.symm ⟨q,h⟩).dim := by
  subst p
  rfl

/-- The finite fibre over `p`, without any finiteness hypothesis on the ambient posets. -/
def fibre (p : P) : Finset Q := (A.isCarrier.finite p).toFinset

@[simp] theorem mem_fibre {p : P} {q : Q} : q ∈ A.fibre p ↔ A.carrier q = p := by
  simp [fibre]

theorem chart_fibre (p : P) (C : (A.chart p).fine.Face) :
    ((A.chart p).fineIndex C).val ∈ A.fibre p ↔ (A.chart p).subdiv.carrier C = A.topFace p := by
  rw [mem_fibre, A.carrier_chart]
  change ((A.chart p).coarseIndex ((A.chart p).subdiv.carrier
    ((A.chart p).fineIndex.symm ((A.chart p).fineIndex C)))).val = p ↔ _
  rw [OrderIso.symm_apply_apply, topFace, OrderIso.eq_symm_apply]
  exact ⟨fun he => Subtype.ext he, fun he => congrArg Subtype.val he⟩

/-- Reindex any sum depending on the dimension through one finite face chart. -/
theorem sum_fibre {M : Type*} [AddCommMonoid M] (p : P) (w : ℕ → M) :
    (∑ q ∈ A.fibre p, w (A.fineDim q)) =
    ∑ C : (A.chart p).fine.Face with (A.chart p).subdiv.carrier C = A.topFace p, w C.dim := by
  symm
  refine Finset.sum_bij (fun C _ => ((A.chart p).fineIndex C).val) ?_ ?_ ?_ ?_
  · exact fun C hC => (A.chart_fibre p C).mpr (Finset.mem_filter.mp hC).2
  · exact fun _ _ _ _ he => (A.chart p).fineIndex.injective (Subtype.ext he)
  · intro q hq
    have hm := (A.mem_patch q p).mpr (A.mem_fibre.mp hq).le
    obtain ⟨C,hC⟩ := (A.chart p).fineIndex.surjective ⟨q,hm⟩
    refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (A.chart_fibre p C).mp ?_⟩, ?_⟩
    · rw [hC]
      exact hq
    · exact congrArg Subtype.val hC
  · intro C hC
    have hm := A.mem_fibre.mp ((A.chart_fibre p C).mpr (Finset.mem_filter.mp hC).2)
    rw [A.fineDim_eq hm ((A.chart p).fineIndex C).property]
    simp

/-- The top-face equation in one finite chart gives the global carrier equation at `p`. -/
theorem euler_of_chart (p : P) (h : (A.chart p).subdiv.Balanced) :
    (∑ q ∈ A.fibre p, (-1 : ℤ) ^ A.fineDim q) = (-1 : ℤ) ^ A.coarseDim p := by
  rw [A.sum_fibre p (fun n => (-1 : ℤ) ^ n)]
  exact h (A.topFace p)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K L : Polyhedral.Complex V}

@[simp] theorem ofRefines_coarseDim (h : Polyhedral.Refines L K) (F : K.Face) :
    (ofRefines h).coarseDim F = F.dim := rfl

@[simp] theorem ofRefines_fineDim (h : Polyhedral.Refines L K) (C : L.Face) :
    (ofRefines h).fineDim C = C.dim := rfl

theorem ofRefines_fibre (h : Polyhedral.Refines L K) (F : K.Face) :
    (ofRefines h).fibre F = Finset.univ.filter (fun C => h.carrier C = F) := by
  ext C
  simp [ofRefines_carrier]

/-- The dimension sum over a single fibre is unchanged on restricting to its closed face. -/
theorem ofRefines_sum {M : Type*} [AddCommMonoid M] (h : Polyhedral.Refines L K)
    (F : K.Face) (w : ℕ → M) :
    (∑ C : L.Face with h.carrier C = F, w C.dim) =
    ∑ D : (L.restrict F.val).Face with (h.restrict F).carrier D =
      (⟨F.val,F.property,subset_rfl⟩ : (K.restrict F.val).Face), w D.dim := by
  have hs := (ofRefines h).sum_fibre F w
  simp only [ofRefines_fibre, ofRefines_fineDim] at hs
  exact hs

end SubdivisionAtlas

/-- Direct image under an affine equivalence, viewed as an isomorphism of cellular spaces. -/
def polyhedralMapIso {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (K : Polyhedral.Complex V) (e : V ≃ᵃ[ℝ] W) :
    (polyhedralCells K).Iso (polyhedralCells (K.map e)) :=
  affineIso e (K.mapFace e).toEquiv (fun _ => rfl)

end Langlands.Topology.CellularSheaf
