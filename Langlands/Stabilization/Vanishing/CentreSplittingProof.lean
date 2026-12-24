import Langlands.Stabilization.Vanishing.CentreSplitting
import Langlands.Endoscopy.Weighted.EllipticLiftCentersProof

/-! # Fixed centres on the support of splitting -/

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.Weighted
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Vanishing

variable {D : BasedDatum.{0,0,0}} {E : Type*} [AddCommGroup E] [Module ℝ E]
  {ι : Type*} {U : Submodule ℝ E} {W : ι → Submodule ℝ E} {inc : ∀ i, U ≤ W i}

/-- Intersecting the kernels imposes the sum of their character lattices. -/
theorem isTorusKernel_iInf (L : ι → Subgroup (DualTorus D))
    (alg : ∀ i, IsTorusKernel D (L i)) : IsTorusKernel D (⨅ i, L i) := by
  choose B hB using alg
  refine ⟨⨆ i, B i, ?_⟩
  ext t
  rw [Subgroup.mem_iInf]
  simp only [hB]
  constructor
  · intro ht y hy
    have hk : (⨆ i, B i) ≤ t.toAdditiveRight.ker :=
      iSup_le fun i x hx => congrArg Additive.ofMul (ht i (.ofAdd x) hx)
    exact congrArg Additive.toMul (show t.toAdditiveRight y.toAdd = 0 from hk hy)
  · exact fun ht i y hy => ht y ((le_iSup B i) (show y.toAdd ∈ B i from hy))

private theorem realSubtorus_le {P Q : Submodule ℝ (DualDirections D)} (h : P ≤ Q) :
    realSubtorus D P ≤ realSubtorus D Q :=
  fun _ ht y hy => ht y fun v hv => hy v (h hv)

/-- Injectivity detects the common central directions. -/
theorem CentreChart.finiteQuotient [Nonempty ι] (C : CentreChart D U W)
    (hinj : Function.Injective (splittingDiagonal U W inc)) :
    Finite (LeviCharacterQuotient C.L C.G) := by
  have hL := isTorusKernel_iInf C.L C.algebraicL
  have hdir : torusDirections D (⨅ i, C.L i) ≤ torusDirections D C.G := by
    intro v hv
    have hvL (i : ι) : v ∈ torusDirections D (C.L i) :=
      torusDirections_mono (iInf_le C.L i) hv
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hr : v ∈ LinearMap.range C.coord := by
      rw [C.directionsR]
      exact torusDirections_mono (C.leR i) (hvL i)
    obtain ⟨x, rfl⟩ := hr
    change x ∈ (torusDirections D C.G).comap C.coord
    rw [C.directionsG]
    apply (Submodule.Quotient.mk_eq_zero U).mp
    apply hinj
    rw [map_zero]
    funext j
    apply (Submodule.Quotient.mk_eq_zero (W j)).mpr
    rw [← C.directionsL j]
    exact hvL j
  have hi : C.G.relIndex (⨅ i, C.L i) ≠ 0 :=
    ((realDualTorus D D).2.2.2 _ hL).2 _ C.algebraicG |>.mpr hdir
  exact Subgroup.index_ne_zero_iff_finite.mp hi

/-- A lift of one coordinate is in every other kernel. -/
theorem splittingDiagonal_separate (hsur : Function.Surjective (splittingDiagonal U W inc))
    (x : E) (i : ι) : ∃ y : E, x - y ∈ W i ∧ ∀ j, j ≠ i → y ∈ W j := by
  classical
  obtain ⟨q, hq⟩ := hsur (Pi.single i ((W i).mkQ x))
  obtain ⟨y, rfl⟩ := U.mkQ_surjective q
  refine ⟨y, ?_, ?_⟩
  · have hi := congrFun hq i
    rw [Pi.single_eq_same] at hi
    exact (Submodule.Quotient.eq (W i)).mp hi.symm
  · intro j hj
    have hjq := congrFun hq j
    rw [Pi.single_eq_of_ne hj] at hjq
    exact (Submodule.Quotient.mk_eq_zero (W j)).mp hjq

/-- First separate real directions, then pass to products of subtori. -/
theorem CentreChart.separate (C : CentreChart D U W)
    (hsur : Function.Surjective (splittingDiagonal U W inc)) (i : ι) :
    dualNeutral D C.R ≤ dualNeutral D (C.L i) ⊔
      ⨅ j, ⨅ (_ : j ≠ i), dualNeutral D (C.L j) := by
  let P := ⨅ j, ⨅ (_ : j ≠ i), torusDirections D (C.L j)
  have hdir : torusDirections D C.R ≤ torusDirections D (C.L i) ⊔ P := by
    rw [← C.directionsR]
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hi, ho⟩ := splittingDiagonal_separate hsur x i
    refine Submodule.mem_sup.mpr ⟨C.coord (x-y), ?_, C.coord y, ?_, ?_⟩
    · exact (show x-y ∈ (torusDirections D (C.L i)).comap C.coord by
        rw [C.directionsL]; exact hi)
    · simp only [P, Submodule.mem_iInf]
      intro j hj
      change y ∈ (torusDirections D (C.L j)).comap C.coord
      rw [C.directionsL]
      exact ho j hj
    · rw [← map_add, sub_add_cancel]
  have hn := (realDualTorus D D).2.2.2
  rw [(hn C.R C.algebraicR).1, (hn _ (C.algebraicL i)).1]
  refine (realSubtorus_le hdir).trans ?_
  rw [realSubtorus_sup]
  refine sup_le_sup_left ?_ _
  refine le_iInf fun j => le_iInf fun hj => ?_
  rw [(hn _ (C.algebraicL j)).1]
  exact realSubtorus_le (iInf₂_le j hj)

theorem centreSplitting (D : BasedDatum.{0,0,0}) (E : Type*) [AddCommGroup E]
    [Module ℝ E] (ι : Type*) [Nonempty ι] (U : Submodule ℝ E) (W : ι → Submodule ℝ E)
    (inc : ∀ i, U ≤ W i) (hsplit : Function.Bijective (splittingDiagonal U W inc))
    (C : CentreChart D U W) : CentreSplittingStatement D E ι U W inc hsplit C := by
  exact ⟨C.finiteQuotient hsplit.1, C.separate hsplit.2⟩

end Langlands.Stabilization.Vanishing
