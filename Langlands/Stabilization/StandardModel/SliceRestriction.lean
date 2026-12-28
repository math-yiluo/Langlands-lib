import Langlands.Stabilization.StandardModel.SliceDimensions
import Langlands.Stabilization.StandardModel.SliceFull

/-! # Restriction of ambient roots to a regular slice -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.RegularSlice

open Endoscopy.Parameter Coefficient SigmaRecursion CentralQuotientReduction
  MatrixTangentLie TangentExp WeylCoordinates
open WeylDisplacement (point covers)
open RootParity (Points chi)
open RootOrientations (Lattice)

variable {n : ℕ} {G A : Subgroup (ComplexGL n)}

theorem refine_space {I J : Type} (p : I → Submodule ℂ (Mat n)) (q : J → Submodule ℂ (Mat n))
    (hq : iSupIndep q) (hs : iSup p = iSup q) (f : I → J)
    (hf : ∀ i, p i ≤ q (f i)) (j : J) :
    q j = ⨆ i : {i // f i = j}, p i.val := by
  let V := ⨆ i : {i // f i = j}, p i.val
  let W := ⨆ k, ⨆ (_ : k ≠ j), q k
  have hv : V ≤ q j := iSup_le fun i => by simpa only [i.property] using hf i.val
  have hs' : iSup p ≤ V ⊔ W := by
    apply iSup_le
    intro i
    by_cases h : f i = j
    · exact (le_iSup (fun r : {i // f i = j} => p r.val) ⟨i,h⟩).trans le_sup_left
    · have he : q (f i) ≤ W := (le_iSup (fun _ : f i ≠ j => q (f i)) h).trans
        (le_iSup (fun k => ⨆ (_ : k ≠ j), q k) (f i))
      exact (hf i).trans (he.trans le_sup_right)
  refine le_antisymm ?_ hv
  intro x hx
  have h : x ∈ iSup p := by rw [hs]; exact le_iSup q j hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (hs' h)
  have hz' : z ∈ q j := by simpa using (q j).sub_mem hx (hv hy)
  have ez : z = 0 := (Submodule.disjoint_def.mp (hq j)) z hz' hz
  rwa [ez,add_zero]

variable (B : BasedTorus A) (Q : BasedTorus G) (hl : B.T ≤ Q.T)

def embedding : Points B.chart.rank →* Points Q.chart.rank :=
  Q.chart.coord.symm.toMonoidHom.comp ((Subgroup.inclusion hl).comp B.chart.coord.toMonoidHom)

theorem embed_point (z) : point Q (embedding B Q hl z) = point B z := by
  change (Q.chart.coord (Q.chart.coord.symm (Subgroup.inclusion hl (B.chart.coord z)))).val = _
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem restriction_exists : ∃ r : Lattice Q →ₗ[ℤ] Lattice B,
    ∀ a z, torusCharacter (r a) z = torusCharacter a (embedding B Q hl z) := by
  choose r hr using pull B.chart Q.chart (embedding B Q hl) 1
    (fun z => by simpa using! embed_point B Q hl z)
  let R := AddMonoidHom.mk' r (fun a b =>
    character_inj fun z => by rw [hr,character_add,character_add,hr,hr])
  exact ⟨R.toIntLinearMap,hr⟩

def restriction : Lattice Q →ₗ[ℤ] Lattice B := (restriction_exists B Q hl).choose

theorem restrict_eval (a z) :
    torusCharacter (restriction B Q hl a) z = torusCharacter a (embedding B Q hl z) :=
  (restriction_exists B Q hl).choose_spec a z

theorem restrict_weight (ha : Algebraic G) (a : Lattice Q) :
    MatrixRootLine.weight ha.neutral Q.chart a ≤
      MatrixRootLine.weight ha.neutral B.chart (restriction B Q hl a) := by
  rintro X ⟨ht,hw⟩
  refine ⟨ht,fun z => ?_⟩
  rw [restrict_eval]
  have h : (Q.chart.coord (embedding B Q hl z)).val = (B.chart.coord z).val :=
    embed_point B Q hl z
  simpa only [h] using hw (embedding B Q hl z)

theorem restrict_root (hr : Reductive G)
    (hc : neutral G ⊓ Subgroup.centralizer (B.T : Set _) = Q.T)
    {a : Lattice Q} (ha : IsRoot (neutral G) Q.chart a) :
    IsRoot (neutral G) B.chart (restriction B Q hl a) := by
  obtain ⟨hne,X,hX,ht,hw⟩ := ha
  have h := restrict_weight B Q hl hr.1 a (show X ∈ MatrixRootLine.weight hr.1.neutral
    Q.chart a from ⟨ht,hw⟩)
  refine ⟨?_,X,hX,h⟩
  intro he
  have hcurve (t) : curve X t ∈ Q.T := by
    rw [← hc]
    refine ⟨curve_mem hr.1.neutral ht t,Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro x hx
    obtain ⟨z,rfl⟩ := covers B hx
    have e : adj (point B z) X = X := by
      have e' := WeylRestriction.adj_weight B h.2 z
      rw [he] at e'
      simpa [torusCharacter] using! e'
    rw [← mul_inv_eq_iff_eq_mul,← adj_curve,e]
  apply hne
  apply character_inj
  intro z
  have fix : adj (Q.chart.coord z).val X = X := by
    apply ExponentialQuotient.curve_inj
    funext t
    rw [adj_curve,mul_inv_eq_iff_eq_mul]
    exact commutes Q.chart (Q.chart.coord z).property (hcurve t)
  rw [WeylRestriction.adj_weight Q hw z] at fix
  exact smul_left_injective ℂ hX (fix.trans (by simp [torusCharacter]))

def Ordered : Prop :=
  ∀ a, a ∈ Q.positive ↔ IsRoot (neutral G) Q.chart a ∧
    SliceSpectrum.positive G B (restriction B Q hl a)

theorem ambient_card (hm : MatrixSchemeStatement) (hw : MatrixRootSchemeStatement)
    (hr : Reductive G) (ho : Ordered B Q hl) (a : Lattice B)
    (ha : SliceSpectrum.positive G B a) :
    (Q.positive.filter fun α => restriction B Q hl α = a).card =
      Module.finrank ℂ (MatrixRootLine.weight hr.1.neutral B.chart a) := by
  let S := Q.positive.filter fun α => restriction B Q hl α = a
  let L (i : S) := MatrixRootLine.weight hr.1.neutral Q.chart i.val
  have hred := TorusCentralizer.neutral_reductive hr
  obtain ⟨hi,hT⟩ := MatrixRootLine.decomposition hm hw hred (neutral_idem _) Q.chart Q.le
  obtain ⟨hj,hA⟩ := MatrixRootLine.decomposition hm hw hred (neutral_idem _) B.chart (hl.trans Q.le)
  have hd (i : S) : Module.finrank ℂ (L i) = 1 :=
    (MatrixRootLine.line hm hw hred (neutral_idem _) Q.chart Q.le Q.maximal
      ((ho i.val).mp (Finset.mem_filter.mp i.property).1).1).2
  have he := refine_space _ _ hj (hT.trans hA.symm) (restriction B Q hl)
    (restrict_weight B Q hl hr.1) a
  have hsup : iSup L = MatrixRootLine.weight hr.1.neutral B.chart a := by
    refine le_antisymm (iSup_le fun i => ?_) ?_
    · have e : restriction B Q hl i.val = a := (Finset.mem_filter.mp i.property).2
      exact (restrict_weight B Q hl hr.1 i.val).trans (by rw [e])
    · rw [he]
      apply iSup_le
      intro i
      by_cases h : MatrixRootLine.weight hr.1.neutral Q.chart i.val = ⊥
      · exact h.le.trans bot_le
      have hne : i.val ≠ 0 := by
        intro e
        have he' := i.property
        rw [e,map_zero] at he'
        rw [← he'] at ha
        simp [SliceSpectrum.positive] at ha
      have hroot := (MatrixRootLine.root_iff hr.1.neutral Q.chart i.val).mpr ⟨hne,h⟩
      have hmem : i.val ∈ S := Finset.mem_filter.mpr
        ⟨(ho _).mpr ⟨hroot,by rwa [i.property]⟩,i.property⟩
      exact le_iSup L ⟨i.val,hmem⟩
  rw [← hsup,SliceSpectrum.dimension_lines L (hi.comp Subtype.val_injective) hd,Fintype.card_coe]

end Langlands.Stabilization.StandardModel.RegularSlice
