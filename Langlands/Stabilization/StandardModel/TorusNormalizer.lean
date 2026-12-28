import Langlands.Stabilization.StandardModel.FiniteComponents
import Langlands.Stabilization.StandardModel.NormalizerEnumeration
import Langlands.Stabilization.StandardModel.TorusRange
import Langlands.Stabilization.StandardModel.CentralQuotientReduction
import Mathlib.Topology.Separation.CompletelyRegular

/-! # The normalizer and centralizer of a torus -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.TorusNormalizer

open Endoscopy.Parameter Coefficient MvPolynomial LaurentImage WeylCoordinates
  NormalizerEnumeration SigmaRecursion InfiniteCenter CentralQuotientReduction

variable {n : ℕ} {G T : Subgroup (ComplexGL n)}

def N (G T : Subgroup (ComplexGL n)) := G ⊓ Subgroup.normalizer (T : Set _)

private theorem transport (a : ComplexGL n) (b : Bool) (p : MvPolynomial (Fin n × Fin n) ℂ) :
    ∃ q : Equations n, ∀ x : ComplexGL n,
      let y := if b then x else x⁻¹
      eval (matrixCoords x) q = eval (fun ij => (y*a*y⁻¹).val ij.1 ij.2) p := by
  let F (ij : Fin n × Fin n) : Equations n :=
    ∑ k, (∑ j, X (b,ij.1,j) * C (a.val j k)) * X (!b,k,ij.2)
  refine ⟨bind₁ F p, fun x => ?_⟩
  change aeval (matrixCoords x) _ = aeval _ _
  rw [aeval_bind₁]
  congr 2
  funext ij
  cases b <;> simp [F,matrixCoords,Matrix.mul_apply]

theorem algebraic (hg : Algebraic G) (ht : Algebraic T) : Algebraic (N G T) := by
  apply algebraic_of_equations
  intro x hx
  have h (b : Bool) (a : ComplexGL n) (ha : a ∈ T) :
      (if b then x else x⁻¹) * a * (if b then x else x⁻¹)⁻¹ ∈ T := by
    apply ht
    intro p hp
    obtain ⟨q,hq⟩ := transport a b p
    rw [← hq x]
    apply hx
    intro y hy
    rw [hq]
    apply hp
    have hn : (if b then y else y⁻¹) ∈ Subgroup.normalizer (T : Set _) := by
      split
      · exact hy.2
      · exact (Subgroup.normalizer (T : Set (ComplexGL n))).inv_mem (x := y) hy.2
    exact (Subgroup.mem_normalizer_iff.mp hn a).mp ha
  refine ⟨hg x ?_,Subgroup.mem_normalizer_iff.mpr ?_⟩
  · intro p hp
    have he (y : ComplexGL n) : eval (matrixCoords y) (rename (fun ij => (true,ij)) p) =
        eval (fun ij => y.val ij.1 ij.2) p := by rw [eval_rename]; rfl
    rw [← he]
    exact hx _ fun y hy => (he y).trans (hp y hy.1)
  · intro a
    refine ⟨h true a, fun ha => ?_⟩
    simpa [mul_assoc] using h false _ ha

private theorem one_character {d : ℕ} (i : Fin d) (z : Fin d → ℂˣ) :
    torusCharacter (Pi.single i 1) z = (z i).val := by
  unfold torusCharacter
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem central (G : Subgroup (ComplexGL n)) (c : TorusChart T) :
    neutral (N G T) ≤ Subgroup.centralizer (T : Set _) := by
  intro x hx
  apply Subgroup.mem_centralizer_iff.mpr
  intro y hy
  obtain ⟨z,hz⟩ := c.coord.surjective ⟨y,hy⟩
  have ey : (c.coord z).val = y := congrArg Subtype.val hz
  let A := neutral (N G T)
  let f (a : A) := a.val * y * a.val⁻¹
  let u (p : Fin c.rank → Fin c.rank → ℤ) :=
    (c.coord (fun i => ∏ j, z j ^ p i j)).val
  have hs : Set.range f ⊆ Set.range u := by
    rintro _ ⟨a,rfl⟩
    have hn := (neutral_le_self _ a.property).2
    obtain ⟨F⟩ := change_exists c c (Subgroup.mem_normalizer_iff.mp hn)
    let p := fun i => F.lattice.symm (Pi.single i 1)
    have he : (fun i => ∏ j, z j ^ p i j) = F.points z := by
      funext i
      apply Units.ext
      change Units.coeHom ℂ (∏ j, z j ^ p i j) = _
      rw [map_prod]
      change torusCharacter (p i) z = _
      rw [← F.pairing, show F.lattice (p i) = _ from F.lattice.apply_symm_apply _,one_character]
    exact ⟨p,by unfold u; rw [he,F.conjugate,ey]⟩
  have hf : Continuous f :=
    (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.inv
  let _ : PreconnectedSpace A := NeutralBaire.preconnected (N G T)
  have h := ((Set.countable_range u).mono hs).isTotallyDisconnected _ Set.Subset.rfl
    (isPreconnected_range hf)
  have he := h (Set.mem_range_self (f := f) (1 : A)) (Set.mem_range_self (f := f) ⟨x,hx⟩)
  simpa [f,eq_mul_inv_iff_mul_eq] using he

theorem finite (hg : Algebraic G) (c : TorusChart T)
    (ht : neutral (G ⊓ Subgroup.centralizer (T : Set _)) ≤ T) :
    Finite (classes G T) := by
  have h : neutral (N G T) ≤ T := by
    rw [← neutral_idem (N G T)]
    exact (neutral_mono (le_inf ((neutral_le_self _).trans inf_le_left) (central G c))).trans ht
  choose f hf hn he using fun i : classes G T => i.property
  let r (i : classes G T) : N G T := ⟨(f i)⁻¹, (N G T).inv_mem ⟨hf i,hn i⟩⟩
  apply FiniteComponents.separated (algebraic hg c.closed) r
  intro i j hij
  apply Subtype.ext
  rw [← he, ← he, same]
  simpa [r] using h hij

theorem exists_weyl (hg : Algebraic G) (c : TorusChart T) (hT : T ≤ neutral G)
    (ht : neutral (G ⊓ Subgroup.centralizer (T : Set _)) ≤ T) : Nonempty (WeylFibre G G) := by
  let _ := finite hg c ht
  obtain ⟨D,_⟩ := exists_fibre c hT
  exact ⟨D⟩

end Langlands.Stabilization.StandardModel.TorusNormalizer
