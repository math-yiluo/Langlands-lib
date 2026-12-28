import Langlands.Stabilization.StandardModel.PolynomialDensity
import Langlands.Stabilization.StandardModel.FiniteComponentLift
import Mathlib.Topology.Baire.Lemmas

/-! # Testing algebraicity of the neutral component by nonvanishing -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.NeutralBaire

open Endoscopy.Parameter Coefficient LaurentImage MvPolynomial SigmaRecursion

variable {n : ℕ} {G : Subgroup (ComplexGL n)}

theorem preconnected (G : Subgroup (ComplexGL n)) : PreconnectedSpace (neutral G) := by
  apply isPreconnected_iff_preconnectedSpace.mp
  change IsPreconnected (Subtype.val '' connectedComponent (1 : G))
  exact isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn

theorem closed (ha : Algebraic G) : IsClosed (neutral G : Set (ComplexGL n)) := by
  change IsClosed (Subtype.val '' connectedComponent (1 : G))
  exact (FiniteComponentLift.closed ha).isClosedMap_subtype_val _ isClosed_connectedComponent

theorem locally_compact (ha : Algebraic G) : LocallyCompactSpace (neutral G) := by
  let _ : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))
  let _ : LocallyCompactSpace (ComplexGL n) :=
    inferInstanceAs (LocallyCompactSpace (Matrix (Fin n) (Fin n) ℂ)ˣ)
  exact (closed ha).locallyCompactSpace

theorem continuous (p : Equations n) :
    Continuous (fun x : G => eval (matrixCoords x.val) p) := by
  apply (MvPolynomial.continuous_eval p).comp
  apply continuous_pi
  rintro ⟨_|_,i,j⟩
  · exact (Units.continuous_val.comp (continuous_subtype_val.inv)).matrix_elem i j
  · exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j

private theorem simultaneous [PreconnectedSpace G] [BaireSpace G]
    {ι : Type} [Countable ι] (p q : ι → Equations n)
    (hp : ∀ i, ∃ z : G, eval (matrixCoords z.val) (p i) ≠ 0)
    (hq : ∀ i, ∃ z : G, eval (matrixCoords z.val) (q i) ≠ 0) :
    ∃ z : G, (∀ i, eval (matrixCoords z.val) (p i) ≠ 0) ∧
      ∀ i, eval (matrixCoords z.val) (q i) ≠ 0 := by
  let U (i) := {z : G | eval (matrixCoords z.val) (p i) ≠ 0} ∩
    {z : G | eval (matrixCoords z.val) (q i) ≠ 0}
  have op (r : Equations n) : IsOpen {z : G | eval (matrixCoords z.val) r ≠ 0} :=
    isOpen_ne_fun (continuous r) continuous_const
  have ho (i) : IsOpen (U i) := (op _).inter (op _)
  have hd (i) : Dense (U i) :=
    (PolynomialDensity.dense_eval G _ (hp i)).inter_of_isOpen_left
      (PolynomialDensity.dense_eval G _ (hq i)) (op _)
  obtain ⟨z,hz⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  exact ⟨z,fun i => (Set.mem_iInter.mp hz i).1,fun i => (Set.mem_iInter.mp hz i).2⟩

private theorem inverse_eval (p : Equations n) : ∃ q : Equations n,
    ∀ x : ComplexGL n, eval (matrixCoords x) q = eval (matrixCoords x⁻¹) p := by
  let s (u : Bool × Fin n × Fin n) := (!u.1,u.2)
  have he (x : ComplexGL n) : matrixCoords x ∘ s = matrixCoords x⁻¹ := by
    funext ⟨b,i,j⟩
    cases b <;> simp [s,matrixCoords]
  exact ⟨rename s p,fun x => by rw [eval_rename,he]⟩

theorem algebraic (ha : Algebraic G) {ι : Type} [Countable ι] (p : ι → Equations n)
    (h1 : ∀ i, eval (matrixCoords (1 : ComplexGL n)) (p i) ≠ 0)
    (h : ∀ x ∈ G, (∀ i, eval (matrixCoords x) (p i) ≠ 0) → x ∈ neutral G) :
    Algebraic (neutral G) := by
  let _ := preconnected G
  let _ := locally_compact ha
  apply algebraic_of_equations
  intro x hx
  have hxG : x ∈ G := by
    apply ha
    intro r hr
    let s : Fin n × Fin n → Bool × Fin n × Fin n := fun u => (true,u)
    have he (y : ComplexGL n) : eval (matrixCoords y) (rename s r) =
        eval (fun u => y.val u.1 u.2) r := by rw [eval_rename]; rfl
    rw [← he]
    exact hx _ fun y hy => (he y).trans (hr y (neutral_le_self _ hy))
  choose q hq using fun i => matrixCoords_translate x 1 (p i)
  have hn (i) : ∃ z : neutral G, eval (matrixCoords z.val) (q i) ≠ 0 := by
    by_contra! hn
    obtain ⟨r,hr⟩ := inverse_eval (q i)
    have hz := hx r (fun y hy => (hr y).trans (hn ⟨_,(neutral G).inv_mem hy⟩))
    rw [hr,hq,mul_inv_cancel,mul_one] at hz
    exact h1 i hz
  obtain ⟨z,hz,hz'⟩ := simultaneous p q (fun i => ⟨1,h1 i⟩) hn
  have hm := h (x * z.val) (G.mul_mem hxG (neutral_le_self _ z.property))
    (fun i => by simpa only [hq,mul_one] using hz' i)
  simpa using (neutral G).mul_mem hm ((neutral G).inv_mem (h z.val (neutral_le_self _ z.property) hz))

end Langlands.Stabilization.StandardModel.NeutralBaire
