import Langlands.Stabilization.StandardModel.WeylCoordinates
import Langlands.Stabilization.StandardModel.RootOrientations
import Langlands.Stabilization.StandardModel.MatrixTangent

/-! # Well-definedness of the Weyl number on unions of components -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.WeylIndependence

open Endoscopy.Parameter Coefficient SigmaUnionReduction WeylCoordinates RootOrientations
open Tangent MvPolynomial

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {b : ComplexGL n}
  {P Q : BasedTorus G} {S : Set (ComplexGL n)}

theorem conj_mem (hb : b ∈ G) {x} (hx : x ∈ neutral G) : b * x * b⁻¹ ∈ neutral G := by
  obtain ⟨t,ht,rfl⟩ := hx
  exact ⟨_,Subgroup.Normal.conj_mem (inferInstance :
    (Subgroup.connectedComponentOfOne G).Normal) t ht (⟨b,hb⟩ : G),rfl⟩

theorem tangent_conj (hb : b ∈ G) {V} (hv : Tangent (neutral G) V) :
    Tangent (neutral G) (b.val * V * (b⁻¹).val) := by
  intro p hp
  have he : Tangent.slope V (bind₁ (conjugate b) p) = 0 := by
    apply hv
    intro x hx
    have hs (v : Fin n × Fin n → ℂ) :
        eval v (bind₁ (conjugate b) p) = eval (fun k => eval v (conjugate b k)) p := by
      change aeval v _ = aeval _ _
      rw [aeval_bind₁]; rfl
    rw [hs]
    simp only [conjugate_eval]
    exact hp _ (conj_mem hb hx)
  suffices h : Tangent.slope V (bind₁ (conjugate b) p) =
      1 * Tangent.slope (b.val * V * (b⁻¹).val) p by
    rw [h,one_mul] at he
    exact he
  unfold Tangent.slope
  rw [aeval_bind₁]
  apply path_coeff
  · intro k
    rw [constant,line_zero]
    simpa using conjugate_eval b 1 k
  · intro k
    rw [line_one,one_mul]
    simp only [conjugate, map_sum, map_mul, aeval_C, aeval_X, Polynomial.algebraMap_apply,
      Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, line_one,
      Matrix.mul_apply]
    rfl

private theorem root_forward (hb : b ∈ G) (F : Change P.chart Q.chart b)
    {a} (ha : root P a) : root Q (F.lattice a) := by
  obtain ⟨hn,V,hV,ht,he⟩ := ha
  refine ⟨fun hz => hn (F.lattice.injective (hz.trans (map_zero F.lattice).symm)),
    b.val * V * (b⁻¹).val,?_,tangent_conj hb ht,?_⟩
  · intro h
    apply hV
    have h' := congrArg (fun x => (b⁻¹).val * x * b.val) h
    simpa [Matrix.mul_assoc,Units.inv_mul_cancel_left] using h'
  · intro y
    obtain ⟨z,rfl⟩ := F.points.surjective y
    rw [F.pairing,F.conjugate]
    simp only [Units.val_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]
    rw [← Matrix.mul_assoc (P.chart.coord z).val.val V,he z,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]

def rootMap (hb : b ∈ G) (F : Change P.chart Q.chart b) : RootMap P Q where
  e := F.lattice
  roots a := by
    refine ⟨root_forward hb F,fun h => ?_⟩
    have ha := root_forward (G.inv_mem hb) F.symm h
    change root P (F.lattice.symm (F.lattice a)) at ha
    rwa [F.lattice.symm_apply_apply] at ha

theorem action_map (D : WeylFibre G S) (hS : S ⊆ G) (w : D.W) :
    ∃ f : RootMap D.base D.base, ∀ a, f.e a = (D.action w).mulVec a := by
  have h : Carries D.base.T D.base.T (D.rep w) := Subgroup.mem_normalizer_iff.mp (D.mem w).2
  obtain ⟨F⟩ := change_exists D.base.chart D.base.chart h
  refine ⟨rootMap (hS (D.mem w).1) F, fun a => character_inj ?_⟩
  intro y
  obtain ⟨z,rfl⟩ := F.points.surjective y
  rw [D.induced w a _ z (by rw [F.conjugate]; group)]
  exact F.pairing _ _

theorem signs (D D' : WeylFibre G S) (hS : S ⊆ G) (hb : b ∈ G)
    (F : Change D.base.chart D'.base.chart b)
    (w : D.W) (w' : D'.W) (hm : (D'.rep w')⁻¹ * (b * D.rep w * b⁻¹) ∈ D'.base.T) :
    rootSign D.base.positive (D.action w) = rootSign D'.base.positive (D'.action w') := by
  obtain ⟨f,hf⟩ := action_map D hS w
  obtain ⟨g,hg⟩ := action_map D' hS w'
  rw [← f.sign_eq _ hf, ← g.sign_eq _ hg]
  refine (rootMap hb F).conjugate f g (fun a => ?_)
  rw [hg,hf]
  exact intertwine F w w' hm a

theorem match_injective (hS : ComponentUnion G S) (D D' : WeylFibre G S)
    (hb : b ∈ neutral G) (h : Carries D.base.T D'.base.T b) :
    ∃ f : D.W → D'.W, Function.Injective f ∧
      ∀ w, (D'.rep (f w))⁻¹ * (b * D.rep w * b⁻¹) ∈ D'.base.T := by
  have hm (w : D.W) : b * D.rep w * b⁻¹ ∈ S := by
    apply hS.2 _ (D.mem w).1
    apply same.mp
    rw [mul_assoc]
    refine Eq.trans ?_ (right_mul (hS.1 (D.mem w).1) ((neutral G).inv_mem hb))
    apply same.mpr
    change b * (D.rep w * b⁻¹) * (D.rep w * b⁻¹)⁻¹ ∈ neutral G
    rwa [mul_inv_cancel_right]
  choose f hf using fun w =>
    (D'.complete _ (hm w) (normalizer_map h h (D.mem w).2)).exists
  refine ⟨f,?_,hf⟩
  intro i j hij
  have hi := hf i
  rw [hij] at hi
  have ht := D'.base.T.mul_mem (D'.base.T.inv_mem hi) (hf j)
  have hn : (D.rep i)⁻¹ * D.rep j ∈ D.base.T := by
    apply (h _).mpr
    simpa [mul_assoc] using ht
  exact (D.complete _ (D.mem j).1 (D.mem j).2).unique hn (by simp)

theorem independent (ht : TorusConjugacy) (hr : Reductive G) (hS : ComponentUnion G S)
    (D D' : WeylFibre G S) : weylSize D = weylSize D' ∧ iWeight D = iWeight D' := by
  let _ := D.finite
  let _ := D'.finite
  obtain ⟨b,hb,h⟩ := ht G hr D.base D'.base 1 G.one_mem
  rw [mul_one] at h
  obtain ⟨F⟩ := change_exists D.base.chart D'.base.chart h
  obtain ⟨f,hf,hf'⟩ := match_injective hS D D' hb h
  obtain ⟨g,hg,_⟩ := match_injective hS D' D ((neutral G).inv_mem hb) (inverse_carries h)
  have hc := le_antisymm (Fintype.card_le_of_injective f hf) (Fintype.card_le_of_injective g hg)
  have he := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hc⟩
  refine ⟨hc, ?_⟩
  have hb' : b ∈ G := by obtain ⟨x,_,rfl⟩ := hb; exact x.property
  simp only [iWeight,weylWeight,Finset.sum_filter,hc]
  congr 2
  refine Fintype.sum_bijective f he _ _ ?_
  intro w
  rw [det_equal F.lattice (intertwine F w (f w) (hf' w)),
    signs D D' hS.1 hb' F w (f w) (hf' w)]

end Langlands.Stabilization.StandardModel.WeylIndependence
