import Langlands.Stabilization.StandardModel.MatrixWeylStatement
import Langlands.Stabilization.StandardModel.SliceCharacters
import Langlands.LinearAlgebra.SimpleReflectionWords

/-! # The character action and its sign on a matrix torus chart -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.ChartWeyl

open Endoscopy.Parameter Coefficient CentralQuotientReduction WeylCoordinates RootOrientations
open Langlands.LinearAlgebra.DominantTriangular Langlands.LinearAlgebra.WeylCharacter

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {Q : BasedTorus G}

abbrev normalizer (Q : BasedTorus G) := TorusNormalizer.N (neutral G) Q.T
abbrev Aut (Q : BasedTorus G) := Lattice Q ≃ₗ[ℤ] Lattice Q

structure Data (Q : BasedTorus G) where
  J : Type
  [finite : Finite J]
  Φ : RootDatum J (Lattice Q) (Lattice Q)
  base : Φ.Base
  [reduced : Φ.IsReduced]
  pairing : ∀ x y, Φ.toLinearMap x y = ∑ k, x k * y k
  roots : ∀ α, α ∈ Set.range Φ.root ↔ root Q α
  positive : ∀ i, base.IsPos i ↔ Φ.root i ∈ Q.positive
  action : normalizer Q →* Aut Q
  induced : ∀ g : normalizer Q, ∀ α z z',
    g.val * (Q.chart.coord z').val = (Q.chart.coord z).val * g.val →
    torusCharacter (action g α) z = torusCharacter α z'
  kernel : action.ker = Q.T.subgroupOf (normalizer Q)
  image : action.range = reflectionGroup Φ

attribute [instance] Data.finite Data.reduced

theorem exists_data (hm : MatrixSchemeStatement) (hw : MatrixRootSchemeStatement)
    (hW : MatrixWeylStatement) (hr : Reductive G) (Q : BasedTorus G) : Nonempty (Data Q) := by
  let B : BasedTorus (neutral G) :=
    ⟨Q.T,Q.chart,by rw [neutral_idem]; exact Q.le,by rw [neutral_idem]; exact Q.maximal,
      Q.positive,by rw [neutral_idem]; exact Q.chamber⟩
  obtain ⟨J,hJ,Φ,b,a,hΦ,hp,hR,hb,ha,hk,hi⟩ := hW hm hw _ (TorusCentralizer.neutral_reductive hr)
    (neutral_idem _) B
  exact ⟨⟨J,Φ,b,hp,hR,hb,a,ha,hk,hi⟩⟩

namespace Data
variable (D : Data Q)

theorem action_eq (g : normalizer Q) (F : Change Q.chart Q.chart g.val) :
    D.action g = F.lattice := by
  apply LinearEquiv.ext
  intro a
  apply character_inj
  intro z
  obtain ⟨u,rfl⟩ := F.points.surjective z
  rw [D.induced g a _ u (by rw [F.conjugate]; group),F.pairing]

theorem mem (g : normalizer Q) : D.action g ∈ reflectionGroup D.Φ := by
  rw [← D.image]
  exact ⟨g,rfl⟩

theorem pos (a : Lattice Q) :
    a ∈ Q.positive ↔ a ∈ Set.range D.Φ.root ∧ a ∈ positiveCone D.Φ D.base := by
  constructor
  · intro h
    obtain ⟨_,_,e⟩ := Q.chamber
    obtain ⟨i,rfl⟩ := (D.roots a).mpr ((e a).mp h).1
    exact ⟨Set.mem_range_self i,(isPos_iff_mem D.base i).mp ((D.positive i).mpr h)⟩
  · rintro ⟨⟨i,rfl⟩,hi⟩
    exact (D.positive i).mp ((isPos_iff_mem D.base i).mpr hi)

def asRootMap (w : Aut Q) (hw : w ∈ reflectionGroup D.Φ) : RootMap Q Q where
  e := w
  roots a := by
    obtain ⟨σ,hσ⟩ := exists_perm_of_mem_reflectionGroup hw
    rw [← D.roots,← D.roots]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨σ i,(hσ i).1.symm⟩
    · rintro ⟨j,he⟩
      obtain ⟨i,rfl⟩ := σ.surjective j
      exact ⟨i,w.injective ((hσ i).1.trans he)⟩

theorem root_sign (f : RootMap Q Q) :
    f.sign = (-1 : ℚ) ^ (Q.positive.filter fun a => -f.e a ∈ Q.positive).card := by
  rw [f.sign_eq (LinearMap.toMatrix' f.e.toLinearMap) (fun a => by
    rw [LinearMap.toMatrix'_mulVec]; rfl)]
  simp only [rootSign,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_coe]

theorem simple_sign (i : D.base.support) (f : RootMap Q Q) (he : f.e = D.Φ.reflection i) :
    f.sign = -1 := by
  have hp : D.Φ.root i ∈ Q.positive :=
    (D.pos _).mpr ⟨Set.mem_range_self i.val,root_mem_positiveCone D.Φ D.base i⟩
  have h : (Q.positive.filter fun a => -f.e a ∈ Q.positive) = {D.Φ.root i} := by
    ext a
    rw [Finset.mem_filter,Finset.mem_singleton,he]
    constructor
    · rintro ⟨ha,hn⟩
      obtain ⟨⟨j,rfl⟩,hj⟩ := (D.pos a).mp ha
      by_contra hne
      have hji : j ≠ i.val := fun e => hne (congrArg _ e)
      have hpos := reflection_root_mem_of_ne D.base i.property hj hji
      rw [← RootPairing.root_reflectionPerm] at hn hpos
      exact neg_root_notMem_of_mem D.base hpos ((D.pos _).mp hn).2
    · rintro rfl
      exact ⟨hp,by rwa [RootPairing.reflection_apply_self,neg_neg]⟩
  rw [root_sign,h,Finset.card_singleton,pow_one]

theorem word_sign (L : List D.base.support) (f : RootMap Q Q) (he : f.e = word D.base L) :
    f.sign = (-1 : ℚ)^L.length := by
  induction L generalizing f with
  | nil =>
    have h : (Q.positive.filter fun a => -f.e a ∈ Q.positive) = ∅ := by
      apply Finset.filter_false_of_mem
      intro a ha
      obtain ⟨⟨i,rfl⟩,hi⟩ := (D.pos a).mp ha
      rw [he,word_nil]
      exact fun h => neg_root_notMem_of_mem D.base hi ((D.pos _).mp h).2
    rw [root_sign,h,Finset.card_empty,List.length_nil]
  | cons i L ih =>
    let g := D.asRootMap _ (word_mem D.base L)
    let r := D.asRootMap _ (reflection_mem_reflectionGroup (P := D.Φ) i.val)
    have eq : f = g.trans r := by
      cases f
      rw [word_cons] at he
      congr
    rw [eq,RootMap.sign_trans,ih g rfl,D.simple_sign i r rfl,List.length_cons,pow_succ]

theorem sign_det (f : RootMap Q Q) (hf : f.e ∈ reflectionGroup D.Φ) :
    f.sign = ((LinearMap.det f.e.toLinearMap : ℤ) : ℚ) := by
  obtain ⟨L,hL⟩ := exists_word_eq D.base hf
  rw [D.word_sign L f hL.symm,← hL,det_word]
  norm_cast

end Data
end Langlands.Stabilization.StandardModel.ChartWeyl
