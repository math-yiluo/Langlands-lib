import Langlands.Stabilization.StandardModel.MaximalTorus
import Langlands.Stabilization.StandardModel.TorusIsogeny

/-! Rank of a matrix torus and rigidity of inclusions in equal rank. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.MaximalTorus

open Endoscopy.Parameter Coefficient LaurentImage WeylCoordinates TangentExp TorusLattice

variable {n d e : ℕ} {G T U : Subgroup (ComplexGL n)}

private theorem rank_le_of_injective (f : Points d →* Points e)
    (hf : Function.Injective f) : d ≤ e := by
  have : Finite f.ker := by rw [f.ker_eq_bot hf]; infer_instance
  exact TorusIsogeny.torsion f

theorem bound (c : TorusChart T) : c.rank ≤ Module.finrank ℂ (Mat n) := by
  obtain ⟨s,A,h,_,ho⟩ := ProjectionDeterminants.projections c
  let I := {a : s // A a.val ≠ 0}
  let B (i : I) := A i.val.val
  have hi : LinearIndependent ℂ B := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have he : B i * (∑ j, g j • B j) = g i • B i := by
      rw [Finset.mul_sum,Finset.sum_eq_single i]
      · simp [B,ho]
      · intro j _ hj
        have hn : j.val ≠ i.val := fun h => hj (Subtype.ext h)
        simp [B,ho,hn]
      · simp
    rw [hg,mul_zero] at he
    exact (smul_eq_zero.mp he.symm).resolve_right i.property
  refine le_trans ?_ hi.fintype_card_le_finrank
  let b := (Fintype.equivFin I).symm
  let f : Points c.rank →* Points (Fintype.card I) :=
    { toFun := fun z i => (evaluate z (b i).val.val).toMul
      map_one' := by ext; simp [evaluate]
      map_mul' := by intro x y; funext i; rw [evaluate_mul]; rfl }
  apply rank_le_of_injective f
  intro x y he
  apply c.coord.injective
  apply Subtype.ext
  apply Units.ext
  rw [h,h]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : A a.val = 0
  · simp [ha]
  obtain ⟨i,hi⟩ := b.surjective ⟨a,ha⟩
  have hv := congrArg Units.val (congrFun he i)
  change ((evaluate x (b i).val.val).toMul : ℂ) = ((evaluate y (b i).val.val).toMul : ℂ) at hv
  rw [hi,evaluate_val,evaluate_val] at hv
  exact congrArg (fun t : ℂ => t • A a.val) hv

private theorem onto (f : Points d →* Points e) (hf : Function.Injective f)
    (hd : d = e) (h : ∀ a : Lattice e, ∃ b : Lattice d,
      ∀ z, torusCharacter b z = torusCharacter a (f z)) : Function.Surjective f := by
  subst e
  choose g hg using h
  let L : Lattice d →+ Lattice d :=
    { toFun := g
      map_zero' := character_inj fun z => by rw [hg]; simp [torusCharacter]
      map_add' := fun a b => character_inj fun z => by
        rw [hg,character_add,character_add,hg,hg] }
  let M := LinearMap.toMatrix' L.toIntLinearMap
  have pair (z) (a) : evaluate z (M.mulVec a) = evaluate (f z) a := by
    apply Additive.toMul.injective
    apply Units.ext
    rw [evaluate_val,evaluate_val,show M.mulVec a = g a from by
      change Matrix.toLin' (LinearMap.toMatrix' L.toIntLinearMap) a = _
      rw [Matrix.toLin'_toMatrix']
      rfl]
    exact hg a z
  have hm : M.det ≠ 0 := by
    intro hz
    obtain ⟨v,hv,he⟩ := singular hz
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    obtain ⟨x,hx⟩ := zpow_surjective hi (-1 : ℂˣ)
    have eq : (fun j => x ^ v j) = (1 : Points d) := by
      apply hf
      rw [map_one]
      apply evaluate_injective
      refine DFunLike.ext _ _ fun a => ?_
      rw [← pair,he]
      simp [evaluate]
    have h1 : (-1 : ℂˣ) = 1 := hx.symm.trans (congrFun eq i)
    have h2 := congrArg Units.val h1
    norm_num at h2
  intro y
  obtain ⟨z,hz⟩ := image_full hm y
  exact ⟨z, evaluate_injective (DFunLike.ext _ _ fun a => (pair z a).symm.trans (hz a))⟩

theorem rigidity (c : TorusChart T) (b : TorusChart U) (ht : T ≤ U)
    (hr : b.rank ≤ c.rank) : U = T := by
  let f := b.coord.symm.toMonoidHom.comp ((Subgroup.inclusion ht).comp c.coord.toMonoidHom)
  have hi : Function.Injective f :=
    b.coord.symm.injective.comp ((Subgroup.inclusion_injective ht).comp c.coord.injective)
  have he (z) : (b.coord (f z)).val = (c.coord z).val := by simp [f]
  have hp := pull c b f 1 (fun z => by simp [he])
  have hs := onto f hi (le_antisymm (rank_le_of_injective f hi) hr) hp
  refine le_antisymm ?_ ht
  intro x hx
  obtain ⟨z,hz⟩ := b.coord.surjective ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := hs z
  have h : (c.coord y).val = x := (he y).symm.trans (congrArg Subtype.val hz)
  exact h ▸ (c.coord y).property

theorem exists_over (c : TorusChart T) (ht : T ≤ neutral G) :
    ∃ P : BasedTorus G, T ≤ P.T := by
  let S := (Finset.Iic (Module.finrank ℂ (Mat n))).filter fun k =>
    ∃ U, T ≤ U ∧ U ≤ neutral G ∧ ∃ b : TorusChart U, b.rank = k
  have mem {U} (b : TorusChart U) (hu : T ≤ U) (hg : U ≤ neutral G) :
      b.rank ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (bound b),U,hu,hg,b,rfl⟩
  obtain ⟨k,hk,hm⟩ := S.exists_max_image id ⟨_,mem c le_rfl ht⟩
  obtain ⟨U,hu,hg,b,rfl⟩ := (Finset.mem_filter.mp hk).2
  have h : ∀ V, U ≤ V → V ≤ neutral G → Nonempty (TorusChart V) → V = U := by
    rintro V hv hv' ⟨a⟩
    exact rigidity b a hv (hm _ (mem a (hu.trans hv) hv'))
  obtain ⟨P,hP⟩ := TorusChamber.based b hg h
  exact ⟨P,hP.symm ▸ hu⟩

theorem exists_based (G : Subgroup (ComplexGL n)) : Nonempty (BasedTorus G) := by
  have c : TorusChart (⊥ : Subgroup (ComplexGL n)) :=
    (finiteBasedTorus (⊥ : Subgroup (ComplexGL n))).chart
  obtain ⟨P,_⟩ := exists_over (G := G) c bot_le
  exact ⟨P⟩

theorem exists_weyl (hg : Reductive G) : Nonempty (WeylFibre G G) := by
  obtain ⟨P⟩ := exists_based G
  exact of_based hg P

end Langlands.Stabilization.StandardModel.MaximalTorus
