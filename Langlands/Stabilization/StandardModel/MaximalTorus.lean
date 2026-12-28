import Langlands.Stabilization.StandardModel.CentralToriCriterion

/-! Products of commuting tori and the connected centralizer of a maximal torus. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.MaximalTorus

open Endoscopy.Parameter Coefficient LaurentImage WeylCoordinates SigmaRecursion
  InfiniteCenter CentralQuotientReduction

variable {n d : ℕ} {G T U : Subgroup (ComplexGL n)}

private theorem reindex (c : TorusChart T) (f : Fin c.rank → Fin d) (i j) :
    (fun z : Points d => (c.coord (fun k => z (f k))).val.val i j) ∈ functions d := by
  obtain ⟨p,hp⟩ := c.regular i j
  simp_rw [← hp]
  exact eval_mem p _ (fun u => coord_mem (f u.2) u.1)

theorem product (c : TorusChart T) (b : TorusChart U)
    (hc : ∀ t ∈ T, ∀ u ∈ U, t*u = u*t) : Nonempty (TorusChart (T ⊔ U)) := by
  let l : Points (c.rank + b.rank) →* T :=
    c.coord.toMonoidHom.comp
      { toFun := fun z i => z (Fin.castAdd b.rank i)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
  let r : Points (c.rank + b.rank) →* U :=
    b.coord.toMonoidHom.comp
      { toFun := fun z i => z (Fin.natAdd c.rank i)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
  let ρ : Points (c.rank + b.rank) →* ComplexGL n :=
    { toFun := fun z => (l z).val * (r z).val
      map_one' := by simp
      map_mul' := by
        intro x y
        rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, mul_assoc,
          ← mul_assoc (l y).val, hc _ (l y).property _ (r x).property, mul_assoc,
          mul_assoc] }
  have ha (x : Points c.rank) (y : Points b.rank) :
      ρ (Fin.append x y) = (c.coord x).val * (b.coord y).val := by
    change (c.coord (fun i => Fin.append x y (Fin.castAdd b.rank i))).val *
      (b.coord (fun i => Fin.append x y (Fin.natAdd c.rank i))).val = _
    simp only [Fin.append_left, Fin.append_right]
  have he : ρ.range = T ⊔ U := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro _ ⟨z,rfl⟩
      exact (T ⊔ U).mul_mem ((le_sup_left : T ≤ T ⊔ U) (l z).property)
        ((le_sup_right : U ≤ T ⊔ U) (r z).property)
    · intro t ht
      obtain ⟨x,hx⟩ := c.coord.surjective ⟨t,ht⟩
      exact ⟨Fin.append x 1, by simp [ha, hx]⟩
    · intro u hu
      obtain ⟨y,hy⟩ := b.coord.surjective ⟨u,hu⟩
      exact ⟨Fin.append 1 y, by simp [ha, hy]⟩
  rw [← he]
  apply torus_range
  intro i j
  change (fun z => ((l z).val.val * (r z).val.val) i j) ∈ _
  have h : (fun z => ((l z).val.val * (r z).val.val) i j) =
      ∑ k, (fun z => (l z).val.val i k * (r z).val.val k j) := by
    funext z
    rw [Finset.sum_apply, Matrix.mul_apply]
  rw [h]
  exact Submodule.sum_mem _ fun k _ => laurent_mul (reindex c (Fin.castAdd b.rank) i k)
    (reindex b (Fin.natAdd c.rank) k j)

theorem centralizer (hg : Reductive G) (c : TorusChart T) (ht : T ≤ neutral G)
    (hm : ∀ U, T ≤ U → U ≤ neutral G → Nonempty (TorusChart U) → U = T) :
    neutral (G ⊓ Subgroup.centralizer (T : Set _)) ≤ T := by
  have hz : ∀ t ∈ T, ∀ x ∈ TorusCentralizer.C G T, t*x = x*t := by
    intro t h x hx
    exact Subgroup.mem_centralizer_iff.mp ((neutral_le_self _ hx).2) t h
  apply ProjectionDeterminants.criterion (TorusCentralizer.reductive hg c ht)
    (neutral_idem _) c _ hz
  intro U hu b
  have h := product c b (fun t h x hx => hz t h x (hu hx))
  have he := hm (T ⊔ U) le_sup_left (sup_le ht (hu.trans (neutral_mono inf_le_left))) h
  exact le_sup_right.trans_eq he

theorem of_based (hg : Reductive G) (P : BasedTorus G) : Nonempty (WeylFibre G G) :=
  TorusNormalizer.exists_weyl hg.1 P.chart P.le (centralizer hg P.chart P.le P.maximal)

end Langlands.Stabilization.StandardModel.MaximalTorus
