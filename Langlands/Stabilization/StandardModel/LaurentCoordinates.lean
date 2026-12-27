import Langlands.Stabilization.StandardModel.LaurentImage
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Coordinates on a torus image -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.LaurentImage

open Endoscopy.Parameter Coefficient WeylCoordinates TorusLattice MvPolynomial

variable {d e n : ℕ} (ρ : Points d →* ComplexGL n)

private abbrev divisible : DivisibleBy (Additive ℂˣ) ℤ where
  div a k := if h : k = 0 then 0 else
    Additive.ofMul (Classical.choose (zpow_surjective h a.toMul))
  div_zero _ := dite_eq_left rfl
  div_cancel := by
    intro k a hk
    rw [dite_eq_right hk]
    exact congrArg Additive.ofMul (Classical.choose_spec (zpow_surjective hk a.toMul))

theorem extend (L : Submodule ℤ (Lattice d)) (v : L →+ Additive ℂˣ) :
    ∃ z : Points d, ∀ a : L, evaluate z a.val = v a := by
  let _ := divisible
  obtain ⟨g,hg⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
    L.subtype.toAddMonoidHom L.subtype_injective v
  obtain ⟨z,rfl⟩ := evaluate_surjective g
  exact ⟨z,fun a => DFunLike.congr_fun hg a⟩

theorem restrict (L : Submodule ℤ (Lattice d)) (b : L ≃ₗ[ℤ] Lattice e) :
    ∃ f : Points d →* Points e, Function.Surjective f ∧
      ∀ z (a : L), evaluate (f z) (b a) = evaluate z a.val := by
  let l := L.subtype ∘ₗ b.symm.toLinearMap
  choose g hg using fun z : Points d =>
    evaluate_surjective ((evaluate z).comp l.toAddMonoidHom)
  have h (z) (a : L) : evaluate (g z) (b a) = evaluate z a.val := by
    rw [hg,AddMonoidHom.comp_apply]
    change evaluate z (b.symm (b a)).val = _
    rw [b.symm_apply_apply]
  let f : Points d →* Points e :=
    { toFun := g
      map_one' := by
        apply evaluate_injective
        apply AddMonoidHom.ext
        intro x
        obtain ⟨a,rfl⟩ := b.surjective x
        rw [h]
        simp [evaluate]
      map_mul' x y := by
        apply evaluate_injective
        apply AddMonoidHom.ext
        intro u
        obtain ⟨a,rfl⟩ := b.surjective u
        rw [h,evaluate_mul,evaluate_mul,h,h] }
  refine ⟨f,?_,h⟩
  intro y
  obtain ⟨z,hz⟩ := extend L ((evaluate y).comp b.toLinearMap.toAddMonoidHom)
  refine ⟨z,evaluate_injective ?_⟩
  apply AddMonoidHom.ext
  intro u
  obtain ⟨a,rfl⟩ := b.surjective u
  exact (h z a).trans (hz a)

def coords (z : Points e) (u : Bool × Fin e) :=
  ((if u.1 then z u.2 else (z u.2)⁻¹) : ℂˣ).val

theorem poly (a : Lattice e) :
    ∃ p : MvPolynomial (Bool × Fin e) ℂ, ∀ z, eval (coords z) p = torusCharacter a z := by
  let g (i : Fin e) : ℤ → MvPolynomial (Bool × Fin e) ℂ
    | .ofNat k => X (true,i) ^ k
    | .negSucc k => X (false,i) ^ (k+1)
  refine ⟨∏ i, g i (a i),fun z => ?_⟩
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases a i <;> simp [coords,g,zpow_negSucc]

def Laurent (ρ : Points d →* ComplexGL n) : Prop :=
  ∀ i j, (fun z => (ρ z).val i j) ∈ functions d

theorem expressions (hl : Laurent ρ) (b : weights ρ ≃ₗ[ℤ] Lattice e)
    (f : Points d →* Points e)
    (h : ∀ z (a : weights ρ), evaluate (f z) (b a) = evaluate z a.val) (i j) :
    ∃ p : MvPolynomial (Bool × Fin e) ℂ, ∀ z, eval (coords (f z)) p = (ρ z).val i j := by
  have hr : (fun z => (ρ z).val i j) ∈ regular ρ :=
    ⟨X (true,i,j),fun z => by rw [eval_X]; rfl⟩
  let T : Submodule ℂ (Points d → ℂ) :=
    { carrier := {g | ∃ p : MvPolynomial (Bool × Fin e) ℂ,
        ∀ z, eval (coords (f z)) p = g z}
      zero_mem' := ⟨0,fun _ => map_zero _⟩
      add_mem' := by
        rintro g g' ⟨p,hp⟩ ⟨q,hq⟩
        exact ⟨p+q,fun z => by rw [map_add,hp,hq]; rfl⟩
      smul_mem' := by
        rintro c g ⟨p,hp⟩
        exact ⟨C c * p,fun z => by rw [map_mul,eval_C,hp]; rfl⟩ }
  change (fun z => (ρ z).val i j) ∈ T
  refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ
    (Set.range fun a : weights ρ => torusCharacter a.val) ≤ T) (span ρ hr (hl i j))
  rintro _ ⟨a,rfl⟩
  obtain ⟨p,hp⟩ := poly (b a)
  exact ⟨p,fun z => by rw [hp,← evaluate_val,h,evaluate_val]⟩

structure Description where
  rank : ℕ
  f : Points d →* Points rank
  onto : Function.Surjective f
  read : Bool × Fin rank → Equations n
  reads : ∀ z u, eval (matrixCoords (ρ z)) (read u) = coords (f z) u
  write : Fin n → Fin n → MvPolynomial (Bool × Fin rank) ℂ
  writes : ∀ z i j, eval (coords (f z)) (write i j) = (ρ z).val i j

theorem description (hl : Laurent ρ) : Nonempty (Description ρ) := by
  let e := Module.finrank ℤ (weights ρ)
  let b : weights ρ ≃ₗ[ℤ] Lattice e := (Module.finBasis ℤ (weights ρ)).equivFun
  obtain ⟨f,hf,he⟩ := restrict (weights ρ) b
  have hi (i : Fin e) : (fun z => (f z i).val) ∈ regular ρ := by
    let a := b.symm (Pi.single i 1)
    have h : torusCharacter a.val = fun z => (f z i).val := by
      funext z
      rw [← evaluate_val,← he]
      unfold a
      rw [b.apply_symm_apply,evaluate_single]
      rfl
    rw [← h]
    exact a.property
  have hread (u : Bool × Fin e) : ∃ p : Equations n, ∀ z,
      eval (matrixCoords (ρ z)) p = coords (f z) u := by
    rcases u with ⟨_|_,i⟩
    · have h := inverse ρ (hi i)
      simp only [map_inv,Pi.inv_apply] at h
      exact h
    · exact hi i
  choose r hr using hread
  choose w hw using expressions ρ hl b f he
  exact ⟨⟨e,f,hf,r,fun z u => hr u z,w,fun z i j => hw i j z⟩⟩

end Langlands.Stabilization.StandardModel.LaurentImage
