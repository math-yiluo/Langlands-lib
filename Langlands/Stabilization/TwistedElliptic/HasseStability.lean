import Langlands.Stabilization.TwistedElliptic.HasseLevel
import Mathlib.FieldTheory.Galois.GaloisClosure

/-! A single finite Galois cover for a finite Hasse kernel. -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisCocycle Singular

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "Levels" => FiniteGaloisIntermediateField F K

namespace HasseLevel

variable {E L : IntermediateField F (AlgebraicClosure F)}

omit [NumberField F] in
private def restriction (h : E ≤ L) : cover F L ⟶ cover F E :=
  let i : E →ₐ[F] L := IntermediateField.inclusion h
  (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom i).op

omit [NumberField F] in
private theorem restriction_comp (h : E ≤ L) :
    coverMap F L K ≫ restriction h = coverMap F E K := by
  dsimp only [restriction, coverMap]
  rw [← Functor.map_comp]
  rfl

private def promote (G : GroupScheme (Spec (CommRingCat.of F))) (h : E ≤ L) :
    HasseLevel G E → HasseLevel G L :=
  Quotient.lift (fun p : {ξ : Cocycle G (cover F E) // ξ.LocallyTrivial} =>
    mk (G := G) (E := L) (p.val.refine (restriction h)) (p.property.refine _))
    (fun _ _ hc => Quotient.sound (Cocycle.Cohomologous.refine hc (restriction h)))

private theorem inclusion_promote (h : E ≤ L) (a : HasseLevel G E) :
    inclusion G L (promote G h a) = inclusion G E a := by
  induction a using Quotient.inductionOn with
  | _ a =>
    apply Quotient.sound
    apply Cocycle.cohomologous_of_toFun_eq
    intro Z x y
    change ((a.val.refine (restriction h)).refine (coverMap F L K)).toFun x y =
      (a.val.refine (coverMap F E K)).toFun x y
    simp only [Cocycle.refine_toFun, Category.assoc, restriction_comp]

/-- Refinement along a tower of intermediate fields. -/
def transition (G : GroupScheme (Spec (CommRingCat.of F))) (h : E ≤ L) :
    HasseLevel G E ↪ HasseLevel G L where
  toFun := promote G h
  inj' := by
    intro a b hab
    apply (inclusion G E).injective
    rw [← inclusion_promote h a, ← inclusion_promote h b, hab]

theorem inclusion_transition (h : E ≤ L) (a : HasseLevel G E) :
    inclusion G L (transition G h a) = inclusion G E a :=
  inclusion_promote h a

theorem transition_trans {M : IntermediateField F K} (h : E ≤ L) (k : L ≤ M)
    (a : HasseLevel G E) :
    transition G k (transition G h a) = transition G (h.trans k) a := by
  apply (inclusion G M).injective
  rw [inclusion_transition, inclusion_transition, inclusion_transition]

theorem surjective_mono (h : E ≤ L) (hs : Function.Surjective (inclusion G E)) :
    Function.Surjective (inclusion G L) := by
  intro a
  obtain ⟨b, rfl⟩ := hs a
  exact ⟨transition G h b, inclusion_transition h b⟩

variable [IsAffineHom G.X.hom] [Smooth G.X.hom]

theorem exists_finite_level (a : NumberFieldHasseKernel F G) :
    ∃ E : Levels, a ∈ Set.range (inclusion G E.toIntermediateField) := by
  obtain ⟨E, hE, hGal, he⟩ := exists_level a
  exact ⟨⟨E⟩, he⟩

/-- A finite set of classes has common finite Galois level. -/
theorem common_level {ι : Type*} [Finite ι] (f : ι → NumberFieldHasseKernel F G) :
    ∃ E : Levels, ∀ i, f i ∈ Set.range (inclusion G E.toIntermediateField) := by
  classical
  let := Fintype.ofFinite ι
  choose L hL using fun i => exists_finite_level (f i)
  refine ⟨Finset.univ.sup L, fun i => ?_⟩
  obtain ⟨a, ha⟩ := hL i
  have h : L i ≤ Finset.univ.sup L := Finset.le_sup (f := L) (Finset.mem_univ i)
  exact ⟨transition G ((FiniteGaloisIntermediateField.le_iff _ _).mp h) a,
    (inclusion_transition _ a).trans ha⟩

theorem exists_surjective [Finite (NumberFieldHasseKernel F G)] :
    ∃ E : Levels, Function.Surjective (inclusion G E.toIntermediateField) :=
  common_level (G := G) id

/-- If the level orders are eventually a fixed positive number, every
class occurs already at the start of that tail. -/
theorem surjective_of_stable_card (E : Levels) {n : ℕ} (hn : n ≠ 0)
    (hc : ∀ L : Levels, E ≤ L → Nat.card (HasseLevel G L.toIntermediateField) = n) :
    Function.Surjective (inclusion G E.toIntermediateField) := by
  intro a
  obtain ⟨L, b, rfl⟩ := exists_finite_level a
  let M := E ⊔ L
  have h : E ≤ M := le_sup_left
  have k : L ≤ M := le_sup_right
  let t := transition G ((FiniteGaloisIntermediateField.le_iff _ _).mp h)
  have hf : Finite (HasseLevel G M.toIntermediateField) := by
    apply Nat.finite_of_card_ne_zero
    rw [hc M h]
    exact hn
  have ht : Function.Bijective t := t.injective.bijective_of_nat_card_le
    (by rw [hc M h, hc E le_rfl])
  obtain ⟨c, hcb⟩ := ht.surjective
    (transition G ((FiniteGaloisIntermediateField.le_iff _ _).mp k) b)
  refine ⟨c, ?_⟩
  exact (inclusion_transition _ c).symm.trans
    ((congrArg (inclusion G M.toIntermediateField) hcb).trans (inclusion_transition _ b))

end HasseLevel

open HasseLevel

theorem shaOrder_iff_stable_card (hG : IsConnectedReductive G) :
    HasShaOrder hG ↔ ∃ E : Levels, ∀ L : Levels, E ≤ L →
      Nat.card (HasseLevel G L.toIntermediateField) = Nat.card (DualCentreSha hG) := by
  let := hG.isAffineHom
  let := hG.smooth
  let := finite_dualCentreSha hG
  have hp : Nat.card (DualCentreSha hG) ≠ 0 := Nat.card_pos.ne'
  rw [shaOrder_iff_hasseOrder]
  constructor
  · intro h
    have hf : Finite (NumberFieldHasseKernel F G) := Nat.finite_of_card_ne_zero (h ▸ hp)
    obtain ⟨E, he⟩ := exists_surjective (G := G)
    refine ⟨E, fun L hL => ?_⟩
    have hs := surjective_mono ((FiniteGaloisIntermediateField.le_iff _ _).mp hL) he
    exact (Nat.card_congr (Equiv.ofBijective _ ⟨(inclusion G _).injective, hs⟩)).trans h
  · rintro ⟨E, h⟩
    have hs := surjective_of_stable_card E hp h
    exact (Nat.card_congr (Equiv.ofBijective _ ⟨(inclusion G _).injective, hs⟩)).symm.trans
      (h E le_rfl)

end Langlands.Stabilization.TwistedElliptic
