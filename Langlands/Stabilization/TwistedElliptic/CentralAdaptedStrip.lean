import Langlands.Stabilization.TwistedElliptic.CentralExactness
import Langlands.Stabilization.TwistedElliptic.CentralStripMass
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Algebra.Module.Projective

/-! # Adapted logarithmic strips for a central quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Module
open scoped ENNReal CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.TwistedElliptic.CentralSequence

open GroupScheme Global AdelicGroupPoints StripChart

universe u

private theorem split_lattice {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] (f : X →+ Y) (g : Y →+ Z) (hf : Function.Injective f)
    (he : f.range = g.ker) [Module.Free ℤ g.range] :
    ∃ e : (X × g.range) ≃ₗ[ℤ] Y, (∀ x, e (x, 0) = f x) ∧ (∀ z, g (e z) = z.2.val) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g.rangeRestrict.toIntLinearMap
    (LinearMap.id : g.range →ₗ[ℤ] g.range) g.rangeRestrict_surjective
  have hgs (z : g.range) : g (s z) = z.val :=
    congrArg Subtype.val (DFunLike.congr_fun hs z)
  let v := f.toIntLinearMap.coprod s
  have hv (z : X × g.range) : v z = f z.1 + s z.2 := rfl
  have hgv (z) : g (v z) = z.2.val := by
    have h0 : g (f z.1) = 0 := by
      change f z.1 ∈ g.ker
      rw [← he]
      exact ⟨_, rfl⟩
    rw [hv, map_add, h0, zero_add, hgs]
  have hi : Function.Injective v := by
    rintro ⟨x, z⟩ ⟨x', z'⟩ e
    have hz : z = z' := Subtype.ext ((hgv _).symm.trans ((congrArg g e).trans (hgv _)))
    subst z'
    have hx : x = x' := hf (add_right_cancel (show f x + s z = f x' + s z from e))
    rw [hx]
  have hu : Function.Surjective v := by
    intro y
    let z := g.rangeRestrict y
    have hm : y - s z ∈ f.range := by
      rw [he, AddMonoidHom.mem_ker, map_sub, hgs]
      exact sub_self _
    obtain ⟨x, hx⟩ := hm
    exact ⟨(x, z), (hv _).trans (by change f x + s z = y; rw [hx, sub_add_cancel])⟩
  exact ⟨LinearEquiv.ofBijective v ⟨hi, hu⟩,
    fun x => (hv (x,0)).trans (by simp), hgv⟩

private theorem adapted_basis {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] (f : X →+ Y) (g : Y →+ Z)
    (e : (X × g.range) ≃ₗ[ℤ] Y) (he : ∀ x, e (x, 0) = f x)
    {n l : ℕ} (a : Basis (Fin n) ℤ X) (b : Basis (Fin l) ℤ g.range) :
    ∃ d : Basis (Fin (n + l)) ℤ Y, ∀ P : Y → Prop,
      (∀ i, P (d i)) ↔ (∀ i, P (f (a i))) ∧ (∀ i, P (e (0, b i))) := by
  refine ⟨((a.prod b).map e).reindex finSumFinEquiv, fun P => ?_⟩
  rw [← (finSumFinEquiv : Fin n ⊕ Fin l ≃ _).forall_congr_right]
  simp [Basis.reindex_apply, Basis.prod_apply, Sum.forall, he]

variable {F : Type u} [Field F] [NumberField F]
  {B H : GroupScheme (Spec (CommRingCat.of F))}
  {K : CommGroupScheme (Spec (CommRingCat.of F))}
  {k : K.toGrp ⟶ B} {π : B ⟶ H}

variable [IsAffine B.X.left] [LocallyOfFiniteType B.X.hom]

private theorem log_surj (hB : IsConnectedReductive B) :
    Function.Surjective (characterLog F B) := by
  obtain ⟨A, i, hs⟩ := exists_isSplitComponent B
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  have := Fintype.ofFinite I
  have := characterRestrictionFiniteIndexStatement F B hB A i hs
  have hi := characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter
    hB hs
  exact PositiveRealTorus.characterLog_surjective F B A i hi I e

private theorem log_representative (hB : IsConnectedReductive B)
    (e : (rationalCharacters H × (characterRestrict k).range) ≃ₗ[ℤ] rationalCharacters B)
    (he : ∀ x, e (x, 0) = characterRestrict π x) (U : Subgroup (AdelicGroupPoints F H))
    (hu : (AdelicGroupPoints.map F B H π).toMonoidHom.range ≤ U)
    (q : AdelicGroupPoints F H ⧸ U) :
    ∃ r : AdelicGroupPoints F H, (r : AdelicGroupPoints F H ⧸ U) = q ∧ characterLog F H r = 0 := by
  let x := q.out
  let w : RealCharacterDual F B := (-characterLog F H x).comp
    ((AddMonoidHom.fst _ _).comp e.symm.toAddEquiv.toAddMonoidHom)
  obtain ⟨b, hb⟩ := log_surj hB w
  refine ⟨x * AdelicGroupPoints.map F B H π b, ?_, ?_⟩
  · refine Eq.trans ?_ (Quotient.out_eq q)
    symm
    rw [QuotientGroup.eq, inv_mul_cancel_left]
    exact hu ⟨b, rfl⟩
  · rw [characterLog_mul, characterLog_map, hb]
    suffices h : realCharacterDualMap F B H π w = -characterLog F H x by rw [h, add_neg_cancel]
    apply AddMonoidHom.ext
    intro χ
    change (-characterLog F H x) (e.symm (characterRestrict π χ)).1 = _
    rw [← he, LinearEquiv.symm_apply_apply]

local notation "KA" => AdelicGroupPoints F (CommGroupScheme.toGrp K)
local notation "BA" => AdelicGroupPoints F B
local notation "HA" => AdelicGroupPoints F H
local notation "jm" => AdelicGroupPoints.map F (CommGroupScheme.toGrp K) B k
local notation "pm" => AdelicGroupPoints.map F B H π

omit [IsAffine B.X.left] [LocallyOfFiniteType B.X.hom] in
private theorem strip_preimage
    (e : (rationalCharacters H × (characterRestrict k).range) ≃ₗ[ℤ] rationalCharacters B)
    (hg : ∀ z, characterRestrict k (e z) = z.2.val)
    (he : ∀ x, e (x, 0) = characterRestrict π x)
    {n l : ℕ} (a : Basis (Fin n) ℤ (rationalCharacters H))
    (b : Basis (Fin l) ℤ (characterRestrict k).range)
    (d : Basis (Fin (n + l)) ℤ (rationalCharacters B)) (hd : ∀ P : rationalCharacters B → Prop,
      (∀ i, P (d i)) ↔ (∀ i, P (characterRestrict π (a i))) ∧ (∀ i, P (e (0, b i))))
    (x : BA) (t : KA) :
    jm t * x ∈ logStrip (d : Fin (n + l) → _) ↔ pm x ∈ logStrip (a : Fin n → _) ∧
      ∀ i, characterLog F K.toGrp t (b i) + characterLog F B x (e (0, b i)) ∈ Set.Ico 0 1 := by
  change (∀ i, characterLog F B (jm t * x) (d i) ∈ Set.Ico 0 1) ↔
    (∀ i, characterLog F H (pm x) (a i) ∈ Set.Ico 0 1) ∧ _
  rw [hd (fun χ => characterLog F B (jm t * x) χ ∈ Set.Ico 0 1), characterLog_mul,
    characterLog_map, characterLog_map]
  have hk (χ : rationalCharacters H) : characterRestrict k (characterRestrict π χ) = 0 := by
    rw [← he, hg]
    rfl
  apply and_congr <;> apply forall_congr' <;> intro i
  · change (characterLog F K.toGrp t (characterRestrict k (characterRestrict π (a i))) +
      characterLog F B x (characterRestrict π (a i)) ∈ Set.Ico 0 1) ↔ _
    have hz : characterLog F K.toGrp t 0 = 0 :=
      map_zero (show rationalCharacters K.toGrp →+ ℝ from characterLog F K.toGrp t)
    rw [hk, hz, zero_add]
    rfl
  · change (characterLog F K.toGrp t (characterRestrict k (e (0, b i))) +
      characterLog F B x (e (0, b i)) ∈ Set.Ico 0 1) ↔ _
    rw [hg]

private theorem free_subgroup {Z : Type*} [AddCommGroup Z] [Module.Free ℤ Z]
    [Module.Finite ℤ Z] (N : AddSubgroup Z) : Module.Free ℤ N :=
  inferInstanceAs (Module.Free ℤ N.toIntSubmodule)

variable [IsAffine K.toGrp.X.left] [LocallyOfFiniteType K.toGrp.X.hom]

/-- The source strip splits on each fibre into the target strip condition
and a translated box for the lattice of restricted characters. -/
theorem adapted_strips [QuasiCompact π.hom.hom.left]
    (h : CentralSequence k π) (hK : IsConnectedReductive K.toGrp)
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H)
    (hi : 0 < characterIndex k) {m : AdelicMeasure K.toGrp} {t : ℝ} (hm : IsCovolume m t) :
    ∃ (n r : ℕ) (χ : Fin n → rationalCharacters B) (ψ : Fin r → rationalCharacters H),
      IsCharacterBasis χ ∧ IsCharacterBasis ψ ∧
      (∀ q : HA ⧸ (rationalSubgroup F H ⊔ (pm).toMonoidHom.range),
        ∃ v : HA, (v : HA ⧸ (rationalSubgroup F H ⊔ (pm).toMonoidHom.range)) = q ∧
          ∀ y, y * v ∈ logStrip ψ ↔ y ∈ logStrip ψ) ∧
      ∀ x : BA, (∫⁻ u in rationalDomain, (logStrip χ).indicator (1 : BA → ℝ≥0∞) (jm u * x) ∂m) =
        ENNReal.ofReal t * (characterIndex k : ℝ≥0∞)⁻¹ * (logStrip ψ).indicator 1 (pm x) := by
  obtain ⟨hf, hn⟩ := rationalCharacterLattice F H hH
  obtain ⟨hf', hn'⟩ := rationalCharacterLattice F K.toGrp hK
  let N := (characterRestrict k).range
  have : Module.Free ℤ N := free_subgroup N
  have : Module.Finite ℤ N := inferInstanceAs (Module.Finite ℤ N.toIntSubmodule)
  obtain ⟨e, he, hg⟩ := split_lattice _ _ h.character_injective h.character_exact
  let a := Module.finBasis ℤ (rationalCharacters H)
  let b := Module.finBasis ℤ N
  obtain ⟨d, hd⟩ := adapted_basis _ _ e he a b
  refine ⟨_, _, d, a, isCharacterBasis_of_basis d, isCharacterBasis_of_basis a, ?_, ?_⟩
  · intro q
    obtain ⟨v, hv, hv0⟩ := log_representative hB e he _ le_sup_right q
    refine ⟨v, hv, fun y => ?_⟩
    simp only [logStrip, Set.mem_ofPred_eq, characterLog_mul, hv0, add_zero]
  intro x
  let w := fun i => characterLog F B x (e (0, b i))
  let f := fun u : KA => jm u * x
  have hs : MeasurableSet (f ⁻¹' logStrip d) := (jm).continuous.measurable.mul_const x (measurableSet_logStrip (F := F) d)
  have heq (u : KA) := strip_preimage e hg he a b d hd x u
  have hfun : (fun u : KA => (logStrip d).indicator (1 : BA → ℝ≥0∞) (jm u * x)) =
      (f ⁻¹' logStrip d).indicator (1 : KA → ℝ≥0∞) := by
    funext u
    change (logStrip d).indicator (1 : BA → ℝ≥0∞) (f u) = _
    rw [← Set.indicator_comp_right]
    rfl
  rw [hfun, lintegral_indicator hs]
  change (∫⁻ _ in f ⁻¹' logStrip d, (1 : ℝ≥0∞) ∂m.restrict rationalDomain) = _
  rw [setLIntegral_one, Measure.restrict_apply hs, Set.inter_comm]
  by_cases hx : pm x ∈ logStrip (a : Fin _ → _)
  · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    have hset : f ⁻¹' logStrip (d : Fin _ → _) =
        {u : KA | ∀ j, characterLog F K.toGrp u (b j) + w j ∈ Set.Ico 0 1} := by
      ext u
      exact (heq u).trans (and_iff_right hx)
    rw [hset]
    exact mass_translated hK hm N hi b w
  · rw [Set.indicator_of_notMem hx, mul_zero]
    have hset : f ⁻¹' logStrip (d : Fin _ → _) = ∅ :=
      Set.eq_empty_of_forall_notMem fun u hu => hx ((heq u).mp hu).1
    rw [hset, Set.inter_empty, measure_empty]

end Langlands.Stabilization.TwistedElliptic.CentralSequence
