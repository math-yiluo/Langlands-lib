import Langlands.Stabilization.TwistedElliptic.CriterionFiniteVanishing
import Langlands.ClassFieldTheory.Global.ArchimedeanLocalHerbrand
import Langlands.Endoscopy.Rigid.TorusTateNakayama.Archimedean

/-! # Global vanishing for torsion factor sets in a torus lattice -/

noncomputable section
universe u

open CategoryTheory NumberField IsDedekindDomain groupCohomology
open scoped MonoidalCategory

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open ClassFieldTheory.Global ClassFieldTheory.Local FundamentalClass Tate Shapiro
open scoped Global.AdelicFunctoriality.FiniteExtension

set_option backward.isDefEq.respectTransparency false

section Infinite

private theorem exists_class_two {G : Type u} [Group G] [Fintype G]
    (A : Rep.{u} IntegralScalar.{u} G) (h : Nat.card G ≤ 2)
    (h₁ : Subsingleton (H1 A)) (h₂ : Nat.card (H2 A) = Nat.card G) :
    ∃ a : H2 A, IsTateClass A a := by
  have hz : Limits.IsZero (H1 A) := ModuleCat.isZero_iff_subsingleton.mpr h₁
  by_cases he : Nat.card G = 2
  · obtain ⟨a, _, ha⟩ := (Nat.card_eq_two_iff' (0 : H2 A)).mp (h₂.trans he)
    have hm (y : H2 A) : ∃ m : ℤ, y = m • a := by
      by_cases e : y = 0
      · exact ⟨0, e.trans (zero_zsmul a).symm⟩
      · exact ⟨1, (ha y e).trans (one_zsmul a).symm⟩
    refine ⟨a, Endoscopy.Rigid.isTateClass_of_card_le_two A a h hz (fun _ => ⟨?_, hm⟩)⟩
    refine Eq.trans ?_ (h₂.trans he)
    apply addOrderOf_eq_card_of_forall_mem_zmultiples
    intro y
    obtain ⟨m, rfl⟩ := hm y
    exact ⟨m, rfl⟩
  exact ⟨0, Endoscopy.Rigid.isTateClass_of_card_le_two A 0 h hz (fun e => (he e).elim)⟩

private theorem norms_two {G : Type u} [Group G] [Fintype G]
    (X : Rep.{u} IntegralScalar.{u} G) (h : Nat.card G = 1 ∨ Nat.card G = 2)
    (hs : ∀ s : G, s ≠ 1 → ∀ x : X, X.ρ s x = x → ∃ y : X, y + X.ρ s y = x) :
    ∀ x : X.ρ.invariants, x ∈ normImage X := by
  classical
  intro x
  rcases h with h | h
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h).1
    refine ⟨x.val, Subtype.ext ?_⟩
    change X.ρ.norm x.val = x.val
    rw [Representation.norm, Fintype.sum_subsingleton _ 1, map_one, Module.End.one_apply]
  obtain ⟨s, hne, hall⟩ := (Nat.card_eq_two_iff' (1 : G)).mp h
  obtain ⟨y, hy⟩ := hs s hne _ (x.2 s)
  have hu : Finset.univ = ({1,s} : Finset G) := by
    ext g
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact or_iff_not_imp_left.mpr (hall g)
  refine ⟨y, Subtype.ext ?_⟩
  change X.ρ.norm y = x.val
  rw [Representation.norm, hu, Finset.sum_pair hne.symm, map_one, LinearMap.add_apply,
    Module.End.one_apply, hy]

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

/-- The degree-two group for a lattice tensored with local units at infinity
vanishes if every invariant for nontrivial conjugation is a norm. -/
theorem infinite_tensor_two (w : InfinitePlace E) (X : Rep.{u} IntegralScalar.{u} Gal(E/F))
    [Module.Free IntegralScalar.{u} X]
    (h : ∀ s : MulAction.stabilizer Gal(E/F) w, s ≠ 1 → ∀ x : X,
      X.ρ s.val x = x → ∃ y : X, y + X.ρ s.val y = x) :
    Limits.IsZero (H2 (infiniteLocalRepresentation F w ⊗
      Rep.res (MulAction.stabilizer Gal(E/F) w).subtype X)) := by
  classical
  let D := MulAction.stabilizer Gal(E/F) w
  let Y := Rep.res D.subtype X
  let : Fintype D := Fintype.ofFinite D
  have : Module.Free IntegralScalar.{u} Y := inferInstanceAs (Module.Free _ X)
  have hc := InfinitePlace.nat_card_stabilizer_eq_one_or_two F w
  have hl : Nat.card D ≤ 2 := hc.elim (fun e => e.le.trans (by decide)) (fun e => e.le)
  obtain ⟨h1,h2⟩ := infiniteLocal_cohomology F w
  obtain ⟨a,ha⟩ := exists_class_two (infiniteLocalRepresentation F w) hl h1 h2
  exact tensor_two_zero_of_norms Y _ a ha (norms_two Y hc h)

end Infinite

/-- For a module isomorphic to units tensored with a lattice, a torsion
factor set is a coboundary under the indicated local lattice conditions. -/
def TorsionHasseStatement : Prop :=
  ∀ {F L E : Type u} [Field F] [NumberField F] [Field L] [NumberField L]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    [Algebra F L] [Algebra L E] [IsScalarTower F L E] [IsGalois F L]
    (w : HeightOneSpectrum (𝓞 F) → HeightOneSpectrum (𝓞 L))
    (q : HeightOneSpectrum (𝓞 F) → HeightOneSpectrum (𝓞 E))
    [∀ v, (w v).asIdeal.LiesOver v.asIdeal] [∀ v, (q v).asIdeal.LiesOver (w v).asIdeal]
    [∀ v, (q v).asIdeal.LiesOver v.asIdeal]
    (i : InfinitePlace F → InfinitePlace E), (∀ v, (i v).comap (algebraMap F E) = v) →
    ∀ (X : Rep.{u} IntegralScalar.{u} Gal(E/F)) [Module.Free IntegralScalar.{u} X]
      [Module.Finite IntegralScalar.{u} X] (v₀ : HeightOneSpectrum (𝓞 F)),
    (∀ v, (v = v₀ ∨ (w v).asIdeal.ramificationIdx (𝓞 F) ≠ 1) →
      ∀ x : X, (∀ d : CompletionGalois v (q v), X.ρ (decompositionHom v (q v) d) x = x) →
        x = 0) →
    (∀ v, ∀ s : MulAction.stabilizer Gal(E/F) (i v), s ≠ 1 → ∀ x : X,
      X.ρ s.val x = x → ∃ y : X, y + X.ρ s.val y = x) →
    ∀ (B : Rep.{u} IntegralScalar.{u} Gal(E/F)), (unitsRepresentation F E ⊗ X ≅ B) →
    ∀ z : Gal(E/F) → Gal(E/F) → B,
    (∀ g h j, B.ρ g (z h j) + z g (h * j) = z (g * h) j + z g h) →
    (∀ g h g' h' : Gal(E/F), g.restrictNormal L = g'.restrictNormal L →
      h.restrictNormal L = h'.restrictNormal L → z g h = z g' h') →
    ∀ {n : ℕ}, n ≠ 0 → (∀ g h, n • z g h = 0) →
    ∃ b : Gal(E/F) → B, ∀ g h, b g + B.ρ g (b h) - b (g * h) = z g h

set_option maxHeartbeats 800000 in
theorem torsionHasse : TorsionHasseStatement.{u} := by
  intro F L E _ _ _ _ _ _ _ _ _ _ _ _ w q _ _ _ i hi X _ _ v₀ hf hr B e z hz hl n hn ht
  let y : cocycles₂ B :=
    ⟨fun p => z p.1 p.2, (mem_cocycles₂_iff _).mpr fun g h j => (hz g h j).symm⟩
  let d := MonoidHom.id Gal(E/F)
  let c := mapCocycles₂ d e.inv y
  have hc : H2π _ c = 0 := by
    refine latticeHasse q i hi X v₀ (hf v₀ (.inl rfl)) _ ?_ ?_
    · intro v
      refine finite_torsion_two v (w v) (q v) X (fun he => hf v (.inr he)) c ?_ hn ?_
      · intro g j g' j' hg hj
        exact congrArg e.inv.hom (hl g j g' j' hg hj)
      · rintro ⟨g,j⟩
        change n • e.inv.hom (z g j) = 0
        rw [← map_nsmul, ht, map_zero]
    · intro v
      exact (ModuleCat.isZero_iff_subsingleton.mp (infinite_tensor_two (i v) X (hr v))).elim _ _
  have hy : H2π B y = 0 := by
    have he (g j) : e.hom.hom (c (d g,d j)) = y (g,j) := by
      change e.hom (e.inv (z g j)) = z g j
      rw [← ConcreteCategory.comp_apply, e.inv_hom_id]
      rfl
    rw [← two_map_eq d y e.hom c he, hc, map_zero]
  obtain ⟨b,hb⟩ := (H2π_eq_zero_iff _).mp hy
  refine ⟨b, fun g j => ?_⟩
  change b g + B.ρ g (b j) - b (g * j) = z g j
  rw [add_sub_assoc, add_comm]
  exact congrFun hb (g,j)

end Langlands.Stabilization.TwistedElliptic.Adelic
