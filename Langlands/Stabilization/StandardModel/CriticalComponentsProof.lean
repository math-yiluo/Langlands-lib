import Langlands.Stabilization.StandardModel.CriticalComponents
import Mathlib.Topology.Algebra.MvPolynomial

/-! # From unbarred rotations to the critical component formulas -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Endoscopy.Generic Endoscopy.Tempered
open Endoscopy.Tempered.WeakGlobalization Coefficient MokComponents

universe u v i

namespace ParameterImage

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {I : Type i} [Fintype I] {D : Signs I} {ψ : ParameterImage L P}
    {d : Determinants D ψ} {ρ : D.raw →+ Additive ψ.Components}

private theorem raw_read (e : ψ.Components ≃* Multiplicative (signPresentation D).S)
    (he : ∀ g, e (ψ.proj g) = d.read g) :
    ∃ ρ : D.raw →+ Additive ψ.Components, ReadsDeterminants d ρ := by
  let f := (MonoidHom.toAdditiveRight e.symm.toMonoidHom).comp
    (signPresentation D).project.toAddMonoidHom
  have hf (a : D.raw) : e (f a).toMul = Multiplicative.ofAdd ((signPresentation D).project a) :=
    e.apply_symm_apply _
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨a, ha⟩ := (signPresentation D).onto (e x.toMul).toAdd
    refine ⟨a, Additive.toMul.injective (e.injective ?_)⟩
    rw [hf, ha]
    rfl
  · intro a
    rw [← (signPresentation D).zero a]
    change (f a).toMul = 1 ↔ _
    rw [← e.injective.eq_iff, hf, map_one]
    rfl
  · intro g
    exact e.injective ((hf _).trans (he g).symm)

private theorem lift_raw (d : Determinants D ψ) (a : D.raw) :
    ∃ g, (d.det g).toAdd = a := by
  obtain ⟨g, hg⟩ := d.onto (Multiplicative.ofAdd a)
  exact ⟨g, by rw [hg]; rfl⟩

private theorem labels {κ : Type} {odd : κ → Bool} {tag : κ → I}
    (hr : ReadsDeterminants d ρ) {e : ψ.Components ≃* MokComponents.Components odd}
    (he : d.ReadsUnitary odd tag e) : ReadsLabels ρ odd tag e.symm := by
  intro a
  obtain ⟨g, rfl⟩ := lift_raw d a
  rw [hr.2.2, ← he, e.symm_apply_apply]

private theorem projection_continuous {n m : ℕ} {S : Subgroup (ComplexGL n)}
    {H : Subgroup (ComplexGL m)} {q : S →* H} (hq : CentralQuotient q) :
    Continuous (fun a => (q a).val) := by
  have h : Continuous (fun a => (q a).val.val) := by
    apply continuous_matrix
    intro i j
    obtain ⟨p, hp⟩ := hq.2.2 i j
    simp only [← hp]
    apply p.continuous_eval.comp
    apply continuous_pi
    rintro ⟨b, k, l⟩
    cases b
    · exact (Units.continuous_coe_inv.comp continuous_subtype_val).matrix_elem k l
    · exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem k l
  apply Units.continuous_iff.mpr
  refine ⟨h, ?_⟩
  simpa only [Function.comp_def, map_inv, Subgroup.coe_inv] using h.comp continuous_inv

namespace Rotations

variable (A : Rotations d) (B : Barred ψ.centralizer (fixedG L.untwisted))

private def cover : ({i // D.mult i = 2} → ℂˣ) →* ComplexGL B.m :=
  B.group.subtype.comp (B.proj.comp A.rot)

private theorem cover_image : (A.cover B).range = neutral B.group := by
  rw [neutral, ← B.component_image, ← d.kernel, ← A.image, ← MonoidHom.range_comp,
    ← MonoidHom.range_comp]
  rfl

private theorem cover_finite (hs : Finite ψ.scalars) : Finite (A.cover B).ker := by
  rw [← ψ.projection_kernel B] at hs
  let f : (A.cover B).ker → B.proj.ker := fun z => ⟨A.rot z.val, Subtype.ext z.property⟩
  exact Finite.of_injective f fun _ _ h => Subtype.ext (A.injective (congrArg Subtype.val h))

private def signs (a : D.raw) : {i // D.mult i = 2} → ℤˣ :=
  fun i => if a.val i.val = 1 then -1 else 1

private theorem signs_iff (a : D.raw) :
    (∀ i, signs a i = -1) ↔ ∀ i, D.mult i = 2 → a.val i = 1 := by
  simp [signs, Subtype.forall]

include d in
private theorem square_mem (g : ψ.centralizer) : (B.proj g).val ^ 2 ∈ neutral B.group := by
  have hg : d.det (g ^ 2) = 1 := by
    rw [map_pow, sq]
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    funext i
    change (d.det g).toAdd.val i + (d.det g).toAdd.val i = 0
    exact (show ∀ b : Bit, b + b = 0 by decide) _
  rw [neutral, ← B.component_image, ← d.kernel]
  exact ⟨B.proj (g ^ 2), ⟨g ^ 2, hg, rfl⟩, by simp⟩

include A in
private def planes (hs : Finite ψ.scalars) (g : ψ.centralizer) :
    PlaneAction B.group (B.proj g).val (signs (d.det g).toAdd) where
  mem := (B.proj g).property
  square := square_mem (d := d) B g
  torus := A.cover B
  continuous := (projection_continuous B.quotient).comp A.continuous
  image := A.cover_image B
  finite := A.cover_finite B hs
  action := by
    intro z
    have e := congrArg (fun y => (B.proj y).val) (A.action g z)
    simp only [map_mul, Subgroup.coe_mul] at e
    simpa only [cover, MonoidHom.comp_apply, Subgroup.coe_subtype, signs, ite_eq_left_iff,
      show (1 : ℤˣ) ≠ -1 by decide, imp_false, not_not] using e

private theorem component_eq (g : ψ.centralizer) :
    B.component (ψ.barredEquiv B (ψ.proj g)) = Component B.group (B.proj g).val := by
  have h : (B.proj g).val ∈ B.component (ψ.barredEquiv B (ψ.proj g)) :=
    (B.mem_component_iff _ _).mpr rfl
  let y := (Quotient.out (ψ.barredEquiv B (ψ.proj g))).val
  change (B.proj g).val * y⁻¹ ∈ neutral B.group at h
  ext t
  change t * y⁻¹ ∈ neutral B.group ↔ t * (B.proj g).val⁻¹ ∈ neutral B.group
  constructor
  · intro ht
    simpa [← mul_assoc] using (neutral B.group).mul_mem ht ((neutral B.group).inv_mem h)
  · intro ht
    simpa [← mul_assoc] using (neutral B.group).mul_mem ht h

variable (hs : Finite ψ.scalars) (ht : TorusEllipticStatement.{i})

include A hs ht in
private theorem elliptic (g : ψ.centralizer) :
    ψ.proj g ∈ ψ.ellipticSet B ↔ ∀ i, D.mult i = 2 → (d.det g).toAdd.val i = 1 := by
  have h := (ht _ _ _ (A.planes B hs g)).1
  rw [← signs_iff]
  change (∃ y ∈ B.component (ψ.barredEquiv B (ψ.proj g)), Elliptic B.group y) ↔ _
  rw [component_eq]
  constructor
  · rintro ⟨y, hy, he⟩
    exact (h y hy).mp he
  · intro hx
    have hy : (B.proj g).val ∈ Component B.group (B.proj g).val := by
      change (B.proj g).val * (B.proj g).val⁻¹ ∈ neutral B.group
      simp
    exact ⟨_, hy, (h _ hy).mpr hx⟩

include A hs ht in
private theorem weight (h : SigmaEnumerations) (σ : Sigma) (g : ψ.centralizer) :
    B.ePsi h σ (ψ.barredEquiv B (ψ.proj g)) =
      if ∀ i, D.mult i = 2 → (d.det g).toAdd.val i = 1 then
        ((2 : ℝ) ^ Nat.card {i // D.mult i = 2})⁻¹ * σ (n := B.m) ⊥ else 0 := by
  have hr := B.ellReps_spec h (ψ.barredEquiv B (ψ.proj g))
  rw [component_eq] at hr
  have he := ((ht _ _ _ (A.planes B hs g)).2.2 _ hr).2 σ
  rw [signs_iff] at he
  by_cases hx : ∀ i, D.mult i = 2 → (d.det g).toAdd.val i = 1
  · rw [ite_eq_left hx] at he ⊢
    exact he
  · rw [ite_eq_right hx] at he ⊢
    exact he

include A hs ht in
private theorem stable_zero (hd : ∃ i, D.mult i = 2) (σ : Sigma) (hσ : SigmaSupport σ) :
    B.sigmaPsi σ = 0 := by
  by_contra hn
  obtain ⟨_, hc, hz⟩ := hσ (neutral B.group) hn
  have he : Elliptic B.group 1 := by
    have h₁ : cent B.group 1 = neutral B.group := by
      ext g
      simp [cent, Subgroup.mem_centralizer_singleton_iff]
    refine ⟨?_, ?_⟩
    · rw [Units.val_one, Matrix.toLin'_one]
      exact Module.End.isSemisimple_id
    · rwa [h₁, hc]
  have h : ψ.proj 1 ∈ ψ.ellipticSet B := by
    refine ⟨1, ?_, he⟩
    rw [component_eq, map_one, Subgroup.coe_one]
    change (1 : ComplexGL B.m) * 1⁻¹ ∈ neutral B.group
    simp
  obtain ⟨i, hi⟩ := hd
  have hm := (A.elliptic B hs ht 1).mp h i hi
  rw [map_one] at hm
  exact zero_ne_one (α := Bit) hm

end Rotations

private theorem unitary_image {q r : ℕ} {tag : Fin r → I}
    (B : Barred ψ.centralizer (fixedG L.untwisted))
    (hr : ReadsDeterminants d ρ) {e : ψ.Components ≃* Case1 q r}
    (he : d.ReadsUnitary (odd1 q r) tag e)
    (he' : ∀ g, e (ψ.proj g) ∈ ell1 q r ↔ ∀ i, D.mult i = 2 → (d.det g).toAdd.val i = 1)
    (hell : ∀ a, (ρ a).toMul ∈ ψ.ellipticSet B ↔ ∀ i, D.mult i = 2 → a.val i = 1) :
    ∃ loc, ReadsLabels ρ (odd1 q r) tag loc ∧
      ψ.ellipticSet B = ↑((ell1 q r).map loc.toEquiv.toEmbedding) := by
  refine ⟨e.symm, labels hr he, ?_⟩
  ext x
  change x ∈ ψ.ellipticSet B ↔ x ∈ (ell1 q r).map e.symm.toEquiv.toEmbedding
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective ψ.componentKernel x
  change ψ.proj g ∈ ψ.ellipticSet B ↔ ψ.proj g ∈ _
  have hh := hell (d.det g).toAdd
  rw [hr.2.2] at hh
  rw [hh, ← he', Finset.mem_map]
  constructor
  · intro hx
    exact ⟨_, hx, e.symm_apply_apply _⟩
  · rintro ⟨y, hy, hxy⟩
    change e.symm y = ψ.proj g at hxy
    rwa [← hxy, e.apply_symm_apply]

end ParameterImage
open ParameterImage

theorem criticalComponents : CriticalComponentsStatement.{u,v,i} := by
  intro hsign ht W _ L P _ ψ I _ D d
  obtain ⟨⟨e, he⟩, hu⟩ := hsign ψ d
  obtain ⟨ρ, hr⟩ := raw_read e he
  refine ⟨ρ, hr, ?_, ?_⟩
  · intro hm κ odd tag htag
    obtain ⟨e', he'⟩ := (hu hm).1 odd tag htag
    exact ⟨e'.symm, labels hr he'⟩
  · intro B hs A
    have hell : ∀ a, (ρ a).toMul ∈ ψ.ellipticSet B ↔ ∀ i, D.mult i = 2 → a.val i = 1 := by
      intro a
      obtain ⟨g, rfl⟩ := lift_raw d a
      rw [hr.2.2]
      exact A.elliptic B hs ht g
    refine ⟨hell, ?_, A.stable_zero B hs ht, ?_⟩
    · intro h σ a
      obtain ⟨g, rfl⟩ := lift_raw d a
      rw [hr.2.2]
      exact A.weight B hs ht h σ g
    · intro hm q r tag htag hd
      obtain ⟨e', he', he''⟩ := (hu hm).2 q r tag htag hd
      exact unitary_image B hr he' he'' hell

end Langlands.Stabilization.StandardModel
