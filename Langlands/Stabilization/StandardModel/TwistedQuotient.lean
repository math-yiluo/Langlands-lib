import Langlands.Stabilization.StandardModel.TwistedComponents
import Langlands.Stabilization.StandardModel.TwistedSigma
import Langlands.Stabilization.StandardModel.TwoCosetImage
import Mathlib.Algebra.MvPolynomial.Monad

/-! # A matrix realization of the barred twisted centralizer -/

noncomputable section

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Endoscopy.Generic Endoscopy.Data Coefficient

universe u v

variable {n : ℕ} {H E : Subgroup (ComplexGL n)}

private theorem closed_matrix (ha : Algebraic H) : IsClosed (H : Set (ComplexGL n)) := by
  apply isClosed_of_closure_subset
  intro x hx
  apply ha
  intro p hp
  have hc : Continuous fun y : ComplexGL n =>
      MvPolynomial.eval (fun ij => y.val ij.1 ij.2) p :=
    (MvPolynomial.continuous_eval p).comp (show Continuous
      (fun (y : ComplexGL n) (ij : Fin n × Fin n) => y.val ij.1 ij.2) from
        continuous_pi fun ij => Units.continuous_val.matrix_elem ij.1 ij.2)
  exact closure_minimal (t := {y : ComplexGL n |
    MvPolynomial.eval (fun ij => y.val ij.1 ij.2) p = 0})
    (fun y hy => hp y hy) (isClosed_eq hc continuous_const) hx

private theorem algebraic_pair (ha : Algebraic H) (g : ComplexGL n)
    (h : ∀ x, x ∈ E ↔ x ∈ H ∨ x * g⁻¹ ∈ H) : Algebraic E := by
  intro x hx
  apply (h x).mpr
  by_cases hm : x ∈ H
  · exact Or.inl hm
  right
  have : ¬ ∀ p : MvPolynomial (Fin n × Fin n) ℂ,
      (∀ y ∈ H, MvPolynomial.eval (fun ij => y.val ij.1 ij.2) p = 0) →
        MvPolynomial.eval (fun ij => x.val ij.1 ij.2) p = 0 := fun he => hm (ha x he)
  push Not at this
  obtain ⟨p, hp, hp'⟩ := this
  apply ha
  intro q hq
  let F : Fin n × Fin n → MvPolynomial (Fin n × Fin n) ℂ := fun ij =>
    ∑ k, MvPolynomial.X (ij.1, k) * MvPolynomial.C (g⁻¹.val k ij.2)
  let Q := MvPolynomial.bind₁ F q
  have he (y : ComplexGL n) :
      MvPolynomial.eval (fun ij => y.val ij.1 ij.2) Q =
        MvPolynomial.eval (fun ij => (y * g⁻¹).val ij.1 ij.2) q := by
    unfold Q MvPolynomial.eval
    rw [MvPolynomial.eval₂Hom_bind₁]
    simp [F, Matrix.mul_apply]
  have hz := hx (p * Q) (by
    intro y hy
    rw [map_mul, he]
    rcases (h y).mp hy with hy | hy
    · rw [hp y hy, zero_mul]
    · rw [hq _ hy, mul_zero])
  rw [map_mul, he] at hz
  exact (mul_eq_zero.mp hz).resolve_left hp'

private theorem neutral_mono_aux (h : H ≤ E) : neutral H ≤ neutral E := by
  rintro _ ⟨x, hx, rfl⟩
  let f := Subgroup.inclusion h
  have hc : Continuous f := continuous_subtype_val.subtype_mk _
  have hm := hc.mapsTo_connectedComponent 1 hx
  rw [map_one] at hm
  exact ⟨f x, hm, rfl⟩

private theorem neutral_pair (ha : Algebraic H) (hc : neutral H = H) (g : ComplexGL n)
    (h : ∀ x, x ∈ E ↔ x ∈ H ∨ x * g⁻¹ ∈ H) : neutral E = H := by
  have hle : H ≤ E := fun x hx => (h x).mpr (.inl hx)
  refine le_antisymm ?_ (hc ▸ neutral_mono_aux hle)
  rintro _ ⟨x, hx, rfl⟩
  change x.val ∈ H
  by_contra hn
  let A : Set E := {y | y.val ∈ H}
  let B : Set E := {y | y.val * g⁻¹ ∈ H}
  have hA : IsClosed A := (closed_matrix ha).preimage continuous_subtype_val
  have hB : IsClosed B :=
    (closed_matrix ha).preimage (continuous_subtype_val.mul continuous_const)
  obtain ⟨y, _, hy, hy'⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_connectedComponent (x := (1 : E))) A B hA hB
    (fun z _ => (h z.val).mp z.property) ⟨1, mem_connectedComponent, H.one_mem⟩
    ⟨x, hx, ((h _).mp x.property).resolve_left hn⟩
  have hg : g⁻¹ ∈ H := by
    simpa using H.mul_mem (H.inv_mem (show y.val ∈ H from hy))
      (show y.val * g⁻¹ ∈ H from hy')
  exact hn (by simpa using H.mul_mem (((h _).mp x.property).resolve_left hn) (H.inv_mem hg))

private theorem reductive_pair (hr : Reductive H) (hc : neutral H = H) (g : ComplexGL n)
    (h : ∀ x, x ∈ E ↔ x ∈ H ∨ x * g⁻¹ ∈ H) : Reductive E := by
  refine ⟨algebraic_pair hr.1 g h, ?_⟩
  intro U hU hA hC hN hnil
  have hle := neutral_mono_aux hU
  rw [hC, neutral_pair hr.1 hc g h] at hle
  exact hr.2 U hle hA hC (fun x hx => hN x ((h x).mpr (.inl hx))) hnil

variable {W : Type u} [Group W] {P : Type v} [Group P]
  (L : TwistedMatrixLGroup W) (ψ : ParameterImage L.toMatrixLGroup P)

private theorem extension_pair (ht : L.twist ^ 2 ∈ L.dual)
    {g} (hg : g ∈ ψ.twisted L.twist) (x : ComplexGL L.n) :
    x ∈ twistedExtension L ψ ↔ x ∈ ψ.centralizer ∨ x * g⁻¹ ∈ ψ.centralizer := by
  let H := ψ.centralizer
  let t : ψ.liftGroup := ⟨g, ParameterImage.twisted_le_liftGroup L ψ hg⟩
  have hn (y) (hy : y ∈ H) : g * y * g⁻¹ ∈ H :=
    (ψ.liftConj t ⟨y, hy⟩).property
  have hg2 : g * g ∈ H := by
    refine ⟨?_, (Subgroup.centralizer (Set.range ψ.matrix)).mul_mem hg.2 hg.2⟩
    have hm : g * (g * L.twist⁻¹) * g⁻¹ ∈ L.dual := by
      change MonoidHom.inl _ W _ ∈ L.group
      rw [map_mul, map_mul, map_inv]
      exact (Subgroup.mem_normalizer_iff.mp t.property.1 _).mp hg.1
    simpa [pow_two, mul_assoc] using L.dual.mul_mem (L.dual.mul_mem hm hg.1) ht
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact .inl hy
      · refine .inr ⟨?_, (Subgroup.centralizer (Set.range ψ.matrix)).mul_mem hy.2
          ((Subgroup.centralizer (Set.range ψ.matrix)).inv_mem hg.2)⟩
        simpa [mul_assoc] using L.dual.mul_mem hy.1 (L.dual.inv_mem hg.1)
    | one => exact .inl H.one_mem
    | mul y z _ _ hy hz =>
      rcases hy with hy | hy <;> rcases hz with hz | hz
      · exact .inl (H.mul_mem hy hz)
      · exact .inr (by rw [mul_assoc]; exact H.mul_mem hy hz)
      · exact .inr (by simpa [mul_assoc] using H.mul_mem hy (hn z hz))
      · left
        simpa [mul_assoc] using H.mul_mem (H.mul_mem hy (hn _ hz)) hg2
    | inv y _ hy =>
      rcases hy with hy | hy
      · exact .inl (H.inv_mem hy)
      · right
        have h := H.mul_mem (hn _ hy) hg2
        have hgy : g * y ∈ H := by simpa [mul_assoc] using h
        simpa using H.inv_mem hgy
  · rintro (hx | hx)
    · exact Subgroup.subset_closure (.inl hx)
    · have hm : x * g⁻¹ ∈ twistedExtension L ψ := Subgroup.subset_closure (.inl hx)
      simpa using (twistedExtension L ψ).mul_mem hm (show g ∈ twistedExtension L ψ from
        Subgroup.subset_closure (.inr hg))

private theorem fixed_normal (x : ComplexGL L.n) (hx : x ∈ twistedExtension L ψ)
    (z : ComplexGL L.n) (hz : z ∈ fixedG L) : x * z * x⁻¹ ∈ fixedG L := by
  have hle : twistedExtension L ψ ≤ ψ.liftGroup :=
    (Subgroup.closure_le _).mpr (Set.union_subset ψ.centralizer_le_liftGroup
      (ParameterImage.twisted_le_liftGroup L ψ))
  let i := MonoidHom.inl (ComplexGL L.n) W
  have hm : i x ∈ Subgroup.normalizer (L.group : Set _) := (hle hx).1
  constructor
  · change i (x * z * x⁻¹) ∈ L.group
    rw [map_mul, map_mul, map_inv]
    exact (Subgroup.mem_normalizer_iff.mp hm _).mp hz.1
  · change i (x * z * x⁻¹) ∈ Subgroup.centralizer (L.group : Set _)
    rw [map_mul, map_mul, map_inv]
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    have hy' : (i x)⁻¹ * y * i x ∈ L.group := by
      simpa using (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hm) y).mp hy
    have he : ((i x)⁻¹ * y * i x) * i z = i z * ((i x)⁻¹ * y * i x) :=
      Subgroup.mem_centralizer_iff.mp hz.2 _ hy'
    calc
      _ = i x * (((i x)⁻¹ * y * i x) * i z) * (i x)⁻¹ := by group
      _ = _ := by rw [he]; group

private theorem extension_quotient {Z : Subgroup (ComplexGL n)} (B : Barred H Z)
    (ha : Algebraic H) (hc : neutral H = H) (hle : H ≤ E) (g : ComplexGL n)
    (hp : ∀ x, x ∈ E ↔ x ∈ H ∨ x * g⁻¹ ∈ H)
    (hn : ∀ x ∈ E, ∀ z ∈ Z, x * z * x⁻¹ ∈ Z) :
    ∃ (m : ℕ) (q : E →* ComplexGL m), Reductive q.range ∧
      (∀ i j, MatrixRegular E (fun x => (q x).val i j)) ∧
      q.ker.map E.subtype = Z ∧ neutral q.range = (q.comp (Subgroup.inclusion hle)).range := by
  let f := B.group.subtype.comp B.proj
  have hf (i j) : MatrixRegular H (fun x => (f x).val i j) := B.quotient.2.2 i j
  have hker : f.ker.map H.subtype = Z := by
    have he : f.ker = B.proj.ker := by
      ext x
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val (show B.proj x = 1 from h)⟩
    rw [he, B.kernel]
  have hr : Reductive f.range := by
    have he : f.range = B.group := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact (B.proj y).property
      · intro hx
        obtain ⟨y, hy⟩ := B.quotient.1 ⟨x, hx⟩
        exact ⟨y, congrArg Subtype.val hy⟩
    rw [he]
    exact B.reductive
  by_cases hg : g ∈ H
  · have he : E = H := le_antisymm (fun x hx => ((hp x).mp hx).elim id
      (fun h => by simpa using H.mul_mem h hg)) hle
    subst E
    exact ⟨B.m, f, hr, hf, hker, MatrixRegular.neutral_range hc f hf⟩
  let D : TwoCosets H E := ⟨g, hg, hp⟩
  have hnorm (x : H) (h : f x = 1) : D.g⁻¹ * x.val * D.g ∈ f.ker.map H.subtype := by
    have hx : x.val ∈ f.ker.map H.subtype := ⟨x, h, rfl⟩
    rw [hker] at hx ⊢
    simpa only [inv_inv] using hn _ (E.inv_mem D.g_mem) _ hx
  have hro := D.ordinary_reductive f ha hf hr hnorm
  have hco := D.ordinary_connected f ha hc hf
  exact ⟨_, D.induce f, reductive_pair hro hco _ (D.range_pair f), D.induce_regular f ha hf,
    (D.induce_kernel f hnorm).trans hker, neutral_pair hro.1 hco _ (D.range_pair f)⟩

/-- Extend an ordinary barred presentation to the possibly noncentral quotient of
    the group generated by the ordinary and twisted parameter centralizers. -/
def TwistedBarred.ofBarred (ht : L.twist ^ 2 ∈ L.dual) (htors : (ψ.twisted L.twist).Nonempty)
    (ha : Algebraic ψ.centralizer) (hc : neutral ψ.centralizer = ψ.centralizer)
    (B : Barred ψ.centralizer (fixedG L)) : TwistedBarred L ψ := by
  let E := twistedExtension L ψ
  have hle : ψ.centralizer ≤ E := fun _ hx => Subgroup.subset_closure (.inl hx)
  have he := extension_quotient B ha hc hle htors.some (extension_pair L ψ ht htors.some_mem)
    (fixed_normal L ψ)
  let m := he.choose
  let q : E →* ComplexGL m := he.choose_spec.choose
  have hq : Reductive q.range ∧ (∀ i j, MatrixRegular E (fun x => (q x).val i j)) ∧
      q.ker.map E.subtype = fixedG L ∧ neutral q.range = (q.comp (twistedInclusion L ψ)).range :=
    he.choose_spec.choose_spec
  refine ⟨m, q.range, hq.1, q.rangeRestrict, q.rangeRestrict_surjective, hq.2.1, ?_, ?_⟩
  · have hk : q.rangeRestrict.ker = q.ker := by
      ext x
      exact ⟨fun h => congrArg Subtype.val (show q.rangeRestrict x = 1 from h),
        fun h => Subtype.ext h⟩
    rw [hk]
    exact hq.2.2.1
  · ext x
    constructor
    · rintro ⟨u, rfl⟩
      have hm : q (twistedInclusion L ψ u) ∈ neutral q.range := by
        rw [hq.2.2.2]
        exact ⟨u, rfl⟩
      obtain ⟨y, hy, hey⟩ := hm
      exact (show y = q.rangeRestrict (twistedInclusion L ψ u) from Subtype.ext hey) ▸ hy
    · intro hx
      have hm : x.val ∈ neutral q.range := ⟨x, hx, rfl⟩
      rw [hq.2.2.2] at hm
      obtain ⟨u, hu⟩ := hm
      exact ⟨u, Subtype.ext hu⟩

end Langlands.Stabilization.StandardModel
