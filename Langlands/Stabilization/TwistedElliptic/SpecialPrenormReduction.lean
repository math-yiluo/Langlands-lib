import Langlands.Stabilization.TwistedElliptic.SpecialPrenormSteps
import Langlands.Stabilization.TwistedElliptic.PrenormProof

/-! # Assembling the special prenorm theorem from its steps -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Centralizer

universe u

namespace LPair

variable {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}

/-- A conjugate of a prenorm of `p` is again a prenorm of `p`: replace the
transporter `x` by `y⁻¹ x`. -/
theorem IsPrenorm.of_conjugate {A B : LPair D} {p : rationalPoints G}
    (hA : A.IsPrenorm p) (hAB : A.Conjugate B) : B.IsPrenorm p := by
  obtain ⟨x, hx, ha⟩ := hA
  obtain ⟨y, hy, hb⟩ := hAB
  refine ⟨y⁻¹ * x, ?_, ?_⟩
  · rw [TwistedInnerForm.translate, mul_inv_rev, inv_inv, TwistedSpace.conj_mul,
      ← TwistedInnerForm.translate, hx, hy]
  · funext σ
    have h := hb σ
    rw [← ha, TwistedInnerForm.translatedCochain] at h
    have hB : B.a σ = y⁻¹ * (x * D.u σ * (σ • x)⁻¹) * (σ • y) := by
      rw [← h]
      group
    rw [TwistedInnerForm.translatedCochain, smul_mul', smul_inv', hB]
    group

/-- Lemma II.2.3 in the form used for III.4.4: a value of the cochain of a
special pair over `q` is `c b` with `c ∈ I_q` and `b` central in `J_q`. -/
theorem special_decomposition (hc : SpecialCentreStatement.{u}) (A : LPair D)
    (hA : A.Special) (σ : Gal F) :
    ∃ c ∈ L.I A.point, ∃ b ∈ L.centerJ A.point, A.a σ = c * b := by
  obtain ⟨hIJ, -, hcent, -⟩ := hc L A.point A.quasiSemisimple
  obtain ⟨c, hcI, hct⟩ := hA.2 σ
  refine ⟨c, hcI, c⁻¹ * A.a σ, ?_, by group⟩
  refine hcent _ ((L.J A.point).mul_mem ((L.J A.point).inv_mem (hIJ hcI)) (A.mem σ)) ?_
  intro t ht
  calc c⁻¹ * A.a σ * t = c⁻¹ * (A.a σ * t * (A.a σ)⁻¹) * A.a σ := by group
    _ = c⁻¹ * (c * t * c⁻¹) * A.a σ := by rw [hct t ht]
    _ = t * (c⁻¹ * A.a σ) := by group

/-- The cochains of two special pairs over the same point differ pointwise
by elements of the stable centralizer (Labesse III.4.4). -/
theorem cochain_ratio_mem_I_of_special (hc : SpecialCentreStatement.{u}) (A B : LPair D)
    (hA : A.Special) (hB : B.Special) (h : A.point = B.point) (σ : Gal F) :
    B.a σ * (A.a σ)⁻¹ ∈ L.I A.point := by
  obtain ⟨-, hfix, -, hZ⟩ := hc L A.point A.quasiSemisimple
  have hBd : ∀ σ, ∃ c ∈ L.I A.point, ∃ b ∈ L.centerJ A.point, B.a σ = c * b := by
    intro σ
    rw [h]
    exact special_decomposition hc B hB σ
  let C := geomChart L.twist
  obtain ⟨c, hcI, b, hbZ, hab⟩ := special_decomposition hc A hA σ
  obtain ⟨c', hcI', b', hbZ', hab'⟩ := hBd σ
  have hdA := A.descent σ
  have hdB := B.descent σ
  rw [← h] at hdB
  have hconj : C.conj (A.a σ) A.point = C.conj (B.a σ) A.point :=
    mul_left_cancel (hdA.symm.trans hdB)
  rw [hab, hab', C.conj_mul, C.conj_mul, hfix c hcI, hfix c' hcI'] at hconj
  have hw : b * b'⁻¹ ∈ C.centralizer A.point := by
    change C.conj (b * b'⁻¹) A.point = A.point
    rw [C.conj_mul, hconj, ← C.conj_mul, mul_inv_cancel]
    exact (C.centralizer A.point).one_mem
  have hwI := hZ _ ((L.centerJ A.point).mul_mem hbZ ((L.centerJ A.point).inv_mem hbZ')) hw
  have he : B.a σ * (A.a σ)⁻¹ =
      c' * (b * b'⁻¹)⁻¹ * c⁻¹ := by
    rw [hab, hab']
    group
  rw [he]
  exact (L.I A.point).mul_mem ((L.I A.point).mul_mem hcI' ((L.I A.point).inv_mem hwI))
    ((L.I A.point).inv_mem hcI)

/-- The uniqueness assertion of Labesse III.4.4: two special pairs over
the same point are equivalent, with the trivial transporter. -/
theorem equivalent_of_special (hc : SpecialCentreStatement.{u}) (A B : LPair D)
    (hA : A.Special) (hB : B.Special) (h : A.point = B.point) : A.Equivalent B := by
  let C := geomChart L.twist
  refine ⟨1, ?_, fun σ => ?_⟩
  · rw [← h]
    exact (C.centralizer A.point).one_mem
  · simpa only [smul_one, inv_one, one_mul, mul_one] using
      cochain_ratio_mem_I_of_special hc A B hA hB h σ

end LPair

/-- Labesse's proof of III.4.9 from III.3.4, III.4.4, III.4.8 and the
inner-form assertion for special prenorms.
Existence conjugates a prenorm to a quasi-split special pair. The stable
comparison combines the uniqueness of III.4.4 with III.3.6, which is
`LPair.stable_iff_equivalent`. -/
theorem specialPrenormReduction : SpecialPrenormReductionStatement.{u} := by
  intro hc he hq hi F _ _ G hG θ L D
  have part1 : ∀ A B : LPair D, A.Special → B.Special → A.point = B.point → A.Equivalent B :=
    fun A B hA hB h => LPair.equivalent_of_special hc A B hA hB h
  have exist : ∀ p : rationalPoints G, IsQuasiSemisimple θ p →
      ∃ A : LPair D, A.Special ∧ A.IsPrenorm p ∧ L.QuasiSplitI A.point := by
    intro p hp
    obtain ⟨A, hA⟩ := he hG θ L D p hp
    obtain ⟨B, hAB, hB, hBq⟩ := hq hG θ L D A
    exact ⟨B, hB, hA.of_conjugate hAB, hBq⟩
  refine ⟨part1, fun p hp => ⟨⟨?_, fun A hA hpA => hi hG θ L D p A hA hpA⟩, fun s hs => ?_⟩⟩
  · obtain ⟨A, hA, hpA, hAq⟩ := exist p hp
    exact ⟨A.point, ⟨A, rfl, hA, hpA⟩, hAq⟩
  · constructor
    · intro hst
      obtain ⟨A, hA, hpA, -⟩ := exist p hp
      obtain ⟨B, hB, hsB, -⟩ := exist s hs
      exact ⟨A.point, B.point, ⟨A, rfl, hA, hpA⟩, ⟨B, rfl, hB, hsB⟩,
        ⟨A, B, rfl, rfl, hA, hB, (LPair.stable_iff_equivalent D p s hG A B hpA hsB).mp hst⟩⟩
    · rintro ⟨q, r, ⟨A₁, hA₁, hS₁, hP₁⟩, ⟨B₁, hB₁, hT₁, hQ₁⟩, ⟨A₂, B₂, hA₂, hB₂, hS₂, hT₂, hE⟩⟩
      have E := LPair.equivalent_equivalence D
      have h₁ : A₁.Equivalent A₂ := part1 A₁ A₂ hS₁ hS₂ (hA₁.trans hA₂.symm)
      have h₂ : B₂.Equivalent B₁ := part1 B₂ B₁ hT₂ hT₁ (hB₂.trans hB₁.symm)
      exact (LPair.stable_iff_equivalent D p s hG A₁ B₁ hP₁ hQ₁).mpr
        (E.trans (E.trans h₁ hE) h₂)

end Langlands.Stabilization.TwistedElliptic
