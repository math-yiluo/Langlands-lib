import Langlands.Stabilization.TwistedElliptic.MatrixSection

/-! # The equivalence relation on torus-marked Weil sections -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic

open Endoscopy Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient Topology
open scoped Pointwise

universe u v

set_option autoImplicit false

variable {W : Type u} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {b : W → ComplexGL L.n}
  {S T : MatrixSection L b} {x : ComplexGL L.n}

namespace MatrixSection

/-- Conjugacy of twisted elements up to the centre of the dual group. -/
def Conjugates (S T : MatrixSection L b) (x : ComplexGL L.n) : Prop :=
  x ∈ L.dual ∧ ∃ z ∈ center L.toMatrixLGroup, x * S.s * x⁻¹ = z * T.s

theorem Conjugates.symm (h : S.Conjugates T x) : T.Conjugates S x⁻¹ := by
  obtain ⟨hx,z,hz,he⟩ := h
  have hc : x⁻¹ * z = z * x⁻¹ :=
    Subgroup.mem_centralizer_iff.mp hz.2 _ (L.dual.inv_mem hx)
  refine ⟨L.dual.inv_mem hx,z⁻¹,(center L.toMatrixLGroup).inv_mem hz,?_⟩
  calc
    _ = z⁻¹ * (z * x⁻¹ * T.s * x) := by group
    _ = z⁻¹ * (x⁻¹ * (z * T.s) * x) := by rw [← hc]; group
    _ = _ := by rw [← he]; group

theorem Conjugates.conj_mem (h : S.Conjugates T x) {y : ComplexGL L.n} (hy : y ∈ S.H) :
    x * y * x⁻¹ ∈ T.H := by
  obtain ⟨hx,z,hz,he⟩ := h
  let k := fun a => x * a * x⁻¹
  have hk : Continuous k := (continuous_const.mul continuous_id).mul continuous_const
  have hi : k '' (S.centralizer : Set (ComplexGL L.n)) ⊆ T.centralizer := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨ha,hs⟩ := (S.mem_centralizer _).mp ha
    have hb : k a ∈ L.dual := L.dual.mul_mem (L.dual.mul_mem hx ha) (L.dual.inv_mem hx)
    have hz' : k a * z = z * k a := Subgroup.mem_centralizer_iff.mp hz.2 _ hb
    refine (T.mem_centralizer _).mpr ⟨hb,?_⟩
    apply mul_left_cancel (a := z)
    calc
      _ = x * (S.s * a) * x⁻¹ := by rw [← mul_assoc, ← he]; dsimp [k]; group
      _ = k a * (z * T.s) := by rw [hs, ← he]; dsimp [k]; group
      _ = _ := by rw [← mul_assoc, hz', mul_assoc]
  change y ∈ (neutral S.centralizer : Set _) at hy
  change k y ∈ (neutral T.centralizer : Set _)
  rw [Delta.neutral_eq] at hy ⊢
  have ht := hk.continuousOn.image_connectedComponentIn_subset
    (show (1 : ComplexGL L.n) ∈ (S.centralizer : Set (ComplexGL L.n)) from S.centralizer.one_mem)
    (Set.mem_image_of_mem k hy)
  rw [show k 1 = 1 by simp [k]] at ht
  exact connectedComponentIn_mono _ hi ht

theorem Conjugates.extension_iff (h : S.Conjugates T x) :
    ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • S.extension = T.extension ↔
    ∀ w, x⁻¹ * T.c w * x * (S.c w)⁻¹ ∈ S.H := by
  have hin (a : ComplexGL L.n) (w : W) :
      (a,w) ∈ ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • S.extension ↔
      x⁻¹ * a * x * (S.c w)⁻¹ ∈ S.H := by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv ConjAct.toConjAct,
      ConjAct.toConjAct_smul]
    simp only [MonoidHom.inl_apply, Prod.mul_def, Prod.fst_inv, Prod.snd_inv, inv_inv, inv_one,
      one_mul, mul_one, mem_extension]
  constructor
  · intro eq w
    exact (hin _ w).mp (eq.symm ▸ T.lift_mem w)
  intro hc
  ext ⟨a,w⟩
  rw [hin,T.mem_extension]
  change _ ↔ a * (T.c w)⁻¹ ∈ T.H
  constructor
  · intro ha
    have hy := h.conj_mem (S.H.mul_mem ha (S.H.inv_mem (hc w)))
    convert hy using 1
    group
  · intro ha
    have hy := S.H.mul_mem (h.symm.conj_mem ha) (hc w)
    convert hy using 1
    group

end MatrixSection

variable (U : Type v) [CommGroup U] [TopologicalSpace U] [MulDistribMulAction W U]

/-- A self-centralizing dual torus in the connected centralizer, with its Weil action. -/
structure MatrixMark (S : MatrixSection L b) where
  j : U →* ComplexGL L.n
  embedding : IsClosedEmbedding j
  le : j.range ≤ S.H
  maximal : ∀ g ∈ S.H, (∀ t, g * j t = j t * g) → g ∈ j.range
  action : ∀ (w : W) (t : U), j (w • t) = S.c w * j t * (S.c w)⁻¹

namespace MatrixMark

variable {U} (P : MatrixMark U S) (Q : MatrixMark U T)

/-- Equivalence from KS §7.1 in matrix coordinates, including a continuous torus cocycle. -/
def EquivalentAt (x : ComplexGL L.n) : Prop :=
  S.Conjugates T x ∧ (∀ t, x * P.j t * x⁻¹ = Q.j t) ∧
    ∃ u : W → U, Continuous u ∧ (∀ v w, u (v * w) = u v * (v • u w)) ∧
      ∀ w, x * (P.j (u w) * S.c w) * x⁻¹ = T.c w

private theorem commutes (hj : ∀ t, x * P.j t * x⁻¹ = Q.j t) (w : W) (t : U) :
    let g := x⁻¹ * T.c w * x * (S.c w)⁻¹
    g * P.j t = P.j t * g := by
  obtain ⟨a,rfl⟩ : ∃ a, w • a = t := ⟨w⁻¹ • t, smul_inv_smul w t⟩
  have he : P.j (w • a) = x⁻¹ * (T.c w * (x * P.j a * x⁻¹) * (T.c w)⁻¹) * x := by
    rw [hj, ← Q.action, ← hj]; group
  dsimp only
  calc
    _ = x⁻¹ * T.c w * x * P.j a * (S.c w)⁻¹ := by rw [P.action]; group
    _ = _ := by rw [he]; group

private theorem cocycle (u : W → U)
    (hu : ∀ w, P.j (u w) = x⁻¹ * T.c w * x * (S.c w)⁻¹) :
    ∀ v w, u (v * w) = u v * (v • u w) := by
  intro v w
  apply P.embedding.injective
  rw [map_mul, P.action, hu, hu, hu, map_mul, map_mul]
  group

/-- Conjugating the matrix data compatibly with the two marked embeddings is
precisely the KS relation. -/
theorem equivalentAt_iff (hL : IsClosed (L.dual : Set (ComplexGL L.n))) (x : ComplexGL L.n) :
    P.EquivalentAt Q x ↔ (S.datum hL).IsEquivalence (T.datum hL) x ∧
      ∀ t, x * P.j t * x⁻¹ = Q.j t := by
  constructor
  · rintro ⟨h,hj,u,_,_,hu⟩
    refine ⟨⟨h.1,h.extension_iff.mpr ?_,h.2⟩,hj⟩
    intro w
    apply P.le
    exact ⟨u w,by rw [← hu]; group⟩
  · rintro ⟨⟨hx,he,hz⟩,hj⟩
    have h : S.Conjugates T x := ⟨hx,hz⟩
    have hc := h.extension_iff.mp he
    have hr := fun w => P.maximal _ (hc w) (P.commutes Q hj w)
    choose u hu using hr
    refine ⟨h,hj,u,?_,P.cocycle u hu,?_⟩
    · apply P.embedding.isInducing.continuous_iff.mpr
      change Continuous (fun w => P.j (u w))
      simp_rw [hu]
      exact ((continuous_const.mul T.c.continuous).mul continuous_const).mul S.c.continuous.inv
    · intro w
      rw [hu]; group

/-- A marking on the matrix datum, forgetting the choice of compatible section. -/
def Marks (D : EndoscopicDatum L b) (j : U →* ComplexGL L.n) : Prop :=
  IsClosedEmbedding j ∧ j.range ≤ D.dual ∧
    (∀ g ∈ D.dual, (∀ t, g * j t = j t * g) → g ∈ j.range) ∧
    ∃ c : W →* ComplexGL L.n × W, Continuous c ∧
      (∀ w, c w ∈ D.group ∧ (c w).2 = w) ∧
      ∀ (w : W) (t : U), j (w • t) = (c w).1 * j t * (c w).1⁻¹

variable (hL : IsClosed (L.dual : Set (ComplexGL L.n)))

theorem marks : Marks (S.datum hL) P.j := by
  have hk : (S.datum hL).dual = S.H := Subgroup.ext S.kernel
  unfold Marks
  rw [hk]
  exact ⟨P.embedding,P.le,P.maximal,S.c.toMonoidHom.prod (MonoidHom.id _),
    S.c.continuous.prodMk continuous_id,fun w => ⟨S.lift_mem w,rfl⟩,P.action⟩

theorem marks_iff (D : EndoscopicDatum L b) (j : U →* ComplexGL L.n) :
    Marks D j ↔ ∃ (S : MatrixSection L b) (P : MatrixMark U S),
      S.datum hL = D ∧ P.j = j := by
  constructor
  · rintro ⟨hj,hk,hm,c,hc,hs,he⟩
    let R := MatrixSection.ofSplitting D c hc hs
    have eq : R.extension = D.group := MatrixSection.extension_ofSplitting D c hc hs
    have hD : R.datum hL = D := by unfold MatrixSection.datum; simp only [eq]; rfl
    have hd : D.dual = R.H := by rw [← hD]; exact Subgroup.ext R.kernel
    rw [hd] at hk hm
    exact ⟨R,⟨j,hj,hk,hm,he⟩,hD,rfl⟩
  · rintro ⟨R,M,rfl,rfl⟩
    exact M.marks hL

end MatrixMark
end Langlands.Stabilization.TwistedElliptic
