import Langlands.Stabilization.TwistedElliptic.SpecialRational
import Langlands.Stabilization.TwistedElliptic.SpecialInnerComparison
import Langlands.Stabilization.TwistedElliptic.SpecialFactorization
import Langlands.Stabilization.TwistedElliptic.MatchedSubgroups

/-! # Section comparison for special points in two central enlargements -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Enlargement

open GroupScheme Global Adelic Centralizer CosetChart

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q r y : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {N : StableModel L r} {S : TorusResolution N.i}
  {D : TwistedInnerForm θ L} {P : Enlargement M R} {Q : Enlargement N S}
  {x x' : WidePoints P.H} {z z' : WidePoints Q.H}
  {U V : Over (Spec (CommRingCat.of F))}

/-- The same original group part modulo the two auxiliary central tori,
after arbitrary pullback over the geometric adeles. -/
def Aligned (P : Enlargement M R) (Q : Enlargement N S)
    (x : WidePoints P.H) (z : WidePoints Q.H) : Prop :=
  ∀ ⦃U : Over (Spec (CommRingCat.of F))⦄ (v : U ⟶ geomAdelicSpec F) (g : U ⟶ L.group.X),
    P.toAdelicPair.HasPart (v ≫ x) g → Q.toAdelicPair.HasPart (v ≫ z) g

namespace Aligned

private def conjugation (y : Geom L.group) : TestIso L.group L.group where
  atTest v := MulAut.conj (v ≫ diagonal L.group y)⁻¹
  natural := by
    intro U V v p g
    simp only [MulAut.conj_apply, inv_inv, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]

private theorem identifies (hy : D.Identifies q r y) :
    (conjugation y).Identifies M.i N.i := by
  intro U v g
  obtain ⟨T, u, e, he⟩ := rebase v
  let t := (baseChangePointsEquiv (toAlgebraicClosure F) L.group T).symm (e.hom ≫ g)
  have hc : baseChangePointsEquiv (toAlgebraicClosure F) L.group T
      ((overClosure L.group).constantPoint ((geomEquiv L.group).symm y)⁻¹ T) =
      (forgetTest u ≫ diagonal L.group y)⁻¹ := by
    rw [← map_inv (geomEquiv L.group).symm, chart_constant u, map_inv, GrpObj.comp_inv]
  have h := SubgroupFunctor.mem_range_comp_iso_iff
    ((GroupScheme.baseChange (toAlgebraicClosure F)).map M.i)
    ((overClosure L.group).innerIso ((geomEquiv L.group).symm y⁻¹)) t
  rw [M.range_conj hy.1, ← N.geometric, SubgroupFunctor.range_baseChangeHom,
    SubgroupFunctor.range_baseChangeHom, SubgroupFunctor.mem_baseChange,
    SubgroupFunctor.mem_baseChange, comp_innerIso_hom, map_mul, map_mul,
    map_inv (baseChangePointsEquiv (toAlgebraicClosure F) L.group T),
    map_inv (geomEquiv L.group).symm, hc, inv_inv, ← he, Category.assoc,
    ← GrpObj.comp_inv] at h
  simp only [t, MulEquiv.apply_symm_apply, ← MonObj.comp_mul] at h
  change _ ↔ MulAut.conj (v ≫ diagonal L.group y)⁻¹ g ∈ _
  rw [MulAut.conj_apply, inv_inv]
  constructor
  · intro hg
    have hh := (SubgroupFunctor.range N.i).comp_mem e.inv
      (h.mpr ((SubgroupFunctor.range M.i).comp_mem e.hom hg))
    rwa [Iso.inv_hom_id_assoc] at hh
  · intro hg
    have hh := (SubgroupFunctor.range M.i).comp_mem e.inv
      (h.mp ((SubgroupFunctor.range N.i).comp_mem e.hom hg))
    rwa [Iso.inv_hom_id_assoc] at hh

private theorem part_j (P : Enlargement M R) (v : U ⟶ geomAdelicSpec F) (g : WidePoints L.group) :
    P.toAdelicPair.HasPart (v ≫ wideMap P.j g) (v ≫ g) := by
  change P.toAdelicPair.HasPart (v ≫ g ≫ P.j.hom.hom) _
  rw [← Category.assoc]
  exact P.toAdelicPair.hasPart_j _

theorem of_j (P : Enlargement M R) (Q : Enlargement N S) (g : WidePoints L.group) :
    Aligned P Q (wideMap P.j g) (wideMap Q.j g) := by
  intro U v b hb
  apply (part_j Q v g).iff_of_part.mpr
  rw [N.center_inf_range, ← M.center_inf_range]
  exact (part_j P v g).iff_of_part.mp hb

theorem constant (P : Enlargement M R) (Q : Enlargement N S) (b : Geom L.group) :
    Aligned P Q (P.constantPoint b) (Q.constantPoint b) := of_j P Q _

private theorem matches_iff (y : Geom L.group) :
    (conjugation y).Matches P.toAdelicPair Q.toAdelicPair (𝟙 _) x
      ((Q.constantPoint y)⁻¹ * z * Q.constantPoint y) ↔ Aligned P Q x z := by
  have hc {U : Over (Spec (CommRingCat.of F))} (v : U ⟶ geomAdelicSpec F) :
      Q.toAdelicPair.HasPart (v ≫ Q.constantPoint y) (v ≫ diagonal L.group y) := part_j Q v _
  constructor
  · intro h U v g hg
    have hm := h v g hg
    simp only [Category.comp_id, conjugation, MulAut.conj_apply, inv_inv, MonObj.comp_mul,
      GrpObj.comp_inv] at hm
    have ht := ((hc v).mul hm).mul (hc v).inv
    simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using ht
  · intro h U v g hg
    simp only [Category.comp_id, conjugation, MulAut.conj_apply, inv_inv, MonObj.comp_mul,
      GrpObj.comp_inv]
    exact ((hc v).inv.mul (h v g hg)).mul (hc v)

theorem exists_aligned (hy : D.Identifies q r y) (P : Enlargement M R) (Q : Enlargement N S)
    (x : WidePoints P.H) : ∃ z, Aligned P Q x z := by
  obtain ⟨z, h⟩ := (conjugation y).exists_match P.toAdelicPair Q.toAdelicPair (identifies hy) x
  change WidePoints Q.H at z
  refine ⟨Q.constantPoint y * z * (Q.constantPoint y)⁻¹, (matches_iff y).mp ?_⟩
  rwa [← mul_assoc (Q.constantPoint y)⁻¹, inv_mul_cancel_left, inv_mul_cancel_right]

theorem stable (h : Aligned P Q x z) (hy : D.Identifies q r y) :
    x ∈ (wideMap P.i).range ↔
    (Q.constantPoint y)⁻¹ * z * Q.constantPoint y ∈ (wideMap Q.i).range :=
  ((matches_iff y).mpr h).stable (identifies hy)

theorem mul (h : Aligned P Q x z) (hy : D.Identifies q r y) (h' : Aligned P Q x' z') :
    Aligned P Q (x * x') (z * z') := by
  have hm := ((matches_iff y).mpr h).mul (identifies hy) ((matches_iff y).mpr h')
  apply (matches_iff y).mp
  simpa only [mul_assoc, mul_inv_cancel_left] using hm

theorem inv (h : Aligned P Q x z) : Aligned P Q x⁻¹ z⁻¹ := by
  intro U v g hg
  rw [GrpObj.comp_inv] at hg ⊢
  have ha := h v g⁻¹ (by simpa only [inv_inv] using hg.inv)
  simpa only [inv_inv] using ha.inv

theorem gal (h : Aligned P Q x z) (σ : Gal F) :
    Aligned P Q (action P.H σ x) (action Q.H σ z) := by
  intro U v g hg
  have ha := h (v ≫ sigmaSpec σ) g (by rw [Category.assoc]; exact hg)
  rw [Category.assoc] at ha
  exact ha

private theorem mul_inv_mem_iff {H : Type*} [Group H] {K : Subgroup H} {b : H}
    (hb : ∀ k ∈ K, Commute b k) (t : H) : t * b⁻¹ ∈ K ↔ b⁻¹ * t ∈ K := by
  constructor
  · intro ht
    have he := (hb _ ht).eq
    rw [inv_mul_cancel_right] at he
    rwa [← he, inv_mul_cancel_left]
  · intro ht
    have he := (hb _ ht).eq
    rw [mul_inv_cancel_left] at he
    rwa [he, mul_inv_cancel_right]

/-- A special pair fixes the left cosets of all the discrepancies. -/
theorem admissible_iff (P : Enlargement M R) (A : LPair D) (ha : A.point = q) (hs : A.Special)
    (x : WidePoints P.H) :
    P.Admissible D x ↔ ∀ σ, P.discrepancy D x σ * (P.constantPoint (A.a σ))⁻¹ ∈
      (wideMap P.i).range := by
  subst q
  obtain ⟨hIJ, hf, hcen, _⟩ := specialCentre L A.point A.quasiSemisimple
  obtain ⟨b, c, hb, _, hbJ, hcI, hbc⟩ := A.exists_centre_factor hs hIJ hcen
  have hd : D.Descent A.point b := by
    intro σ
    have h := A.descent σ
    rw [hbc σ, (QuasiSplitChart.commute_I_of_centerJ (hbJ σ) (hcI σ)).eq,
      (geomChart L.twist).conj_mul, hf _ (hcI σ)] at h
    exact h
  have hcomm (σ : Gal F) : ∀ k ∈ (wideMap P.i).range, Commute (P.constantPoint (b σ)) k := by
    intro k hk
    have h := (enlargementCentre P).2.2 _ (hbJ σ) (geomAdelicSpec F) (𝟙 _) k hk
    simpa only [Category.id_comp] using h
  have he (σ : Gal F) : P.discrepancy D x σ * (P.constantPoint (A.a σ))⁻¹ ∈
      (wideMap P.i).range ↔ (P.constantPoint (b σ))⁻¹ * P.discrepancy D x σ ∈
        (wideMap P.i).range := by
    have hc : P.constantPoint (c σ) ∈ (wideMap P.i).range := P.exists_widePoint_of_mem_I (hcI σ)
    rw [hbc σ, (QuasiSplitChart.commute_I_of_centerJ (hbJ σ) (hcI σ)).eq,
      map_mul, mul_inv_rev, ← mul_assoc, mul_mem_cancel_right (inv_mem hc),
      mul_inv_mem_iff (hcomm σ)]
  exact ⟨fun h σ => (he σ).mpr (discrepancy_mem_of_descent specialCentre ⟨A, rfl, hs⟩ h hd hbJ σ),
    fun h => ⟨b, hb, hd, hbJ, fun σ => (he σ).mp (h σ)⟩⟩

private theorem change_cochain {H : Type*} [Group H] (w t u a b : H) :
    w⁻¹ * (t * a⁻¹) * w * (w⁻¹ * (w * b * u⁻¹ * a⁻¹)⁻¹ * w) =
      w⁻¹ * t * u * b⁻¹ := by group

theorem admissible (h : Aligned P Q x z) (hy : D.Identifies q r y) (hx : P.Admissible D x) :
    Q.Admissible D ((Q.constantPoint y)⁻¹ * z) := by
  obtain ⟨A, B, ha, hb, hs, ht, hu⟩ := hy.2
  apply (admissible_iff Q B hb ht _).mpr
  intro σ
  have hm : Aligned P Q (P.discrepancy D x σ) (Q.discrepancy D z σ) :=
    (h.mul hy (constant P Q (D.u σ))).mul hy (h.gal σ).inv
  have hk := ((hm.mul hy (constant P Q (A.a σ)).inv).stable hy).mp
    ((admissible_iff P A ha hs _).mp hx σ)
  have hv : Q.constantPoint (y⁻¹ * (y * B.a σ * (σ • y)⁻¹ * (A.a σ)⁻¹)⁻¹ * y) ∈
      (wideMap Q.i).range := Q.exists_widePoint_of_mem_I (hy.conj_mem (inv_mem (hu σ)))
  have hv' := (wideMap Q.i).range.mul_mem hk hv
  simp only [map_mul, map_inv] at hv'
  rw [change_cochain] at hv'
  rw [SpecialDescent.discrepancy_mul, map_inv, inv_inv, ← SpecialDescent.constantPoint_smul]
  exact hv'

/-- The translated representative has exactly the required sections. -/
theorem section_iff (h : Aligned P Q x z) (hy : D.Identifies q r y)
    (v : U ⟶ geomAdelicSpec F) (g : U ⟶ L.group.X) :
    Q.Section ((Q.constantPoint y)⁻¹ * z) v g ↔ P.Section x v ((v ≫ diagonal L.group y) * g) := by
  have hi := identifies (M := M) (N := N) hy
  have hp := ((matches_iff y).mpr h).pull v
  rw [Category.comp_id] at hp
  have hs := ((TestIso.Matches.of_j hi P.toAdelicPair Q.toAdelicPair v
    ((v ≫ diagonal L.group y) * g)).mul hi hp.inv).stable hi
  refine Iff.trans ?_ hs.symm
  have he : (conjugation y).atTest v ((v ≫ diagonal L.group y) * g) ≫ Q.j.hom.hom =
      (g ≫ Q.j.hom.hom) * (v ≫ Q.constantPoint y) := by
    simp only [conjugation, MulAut.conj_apply, inv_inv, inv_mul_cancel_left,
      MonObj.mul_comp, Category.assoc]
    rfl
  change _ ↔ ((conjugation y).atTest v ((v ≫ diagonal L.group y) * g) ≫ Q.j.hom.hom) *
    (v ≫ ((Q.constantPoint y)⁻¹ * z * Q.constantPoint y))⁻¹ ∈ (SubgroupFunctor.range Q.i).carrier U
  rw [he]
  simp only [Section, MonObj.comp_mul, GrpObj.comp_inv, mul_inv_rev, inv_inv,
    mul_assoc, mul_inv_cancel_left]

private theorem part_endpoint (P : Enlargement M R) {x : WidePoints P.H} {d : WidePoints L.group}
    {s : Geom L.group} (he : x⁻¹ * P.constantPoint s * wideMap P.twist.hom x = wideMap P.j d)
    {v : U ⟶ geomAdelicSpec F} {g : U ⟶ L.group.X} (hp : P.toAdelicPair.HasPart (v ≫ x) g) :
    v ≫ d = g⁻¹ * (v ≫ diagonal L.group s) * (g ≫ L.twist.hom.hom.hom) := by
  have : Mono P.j.hom.hom := P.closedJ.mono_overHom
  have hz : (v ≫ x) * (g ≫ P.j.hom.hom)⁻¹ ∈ (SubgroupFunctor.range P.z).carrier U := hp
  obtain ⟨c, hc⟩ := SubgroupFunctor.mem_range.mp hz
  have hx : v ≫ x = (c ≫ P.z.hom.hom) * (g ≫ P.j.hom.hom) := by
    rw [hc, inv_mul_cancel_right]
  have hcenter : c ≫ P.z.hom.hom ∈ (center P.H).carrier U := P.central U ⟨c, rfl⟩
  have hcomm := (commute_of_mem_center hcenter ((v ≫ diagonal L.group s) ≫ P.j.hom.hom)).eq
  apply (cancel_mono P.j.hom.hom).mp
  change x⁻¹ * (diagonal L.group s ≫ P.j.hom.hom) * (x ≫ P.twist.hom.hom.hom) =
    d ≫ P.j.hom.hom at he
  rw [Category.assoc v d, ← he, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
    ← Category.assoc v x, hx]
  simp only [MonObj.mul_comp, GrpObj.inv_comp]
  rw [Category.assoc c, ← Grp.comp_hom_hom, P.onCenter,
    Category.assoc g P.j.hom.hom, ← Grp.comp_hom_hom, P.onGroup, Grp.comp_hom_hom,
    ← Category.assoc g, ← Category.assoc v (diagonal L.group s), mul_inv_rev]
  simp only [mul_assoc]
  rw [← mul_assoc ((v ≫ diagonal L.group s) ≫ P.j.hom.hom), ← hcomm,
    mul_assoc, inv_mul_cancel_left]

private theorem endpoint_formula (hd : P.Descent D) {a : P.Space D} (hx : Quotient.mk _ x = a.val) :
    x⁻¹ * P.constantPoint q * wideMap P.twist.hom x = wideMap P.j (D.phiAdelic (P.endpoint D a)) := by
  have he := ((((hd.2.2 a).2 x hx).1 (P.endpoint D a)).mpr rfl).1
  change x * _ * _ = P.constantPoint q at he
  rw [← he]
  group

theorem endpoint (h : Aligned P Q x z) (hy : D.Identifies q r y)
    (hd : P.Descent D) (hd' : Q.Descent D) {a : P.Space D} {b : Q.Space D}
    (hx : Quotient.mk _ x = a.val) (hz : Quotient.mk _ ((Q.constantPoint y)⁻¹ * z) = b.val) :
    Q.endpoint D b = P.endpoint D a := by
  have he := endpoint_formula hd' hz
  have hr : y⁻¹ * q * geomAut L.twist y = r := hy.1
  have he' : z⁻¹ * Q.constantPoint q * wideMap Q.twist.hom z =
      wideMap Q.j (D.phiAdelic (Q.endpoint D b)) := by
    rw [← he, congrArg Q.constantPoint hr.symm]
    simp only [map_mul, map_inv, mul_inv_rev, inv_inv, SpecialDescent.twist_constantPoint]
    group
  obtain ⟨U, v, hf, hs, hl, g, hg⟩ := P.toAdelicPair.local_part x
  apply (adelicChartDescent D).2.2.1
  apply AdelicCoset.cancel_left_epi v
  exact (part_endpoint Q he' (h v g hg)).trans (part_endpoint P (endpoint_formula hd hx) hg).symm

end Aligned

variable {a a' : P.Space D} {b b' : Q.Space D}

theorem section_congr (h : Quotient.mk (QuotientGroup.rightRel (wideMap P.i).range) x =
    Quotient.mk _ x') (v : U ⟶ geomAdelicSpec F) (g : U ⟶ L.group.X) :
    P.Section x v g ↔ P.Section x' v g := by
  have hh : x' * x⁻¹ ∈ (SubgroupFunctor.range P.i).carrier (geomAdelicSpec F) :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact h)
  have ht := (SubgroupFunctor.range P.i).comp_mem v hh
  rw [MonObj.comp_mul, GrpObj.comp_inv] at ht
  unfold Section
  rw [← mul_mem_cancel_right ht (y := (g ≫ P.j.hom.hom) * (v ≫ x')⁻¹),
    mul_assoc, inv_mul_cancel_left]

theorem mk_eq_of_sections (h : ∀ (U : Over (Spec (CommRingCat.of F)))
    (v : U ⟶ geomAdelicSpec F) (g : U ⟶ L.group.X), P.Section x' v g → P.Section x v g) :
    Quotient.mk (QuotientGroup.rightRel (wideMap P.i).range) x = Quotient.mk _ x' := by
  obtain ⟨U, v, hf, hs, hl, g, hg⟩ := P.toAdelicPair.local_part x'
  have ht : (v ≫ x') * (g ≫ P.j.hom.hom)⁻¹ ∈ (SubgroupFunctor.range P.i).carrier U :=
    P.contains _ hg
  have hg' : P.Section x' v g := by
    simpa only [Section, mul_inv_rev, inv_inv] using inv_mem ht
  have hgx := h U v g hg'
  unfold Section at hgx
  have hm := mul_mem ht hgx
  have : Mono P.i.hom.hom := P.closedI.mono_overHom
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  apply SubgroupFunctor.isFppfLocal_range P.i _ _ v hf hs hl
  rw [MonObj.comp_mul, GrpObj.comp_inv]
  rwa [mul_assoc, inv_mul_cancel_left] at hm

theorem related_iff_sections (hx : Quotient.mk _ x = a.val) (hz : Quotient.mk _ z = b.val) :
    Related D P Q y a b ↔ ∀ U (v : U ⟶ geomAdelicSpec F) (g : U ⟶ L.group.X),
      Q.Section z v g ↔ P.Section x v ((v ≫ diagonal L.group y) * g) := by
  refine ⟨fun h => h x z hx hz, ?_⟩
  intro h x' z' hx' hz' U v g
  rw [section_congr (P := Q) (hz'.trans hz.symm), section_congr (P := P) (hx'.trans hx.symm)]
  exact h U v g

namespace Related

theorem symm (h : Related D P Q y a b) : Related D Q P y⁻¹ b a := by
  intro z x hz hx U v g
  rw [h x z hx hz, map_inv, GrpObj.comp_inv, mul_inv_cancel_left]

theorem unique (h : Related D P Q y a b) (h' : Related D P Q y a b') : b = b' := by
  obtain ⟨x, hx⟩ := Quotient.exists_rep a.val
  obtain ⟨z, hz⟩ := Quotient.exists_rep b.val
  obtain ⟨z', hz'⟩ := Quotient.exists_rep b'.val
  apply Subtype.ext
  rw [← hz, ← hz']
  exact mk_eq_of_sections (P := Q) fun U v g hg =>
    (h x z hx hz U v g).mpr ((h' x z' hx hz' U v g).mp hg)

theorem exists_endpoint (hG : IsConnectedReductive G) (hy : D.Identifies q r y)
    (Q : Enlargement N S) (a : P.Space D) :
    ∃ b : Q.Space D, Related D P Q y a b ∧ Q.endpoint D b = P.endpoint D a := by
  obtain ⟨A, B, ha, hb, hs, ht, _⟩ := hy.2
  have hd := (specialSpaceStatement hG D P ⟨A, ha, hs⟩).1
  have hd' := (specialSpaceStatement hG D Q ⟨B, hb, ht⟩).1
  obtain ⟨x, hx⟩ := Quotient.exists_rep a.val
  obtain ⟨z, h⟩ := Aligned.exists_aligned hy P Q x
  obtain ⟨b, hz⟩ := (hd'.1 _).mp (h.admissible hy (a.2 x hx))
  exact ⟨b, (related_iff_sections hx hz).mpr (fun _ v g => h.section_iff hy v g),
    h.endpoint hy hd hd' hx hz⟩

/-- The section relation is the graph of an endpoint-preserving equivalence. -/
theorem exists_equiv (hG : IsConnectedReductive G) (hy : D.Identifies q r y)
    (P : Enlargement M R) (Q : Enlargement N S) :
    ∃ e : P.Space D ≃ Q.Space D,
      (∀ a b, Related D P Q y a b ↔ e a = b) ∧ ∀ a, Q.endpoint D (e a) = P.endpoint D a := by
  choose f hf he using exists_endpoint (P := P) hG hy Q
  choose k hk _hkEnd using exists_endpoint (P := Q) hG hy.symm P
  have hk' (b : Q.Space D) : Related D P Q y (k b) b := by
    simpa only [inv_inv] using (hk b).symm
  exact ⟨⟨f, k, fun a => (hk' _).symm.unique (hf a).symm, fun b => (hf _).unique (hk' b)⟩,
    fun a b => ⟨fun h => (hf a).unique h, fun h => by
      change f a = b at h
      rw [← h]
      exact hf a⟩, he⟩

private theorem mul_right {H : Type*} [Group H] {K : Subgroup H} {s t : H}
    (h : Quotient.mk (QuotientGroup.rightRel K) s = Quotient.mk _ t) (u : H) :
    Quotient.mk (QuotientGroup.rightRel K) (s * u) = Quotient.mk _ (t * u) := by
  rw [Quotient.eq, QuotientGroup.rightRel_apply] at h ⊢
  rwa [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

/-- For any representative of the first point we can choose the second one
by lifting the very same original group parts before translating by `y⁻¹`. -/
theorem lift (h : Related D P Q y a b) (hy : D.Identifies q r y)
    (hx : Quotient.mk _ x = a.val) :
    ∃ t : WidePoints Q.H, Aligned P Q x t ∧ Quotient.mk _ ((Q.constantPoint y)⁻¹ * t) = b.val := by
  obtain ⟨t, ht⟩ := Aligned.exists_aligned hy P Q x
  obtain ⟨z, hz⟩ := Quotient.exists_rep b.val
  refine ⟨t, ht, Eq.trans ?_ hz⟩
  exact mk_eq_of_sections (P := Q) fun U v g hg =>
    (ht.section_iff hy v g).mpr ((h x z hx hz U v g).mp hg)

/-- Right multiplication by aligned elements respects the section relation. -/
theorem translate (h : Related D P Q y a b) (hy : D.Identifies q r y)
    (hx : Quotient.mk _ x = a.val) (hz : Quotient.mk _ z = b.val)
    (ht : Aligned P Q x' z') (ha : Quotient.mk _ (x * x') = a'.val)
    (hb : Quotient.mk _ (z * z') = b'.val) : Related D P Q y a' b' := by
  obtain ⟨t, hxt, ht'⟩ := h.lift hy hx
  have he := (mul_right (ht'.trans hz.symm) z').trans hb
  rw [mul_assoc] at he
  exact (related_iff_sections ha he).mpr fun _ v g => (hxt.mul hy ht).section_iff hy v g

/-- Aligned translations stabilize the two representatives simultaneously. -/
theorem stabilizes (h : Related D P Q y a b) (hy : D.Identifies q r y)
    (hx : Quotient.mk _ x = a.val) (hz : Quotient.mk _ z = b.val)
    (ht : Aligned P Q x' z') :
    x * x' * x⁻¹ ∈ (wideMap P.i).range ↔ z * z' * z⁻¹ ∈ (wideMap Q.i).range := by
  obtain ⟨t, hxt, ht'⟩ := h.lift hy hx
  have hm := ((hxt.mul hy ht).mul hy hxt.inv).stable hy
  let K := QuotientGroup.rightRel (wideMap Q.i).range
  let w := (Q.constantPoint y)⁻¹ * t
  have hw : Quotient.mk K w = Quotient.mk K z := ht'.trans hz.symm
  have he : Quotient.mk K w = Quotient.mk K (w * z') ↔
      Quotient.mk K z = Quotient.mk K (z * z') := by
    rw [mul_right hw z', hw]
  dsimp only [K] at he
  simp only [Quotient.eq, QuotientGroup.rightRel_apply] at he
  apply hm.trans
  simpa only [w, mul_inv_rev, inv_inv, mul_assoc] using he

end Related

end Langlands.Stabilization.TwistedElliptic.Enlargement
