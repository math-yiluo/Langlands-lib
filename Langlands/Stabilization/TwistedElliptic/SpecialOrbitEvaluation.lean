import Langlands.Stabilization.TwistedElliptic.SpecialOrbitCodes
import Langlands.Stabilization.TwistedElliptic.SpecialRational
import Langlands.Stabilization.TwistedElliptic.CriterionStableTranslate
import Langlands.Stabilization.TwistedElliptic.CriterionTransporter
import Langlands.GroupScheme.Torus.TorsionDetermination.FieldPointLift

/-! # Comparison of the two transporter discrepancies over an algebraically closed field -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.SpecialOrbit

open GroupScheme Global Endoscopy Adelic InnerFormTransport PrenormTransport

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Group

variable {H : Type*} [Group H]

/-- Two transporters with the same endpoint give a stabilizer element. -/
theorem fixes_of_common_value (θ : H →* H) {g h a : H}
    (he : g⁻¹ * a * θ g = h⁻¹ * a * θ h) :
    (g * h⁻¹)⁻¹ * a * θ (g * h⁻¹) = a := by
  rw [map_mul, map_inv]
  calc
    _ = h * (g⁻¹ * a * θ g) * (θ h)⁻¹ := by group
    _ = a := by rw [he]; group

/-- Recover the original transporter equation after cancelling the central factor. -/
theorem cancel_factor {z t p r s : H} (hz : Commute z r)
    (he : z * t * p * (z * s)⁻¹ = r) : t⁻¹ * r * s = p := by
  calc
    _ = t⁻¹ * z⁻¹ * r * z * s := by rw [mul_assoc _ r z, ← hz.eq]; group
    _ = p := by rw [← he]; group

/-- Cancel the two central factors from the evaluated discrepancy. -/
theorem cancel_discrepancy (I : Subgroup H) {z z' t t' u b : H}
    (hz : z ∈ I) (hz' : z' ∈ I) (hc : Commute z' b)
    (hi : z * t * u * (z' * t')⁻¹ * b⁻¹ ∈ I) : t * u * t'⁻¹ * b⁻¹ ∈ I := by
  have h := I.mul_mem (I.mul_mem (I.inv_mem hz) hi) hz'
  rw [mul_assoc z⁻¹, mul_assoc _ b⁻¹ z', ← hc.inv_right.eq] at h
  convert h using 1
  group

/-- The difference of the transported cocycles is the discrepancy at the
second point once the base cochain is central. -/
theorem compare_discrepancy (y y' t t' b u : H) (hc : ∀ v, Commute u v) :
    (y⁻¹ * (y * t * (y' * t')⁻¹) * y) * (y⁻¹ * (y * b * y'⁻¹ * u⁻¹) * y)⁻¹ =
      t * u * t'⁻¹ * b⁻¹ := by
  calc
    _ = t * (t'⁻¹ * y'⁻¹ * u) * y' * b⁻¹ := by group
    _ = _ := by rw [← (hc _).eq]; group

end Group

variable {F : Type u} [Field F] [NumberField F] {G H H' H'' : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {A : LPair D} {Ω : Set (AdelicGroupPoints F G)}

/-- A central descent cochain at a special point agrees with the special
cochain modulo the stable group. -/
theorem ratio (B : LPair D) (hB : B.Special) (b : Gal F → Geom L.group)
    (hb : D.Descent B.point b) (hZ : ∀ σ, b σ ∈ L.centerJ B.point) (σ : Gal F) :
    B.a σ * (b σ)⁻¹ ∈ L.I B.point := by
  obtain ⟨_, hfix, _, hcent⟩ := specialCentre L B.point B.quasiSemisimple
  obtain ⟨c, hc, z, hz, h⟩ := B.special_decomposition specialCentre hB σ
  have he : (geomChart L.twist).conj (B.a σ) B.point = (geomChart L.twist).conj (b σ) B.point :=
    mul_left_cancel ((B.descent σ).symm.trans (hb σ))
  rw [h, TwistedSpace.conj_mul, hfix c hc] at he
  rw [h, mul_assoc]
  apply mul_mem hc
  apply hcent _ (mul_mem hz (inv_mem (hZ σ)))
  rw [TwistedSpace.conj_mul, he, ← TwistedSpace.conj_mul, mul_inv_cancel,
    SpecialIndexProof.conj_one]

/-- Right division by the specified special cochain gives a point of the
enlarged stable group already over the geometric adeles. -/
theorem Entry.discrepancy_mem (X : Entry A Ω) (hG : IsConnectedReductive G) (σ : Gal F) :
    X.P.discrepancy D X.x σ * (X.P.constantPoint (X.B.a σ))⁻¹ ∈ (wideMap X.P.i).range := by
  have hq : D.IsSpecialPoint X.B.point := ⟨X.B, rfl, X.special⟩
  obtain ⟨b, _, hb, hz, hd⟩ := (specialSpaceStatement hG D X.P hq).1.2.1 X.δ X.x X.hx
  obtain ⟨v, hv⟩ := hd σ
  have he : X.P.discrepancy D X.x σ = X.P.constantPoint (b σ) * wideMap X.P.i v := by
    rw [hv, mul_inv_cancel_left]
  have hc := X.P.commute_stable_point (hz σ) v
  have hi : X.P.constantPoint (X.B.a σ * (b σ)⁻¹) ∈ (wideMap X.P.i).range :=
    X.P.exists_widePoint_of_mem_I (ratio X.B X.special b hb hz σ)
  have h := (wideMap X.P.i).range.mul_mem (show wideMap X.P.i v ∈ (wideMap X.P.i).range from
    ⟨v, rfl⟩) ((wideMap X.P.i).range.inv_mem hi)
  rw [he, hc.eq]
  rwa [map_mul, map_inv, mul_inv_rev, inv_inv, ← mul_assoc] at h

variable {E : Type u} [Field E] [Algebra F E]

/-- The homomorphism on points over `E`. -/
abbrev atField (E : Type u) [Field E] [Algebra F E] (f : H ⟶ H') :=
  H.affinePointsTarget f (CommAlgCat.of F E)

omit [NumberField F] in
theorem atField_comp (f : H ⟶ H') (g : H' ⟶ H'') (x : Lie.AffinePoints H E) :
    atField E (f ≫ g) x = atField E g (atField E f x) :=
  (Category.assoc x f.hom.hom g.hom.hom).symm

omit [NumberField F] in
theorem map_atField {S : Type u} [CommRing S] [Algebra F S] (e : S →ₐ[F] E)
    (f : H ⟶ H') (x : Lie.AffinePoints H S) :
    Lie.affineMap H' e (H.affinePointsTarget f (CommAlgCat.of F S) x) =
      atField E f (Lie.affineMap H e x) :=
  DFunLike.congr_fun (H.affinePointsTarget_naturality f (CommAlgCat.ofHom e)) x

theorem map_wide (e : GeomAdeles F →ₐ[F] E) (f : H ⟶ H') (x : WidePoints H) :
    Lie.affineMap H' e (wideMap f x) = atField E f (Lie.affineMap H e x) :=
  map_atField e f x

/-- Evaluation on the geometric factor. -/
def scalar (e : GeomAdeles F →ₐ[F] E) : AlgebraicClosure F →ₐ[F] E :=
  e.comp Algebra.TensorProduct.includeLeft

theorem map_diagonal (e : GeomAdeles F →ₐ[F] E) (x : Geom H) :
    Lie.affineMap H e (diagonal H x) = Lie.affineMap H (scalar e) x :=
  (Lie.affineMap_comp H _ _ _).symm

theorem map_action (σ : Gal F) (e : GeomAdeles F →ₐ[F] E) (τ : E ≃ₐ[F] E)
    (he : ∀ z, τ (e z) = e (Adelic.sigma σ z)) (x : WidePoints H) :
    Lie.affineMap H e (action H σ x) = Lie.affineMap H τ.toAlgHom (Lie.affineMap H e x) := by
  have hf : τ.toAlgHom.comp e = e.comp (Adelic.sigma σ) := AlgHom.ext he
  rw [← Lie.affineMap_comp, hf, Lie.affineMap_comp]; rfl

theorem map_smul (σ : Gal F) (e : GeomAdeles F →ₐ[F] E) (τ : E ≃ₐ[F] E)
    (he : ∀ z, τ (e z) = e (Adelic.sigma σ z)) (x : Geom H) :
    Lie.affineMap H (scalar e) (σ • x) =
      Lie.affineMap H τ.toAlgHom (Lie.affineMap H (scalar e) x) := by
  rw [← map_diagonal, ← map_diagonal, ← map_action σ e τ he, action_diagonal]; rfl

omit [NumberField F] in
theorem map_conj (e : AlgebraicClosure F →ₐ[F] E) (y q : Geom L.group) :
    Lie.affineMap L.group e ((geomChart L.twist).conj y q) =
      (Lie.affineMap L.group e y)⁻¹ * Lie.affineMap L.group e q *
        atField E L.twist.hom (Lie.affineMap L.group e y) := by
  rw [SpecialIndexProof.conj_eq, geomAut_apply, map_mul, map_mul, map_inv, map_atField]

/-- A geometric point factoring after a field extension already belongs to the
closed stable subgroup. -/
theorem reflect_mem (M : StableModel L q) (e : AlgebraicClosure F →ₐ[F] E)
    {c : Geom L.group} (h : Lie.affineMap L.group e c ∈ (atField E M.i).range) : c ∈ L.I q := by
  obtain ⟨d, hd⟩ := h
  let v := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom e).op
  let a := IsLocalRing.closedPoint E
  have hv : v.left a = IsLocalRing.closedPoint (AlgebraicClosure F) :=
    Subsingleton.elim (α := PrimeSpectrum (AlgebraicClosure F)) _ _
  change d ≫ M.i.hom.hom = v ≫ c at hd
  have ha : M.i.hom.hom.left (d.left a) = c.left (IsLocalRing.closedPoint (AlgebraicClosure F)) := by
    rw [← hv]
    exact congrArg (fun f => f.left a) hd
  have : IsClosedImmersion M.i.hom.hom.left := M.closed
  obtain ⟨t, ht⟩ := TorsionDetermination.exists_lift_of_mem_range M.i.hom.hom.left c.left ha
  rw [← M.range_onPoints]
  suffices h : ∃ r : Geom M.I, M.I.affinePointsTarget M.i _ r = c from h
  refine ⟨Over.homMk t ?_, ?_⟩
  · rw [← Over.w M.i.hom.hom]
    exact (Category.assoc t M.i.hom.hom.left L.group.X.hom).symm.trans
      ((congrArg (· ≫ L.group.X.hom) ht).trans (Over.w c))
  · ext1
    exact ht

open CategoryTheory.MonoidalCategory in
/-- Split a point of the enlargement into the central and original factors. -/
theorem split_point [IsAlgClosed E] (P : Enlargement M R) (x : Lie.AffinePoints P.H E) :
    ∃ (z : Lie.AffinePoints P.Z.toGrp E) (t : Lie.AffinePoints L.group E),
      x = atField E P.z z * atField E P.j t := by
  let f := subgroupMultiplication P.z P.j
  have : Surjective f.left := P.surjective
  have : LocallyOfFinitePresentation f.left := P.presentation
  obtain ⟨w, hw⟩ := exists_lift_of_surjective (K := E) f.left x.left
  let v : (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F E)) ⟶
      P.Z.toGrp.X ⊗ L.group.X :=
    Over.homMk w (by rw [← Over.w f, ← Category.assoc, hw, Over.w x])
  have hv : v ≫ f = x := Over.OverMorphism.ext hw
  refine ⟨v ≫ CartesianMonoidalCategory.fst _ _, v ≫ CartesianMonoidalCategory.snd _ _, ?_⟩
  rw [← hv]
  change v ≫ subgroupMultiplication P.z P.j =
    ((v ≫ CartesianMonoidalCategory.fst _ _) ≫ P.z.hom.hom) *
      ((v ≫ CartesianMonoidalCategory.snd _ _) ≫ P.j.hom.hom)
  rw [← comp_subgroupMultiplication, CartesianMonoidalCategory.lift_comp_fst_snd]

theorem inj_j (P : Enlargement M R) : Function.Injective (atField E P.j) := by
  have : Mono P.j.hom.hom := P.closedJ.mono_overHom
  intro x y h
  exact (cancel_mono P.j.hom.hom).mp h

theorem z_mem (P : Enlargement M R) (z : Lie.AffinePoints P.Z.toGrp E) :
    atField E P.z z ∈ (atField E P.i).range :=
  P.contains _ ⟨z, rfl⟩

theorem z_commute (P : Enlargement M R) (z : Lie.AffinePoints P.Z.toGrp E)
    (g : Lie.AffinePoints P.H E) : Commute (atField E P.z z) g :=
  commute_of_mem_center (P.central _ ⟨z, rfl⟩) g

theorem restrict_mem (P : Enlargement M R) (x : Lie.AffinePoints L.group E)
    (h : atField E P.j x ∈ (atField E P.i).range) : x ∈ (atField E M.i).range := by
  have h' : x ∈ ((SubgroupFunctor.range P.i).comap P.j).carrier
      ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F E))) := h
  rw [P.restrict] at h'
  exact h'

theorem eval_mem (e : GeomAdeles F →ₐ[F] E) (f : H ⟶ H') (x : WidePoints H')
    (hx : x ∈ (wideMap f).range) : Lie.affineMap H' e x ∈ (atField E f).range := by
  obtain ⟨v, rfl⟩ := hx
  exact ⟨Lie.affineMap H e v, (map_wide e f v).symm⟩

theorem restrict_discrepancy (P : Enlargement M R)
    (z z' : Lie.AffinePoints P.Z.toGrp E) (t t' a b : Lie.AffinePoints L.group E)
    (h : atField E P.z z * atField E P.j t * atField E P.j a *
      (atField E P.z z' * atField E P.j t')⁻¹ * (atField E P.j b)⁻¹ ∈ (atField E P.i).range) :
    t * a * t'⁻¹ * b⁻¹ ∈ (atField E M.i).range := by
  apply restrict_mem P
  rw [map_mul, map_mul, map_mul, map_inv, map_inv]
  exact cancel_discrepancy _ (z_mem P z) (z_mem P z') (z_commute P z' _) h

namespace Entry

variable (X : Entry A Ω) (e : GeomAdeles F →ₐ[F] E)
  {z : Lie.AffinePoints X.P.Z.toGrp E} {t : Lie.AffinePoints L.group E}

/-- After splitting off the centre, `t` transports the geometric coordinate
to the evaluated adelic chart point. -/
theorem endpoint (hx : Lie.affineMap X.P.H e X.x = atField E X.P.z z * atField E X.P.j t) :
    t⁻¹ * Lie.affineMap L.group (scalar e) X.B.point * atField E L.twist.hom t =
      Lie.affineMap L.group e (D.phiAdelic X.δ) := by
  have he := congrArg (Lie.affineMap X.P.H e) X.hx.1
  rw [map_mul, map_mul, map_inv, map_wide, map_wide, map_wide, map_diagonal, hx,
    map_mul, ← atField_comp, X.P.onCenter, ← atField_comp, X.P.onGroup, atField_comp] at he
  apply inj_j X.P
  rw [map_mul, map_mul, map_inv]
  exact cancel_factor (z_commute X.P z _) he

/-- One transporter from the base point includes the comparison `y`. -/
theorem endpoint_base (hx : Lie.affineMap X.P.H e X.x = atField E X.P.z z * atField E X.P.j t) :
    let g := Lie.affineMap L.group (scalar e) X.y * t
    g⁻¹ * Lie.affineMap L.group (scalar e) A.point * atField E L.twist.hom g =
      Lie.affineMap L.group e (D.phiAdelic X.δ) := by
  dsimp only
  have h := X.endpoint e hx
  rw [← X.hy, map_conj] at h
  rw [← h, map_mul]
  group

/-- A test automorphism that fixes the base point and the two inner-form
cochains at their values at the identity gives a stabilizer element. -/
theorem fixes_base (σ : Gal F) (τ : E ≃ₐ[F] E) (he : ∀ v, τ (e v) = e (Adelic.sigma σ v))
    (hq : σ • A.point = A.point) (hu : D.u σ = D.u 1) (hz : D.z σ = D.z 1)
    (hx : Lie.affineMap X.P.H e X.x = atField E X.P.z z * atField E X.P.j t) :
    let g := Lie.affineMap L.group (scalar e) X.y * t
    let c := g * (Lie.affineMap L.group τ.toAlgHom g)⁻¹
    let a := Lie.affineMap L.group (scalar e) A.point
    c⁻¹ * a * atField E L.twist.hom c = a := by
  have ha := (adelicChartDescent D).1 X.δ σ
  rw [hu, hz, ← (adelicChartDescent D).1 X.δ 1, map_one] at ha
  have hf : action L.group σ (D.phiAdelic X.δ) = D.phiAdelic X.δ := ha
  have hp := congrArg (Lie.affineMap L.group τ.toAlgHom) (X.endpoint_base e hx)
  dsimp only at hp ⊢
  rw [map_mul, map_mul, map_inv, ← map_smul σ e τ he, hq, ← map_action σ e τ he,
    hf, show ∀ x : Lie.AffinePoints L.group E,
      Lie.affineMap L.group τ.toAlgHom (atField E L.twist.hom x) =
        atField E L.twist.hom (Lie.affineMap L.group τ.toAlgHom x) from
          map_atField τ.toAlgHom L.twist.hom] at hp
  exact fixes_of_common_value _ ((X.endpoint_base e hx).trans hp.symm)

/-- The comparison of the evaluated discrepancy with the special cochain,
now in the original group. -/
theorem ratio_atField (hG : IsConnectedReductive G) (σ : Gal F) (τ : E ≃ₐ[F] E)
    (he : ∀ v, τ (e v) = e (Adelic.sigma σ v))
    (hx : Lie.affineMap X.P.H e X.x = atField E X.P.z z * atField E X.P.j t) :
    t * Lie.affineMap L.group (scalar e) (D.u σ) * (Lie.affineMap L.group τ.toAlgHom t)⁻¹ *
      (Lie.affineMap L.group (scalar e) (X.B.a σ))⁻¹ ∈ (atField E X.M.i).range := by
  have hm := eval_mem e X.P.i
    (X.x * wideMap X.P.j (diagonal L.group (D.u σ)) * (action X.P.H σ X.x)⁻¹ *
      (wideMap X.P.j (diagonal L.group (X.B.a σ)))⁻¹) (X.discrepancy_mem hG σ)
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_wide, map_wide, map_diagonal,
    map_diagonal, map_action σ e τ he, hx, map_mul] at hm
  apply restrict_discrepancy X.P z (Lie.affineMap X.P.Z.toGrp τ.toAlgHom z)
  rw [← map_atField τ.toAlgHom X.P.z, ← map_atField τ.toAlgHom X.P.j]
  exact hm

/-- If inertia gives a stable transporter difference in the test field, the
component of the comparison is trivial in the original geometric group. -/
theorem diff_mem (hG : IsConnectedReductive G) (σ : Gal F) (τ : E ≃ₐ[F] E)
    (he : ∀ v, τ (e v) = e (Adelic.sigma σ v))
    (hu : D.u σ = D.u 1) (ha : A.a σ = A.a 1)
    (hx : Lie.affineMap X.P.H e X.x = atField E X.P.z z * atField E X.P.j t)
    (hi : let Y := Lie.affineMap L.group (scalar e) X.y
          Y⁻¹ * (Y * t * (Lie.affineMap L.group τ.toAlgHom (Y * t))⁻¹) * Y ∈
            (atField E X.M.i).range) : X.diff σ ∈ L.I A.point := by
  have hc : IsCentralPoint (D.u σ) := by rw [hu]; simpa [defect] using D.defect_central 1 1
  have heq : A.a σ = D.u σ := ha.trans ((cochain_one A).trans hu.symm)
  have hu' : ∀ v, Commute (Lie.affineMap L.group (scalar e) (D.u σ)) v :=
    fun v => hc _ ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (scalar e)).op) v
  suffices h : X.y⁻¹ * X.diff σ * X.y ∈ L.I X.B.point by
    rw [← X.hy, I_conj] at h
    rwa [show X.y * (X.y⁻¹ * X.diff σ * X.y) * X.y⁻¹ = X.diff σ by group] at h
  apply reflect_mem X.M (scalar e)
  let J := (atField E X.M.i).range
  have hdiff : (let Y := Lie.affineMap L.group (scalar e) X.y
                Y⁻¹ * (Y * t * (Lie.affineMap L.group τ.toAlgHom (Y * t))⁻¹) * Y) *
      (Lie.affineMap L.group (scalar e) (X.y⁻¹ * X.diff σ * X.y))⁻¹ ∈ J := by
    dsimp only
    simp only [diff, heq, map_mul, map_inv, map_smul σ e τ he]
    rw [compare_discrepancy _ _ _ _ _ _ hu']
    exact X.ratio_atField e hG σ τ he hx
  have h := J.inv_mem (J.mul_mem (J.inv_mem hi) hdiff)
  rw [inv_mul_cancel_left, inv_inv] at h
  exact h

end Entry
end Langlands.Stabilization.TwistedElliptic.SpecialOrbit
