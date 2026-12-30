import Langlands.Stabilization.TwistedElliptic.SpecialMeasureReduction
import Langlands.Stabilization.TwistedElliptic.EnlargementCentreProof
import Langlands.Stabilization.TwistedElliptic.TransporterClassConcrete
import Langlands.Stabilization.TwistedElliptic.CriterionCrossedRealization
import Langlands.Stabilization.TwistedElliptic.AbsoluteLevel
import Langlands.Endoscopy.Rigid.Global.AdjointContinuity

/-! # Finite Galois levels for cochains with prescribed discrepancy -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.DiscrepancyCount

open GroupScheme Global Adelic TensorGaloisPoint

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- At a finite Galois level, a family with common universally central defect
has countable image under any function invariant under changes of cochain. -/
def FiniteCountStatement : Prop :=
  ∀ {F K : Type u} [Field F] [NumberField F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K]
    (I : GroupScheme (Spec (CommRingCat.of F))) (_hI : IsConnectedReductive I)
    {Idx β : Type u} (x : Idx → (K ≃ₐ[F] K) → Lie.AffinePoints I (K ⊗[F] Adeles F)) (f : Idx → β),
    (∀ i j σ τ {S : Type u} [CommRing S] [Algebra F S] (p : K ⊗[F] Adeles F →ₐ[F] S)
      (z : Lie.AffinePoints I S),
      Lie.affineMap I p (x j σ * conjugate F K (Adeles F) I σ (x j τ) * (x j (σ * τ))⁻¹) * z =
        z * Lie.affineMap I p (x i σ * conjugate F K (Adeles F) I σ (x i τ) * (x i (σ * τ))⁻¹)) →
    (∀ i j, (∃ z : Lie.AffinePoints I (K ⊗[F] Adeles F), ∀ σ,
      x j σ = z * x i σ * (conjugate F K (Adeles F) I σ z)⁻¹) → f i = f j) →
    (Set.range f).Countable

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {D : TwistedInnerForm θ L} {P : Enlargement M R}

local notation "Ω" => AlgebraicClosure F
local notation "Levels" => FiniteGaloisIntermediateField F Ω

/-- A locally constant function with countable target is specified by a finite
Galois subfield and finitely many values. -/
private theorem countable_functions (Y : Type u) [Countable Y] :
    {b : Gal F → Y | IsLocallyConstant b}.Countable := by
  have := WeilTower.countable_levels F Ω
  let lift (E : Levels) (a : (E ≃ₐ[F] E) → Y) (σ : Gal F) := a (σ.restrictNormal E)
  have h : (⋃ E : Levels, Set.range (lift E)).Countable :=
    Set.countable_iUnion fun E => Set.countable_range (lift E)
  apply h.mono
  intro b hb
  obtain ⟨E, hE⟩ := GaloisCohomology.Local.exists_finiteGalois_rightInvariant F Ω hb
  refine Set.mem_iUnion.mpr ⟨E, fun s => b (s.liftNormal Ω), ?_⟩
  funext σ
  have hm := GaloisCohomology.Local.inv_mul_mem_fixingSubgroup F Ω (E := E.1)
    (σ := σ) (σ' := (σ.restrictNormal E).liftNormal Ω)
    ((σ.restrictNormal E).restrict_liftNormal Ω).symm
  simpa [lift] using hE σ _ hm

section ScalarExtension

open Algebra.TensorProduct

omit [NumberField F] in
/-- Test centrality after an injective extension `t`. Tensor both algebras
with `S` over the field and then specialize the first tensor factor by `p`. -/
private theorem descend_commute {A B S : Type u} [CommRing A] [Algebra F A]
    [CommRing B] [Algebra F B] [CommRing S] [Algebra F S]
    [IsAffine G.X.left] (t : A →ₐ[F] B) (ht : Function.Injective t)
    (x : Lie.AffinePoints G A) (hx : Lie.affineMap G t x ∈ (center G).carrier
      ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F B))))
    (p : A →ₐ[F] S) (z : Lie.AffinePoints G S) : Commute (Lie.affineMap G p x) z := by
  let i := Algebra.TensorProduct.map t (AlgHom.id F S)
  have hi : Function.Injective i :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := S) t.toLinearMap ht
  have hc : Commute (Lie.affineMap G (includeLeft : A →ₐ[F] A ⊗[F] S) x)
      (Lie.affineMap G (includeRight : S →ₐ[F] A ⊗[F] S) z) := by
    apply (commute_iff_eq _ _).mpr
    apply CocharacterDatum.affineMap_injective i hi
    dsimp only [i]
    rw [map_mul, map_mul, ← Lie.affineMap_comp, ← Lie.affineMap_comp,
        map_comp_includeLeft, map_comp_includeRight, AlgHom.comp_id, Lie.affineMap_comp]
    exact (hx _ ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom
      (includeLeft : B →ₐ[F] B ⊗[F] S)).op) _).eq
  have h := hc.map (Lie.affineMap G (productMap p (AlgHom.id F S)))
  rwa [← Lie.affineMap_comp, ← Lie.affineMap_comp, productMap_left,
    productMap_right, Lie.affineMap_id] at h

end ScalarExtension

private abbrev centralizerPoints (P : Enlargement M R) : Subgroup (WidePoints P.H) :=
  (SubgroupFunctor.range P.i).centralizer.carrier (TransporterConcrete.base F)

private theorem commute_stable {d : WidePoints P.H} (hd : d ∈ centralizerPoints P)
    (y : WidePoints P.I) : Commute d (wideMap P.i y) := by
  have h := hd _ (𝟙 _) (wideMap P.i y) ⟨y, rfl⟩
  rwa [Category.id_comp] at h

/-- The closed inclusion detects centrality on every test scheme. -/
private theorem center_of_image {x : WidePoints P.I} (hx : wideMap P.i x ∈ centralizerPoints P) :
    x ∈ (center P.I).carrier (TransporterConcrete.base F) := by
  have := P.closedI.mono_overHom
  intro U a y
  apply (commute_iff_eq _ _).mpr
  apply (cancel_mono P.i.hom.hom).mp
  simp only [MonObj.mul_comp, Category.assoc]
  exact (hx U a (y ≫ P.i.hom.hom) ⟨y, rfl⟩).eq

/-- In the ambient group, removing the central factors leaves a defect
depending only on those factors and the prescribed inner cochain. -/
private def remainder (P : Enlargement M R) (D : TwistedInnerForm θ L)
    (b : Gal F → Geom L.group) (σ τ : Gal F) : WidePoints P.H :=
  (P.constantPoint (b σ) * action P.H σ (P.constantPoint (b τ)))⁻¹ *
    P.constantPoint (defect D.u σ τ) * P.constantPoint (b (σ * τ))

private theorem acted_mem (P : Enlargement M R) (σ : Gal F) {a : Geom L.group}
    (ha : a ∈ L.centerJ q) : action P.H σ (P.constantPoint a) ∈ centralizerPoints P :=
  (SubgroupFunctor.range P.i).centralizer.comp_mem (TransporterConcrete.rho σ)
    ((enlargementCentre P).2.2 _ ha)

private theorem remainder_mem (P : Enlargement M R) (D : TwistedInnerForm θ L)
    {b : Gal F → Geom L.group} (hb : ∀ σ, b σ ∈ L.centerJ q) (σ τ : Gal F) :
    remainder P D b σ τ ∈ centralizerPoints P := by
  have h σ : P.constantPoint (b σ) ∈ centralizerPoints P := (enlargementCentre P).2.2 _ (hb σ)
  have hd := (enlargementCentre P).1 _ (D.defect_central σ τ)
  exact mul_mem (mul_mem (inv_mem (mul_mem (h σ) (acted_mem P σ (hb τ))))
    (TransporterConcrete.center_mem_centralizer _ hd)) (h _)

/-- Cancel the geometric factors in the defect equation, commuting only the
translated second factor past the first stabilizer value. -/
private theorem strip_defect {c : Gal F → WidePoints P.H} (hc : P.Cochain D c)
    {b : Gal F → Geom L.group} (hb : ∀ σ, b σ ∈ L.centerJ q)
    {m : Gal F → WidePoints P.I} (hm : ∀ σ, c σ = P.constantPoint (b σ) * wideMap P.i (m σ))
    (σ τ : Gal F) :
    wideMap P.i (m σ * action P.I σ (m τ) * (m (σ * τ))⁻¹) = remainder P D b σ τ := by
  have he := hc.2.1 σ τ
  rw [hm, hm, hm, map_mul, action_wideMap] at he
  rw [remainder, ← he, map_mul, map_mul, map_inv]
  have h := (commute_stable (acted_mem P σ (hb τ)) (m σ)).symm.eq
  rw [mul_assoc (P.constantPoint (b σ)) (wideMap P.i (m σ)),
    ← mul_assoc (wideMap P.i (m σ)), h]
  group

/-- A single change of cochain gives equality of the sets of all changes. -/
private theorem class_eq {c d : Gal F → WidePoints P.H} {i : WidePoints P.H}
    (hi : i ∈ (wideMap P.i).range) (h : ∀ σ, d σ = i * c σ * (action P.H σ i)⁻¹) :
    P.cochainClass c = P.cochainClass d := by
  ext e
  constructor
  · rintro ⟨k, hk, he⟩
    refine ⟨k * i⁻¹, mul_mem hk (inv_mem hi), fun σ => ?_⟩
    rw [he, h, map_mul, map_inv]
    group
  · rintro ⟨k, hk, he⟩
    refine ⟨k * i, mul_mem hk hi, fun σ => ?_⟩
    rw [he, h, map_mul]
    group

section Level

variable (E : FiniteGaloisIntermediateField F (AlgebraicClosure F))

local notation "Γ" => E ≃ₐ[F] E
private noncomputable abbrev levelEmbedding := Elliptic.levelMap (A := Adeles F) E.1
local notation "t" => levelEmbedding E
local notation "A" => E ⊗[F] Adeles F

/-- Cochains with a specified central factor and stabilizer part defined over `E`. -/
private def slice (P : Enlargement M R) (D : TwistedInnerForm θ L) (b : Gal F → Geom L.group) :
    Set (Gal F → WidePoints P.H) :=
  {c | P.Cochain D c ∧ ∃ x : (Γ) → Lie.AffinePoints P.I (A), ∀ σ : Gal F,
    c σ = P.constantPoint (b σ) * wideMap P.i (Lie.affineMap P.I t (x (σ.restrictNormal E)))}

variable {b : Gal F → Geom L.group} {c d : Gal F → WidePoints P.H}
  {x y : (E ≃ₐ[F] E) → Lie.AffinePoints P.I (E ⊗[F] Adeles F)}

private theorem level_defect (hc : P.Cochain D c) (hb : ∀ σ, b σ ∈ L.centerJ q)
    (hx : ∀ σ : Gal F, c σ = P.constantPoint (b σ) *
      wideMap P.i (Lie.affineMap P.I t (x (σ.restrictNormal E)))) (σ τ : Gal F) :
    wideMap P.i (Lie.affineMap P.I t (x (σ.restrictNormal E) *
      conjugate F E (Adeles F) P.I (σ.restrictNormal E) (x (τ.restrictNormal E)) *
      (x (σ.restrictNormal E * τ.restrictNormal E))⁻¹)) = remainder P D b σ τ := by
  have he : (σ * τ).restrictNormal E = σ.restrictNormal E * τ.restrictNormal E :=
    map_mul (AlgEquiv.restrictNormalHom E) σ τ
  let m : Gal F → WidePoints P.I := fun s => Lie.affineMap P.I t (x (s.restrictNormal E))
  have hm : ∀ s, c s = P.constantPoint (b s) * wideMap P.i (m s) := hx
  have hd := strip_defect (P := P) (D := D) (c := c) (b := b) (m := m) hc hb hm σ τ
  rw [← hd]
  apply congrArg (wideMap P.i)
  rw [← he, map_mul, map_mul, map_inv, Elliptic.affineMap_levelMap_conjugate]
  rfl

private theorem level_change (hb : ∀ σ, b σ ∈ L.centerJ q)
    (hx : ∀ σ : Gal F, c σ = P.constantPoint (b σ) *
      wideMap P.i (Lie.affineMap P.I t (x (σ.restrictNormal E))))
    (hy : ∀ σ : Gal F, d σ = P.constantPoint (b σ) *
      wideMap P.i (Lie.affineMap P.I t (y (σ.restrictNormal E))))
    (z : Lie.AffinePoints P.I (A))
    (hz : ∀ s, y s = z * x s * (conjugate F E (Adeles F) P.I s z)⁻¹) :
    P.cochainClass c = P.cochainClass d := by
  let i := Lie.affineMap P.I t z
  apply class_eq (i := wideMap P.i i) ⟨i, rfl⟩
  intro σ
  have h := commute_stable (P := P) ((enlargementCentre P).2.2 _ (hb σ)) i
  have he : Lie.affineMap P.I t (y (σ.restrictNormal E)) =
      i * Lie.affineMap P.I t (x (σ.restrictNormal E)) * (action P.I σ i)⁻¹ := by
    rw [hz, map_mul, map_mul, map_inv, Elliptic.affineMap_levelMap_conjugate]
    rfl
  rw [hy, hx, he, map_mul, map_mul, map_inv, action_wideMap,
    ← mul_assoc, ← mul_assoc, h.eq, mul_assoc (wideMap P.i i) (P.constantPoint (b σ))]

/-- Two finite-level points with the same centralizing image coincide, and
the common point is central even after scalar extension. -/
private theorem compare_level {v w : Lie.AffinePoints P.I (A)} {r : WidePoints P.H}
    (hv : wideMap P.i (Lie.affineMap P.I t v) = r)
    (hw : wideMap P.i (Lie.affineMap P.I t w) = r)
    (hr : r ∈ centralizerPoints P) {S : Type u} [CommRing S] [Algebra F S]
    (p : (A) →ₐ[F] S) (z : Lie.AffinePoints P.I S) :
    Lie.affineMap P.I p v * z = z * Lie.affineMap P.I p w := by
  have := P.connected.isAffineHom
  have : IsAffine P.I.X.left := isAffine_of_isAffineHom P.I.X.hom
  have ht : Function.Injective t := Elliptic.levelMap_injective E.1
  have he : v = w := by
    apply CocharacterDatum.affineMap_injective (G := P.I) t ht
    apply TransporterConcrete.wideMap_injective P.closedI
    exact hv.trans hw.symm
  rw [he]
  refine (descend_commute (G := P.I) t ht w ?_ p z).eq
  apply center_of_image (P := P)
  rwa [hw]

/-- On each slice the defects agree even after arbitrary scalar extension,
and the finite-level action suffices to identify the full classes. -/
private theorem countable_slice (h : FiniteCountStatement.{u})
    (P : Enlargement M R) (D : TwistedInnerForm θ L) (hb : ∀ σ, b σ ∈ L.centerJ q) :
    (P.cochainClass '' slice E P D b).Countable := by
  let C := slice E P D b
  choose m hm using fun c : C => c.property.2
  let f := fun c : C => P.cochainClass c.val
  suffices hcount : (Set.range f).Countable by
    apply hcount.mono
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩
  apply h (K := E) P.I P.connected m f
  · intro i j s r S _ _ p z
    obtain ⟨σ, rfl⟩ : ∃ σ : Gal F, σ.restrictNormal E = s :=
      ⟨s.liftNormal Ω, s.restrict_liftNormal Ω⟩
    obtain ⟨τ, rfl⟩ : ∃ τ : Gal F, τ.restrictNormal E = r :=
      ⟨r.liftNormal Ω, r.restrict_liftNormal Ω⟩
    have hd (k : C) := level_defect E (P := P) (D := D) (x := m k)
      k.property.1 hb (hm k) σ τ
    exact compare_level E (P := P) (hd j) (hd i) (remainder_mem P D hb σ τ) p z
  · rintro i j ⟨z, hz⟩
    exact level_change E (P := P) (x := m i) (y := m j) hb (hm i) (hm j) z hz

end Level

/-- Count all special cochain classes by their geometric central cochain and
a finite Galois level for the remaining stabilizer cochain. -/
theorem of_finiteCount : FiniteCountStatement.{u} → SpecialDiscrepancyCountStatement.{u} := by
  intro h F _ _ G _ θ L D q M R P _
  have := L.quasiSplit.isConnectedReductive.isAffineHom
  have := L.quasiSplit.isConnectedReductive.smooth
  have : Countable (Geom L.group) := Endoscopy.Rigid.Global.countable_geometricPoints L.group
  have := WeilTower.countable_levels F (AlgebraicClosure F)
  let B := {b : Gal F → Geom L.group | IsLocallyConstant b ∧ D.Descent q b ∧
    ∀ σ, b σ ∈ L.centerJ q}
  have hB : B.Countable := (countable_functions (F := F) (Geom L.group)).mono fun _ hb => hb.1
  have hall : (⋃ b ∈ B, ⋃ E : FiniteGaloisIntermediateField F (AlgebraicClosure F),
      P.cochainClass '' slice E P D b).Countable :=
    hB.biUnion fun b hb => Set.countable_iUnion fun E => countable_slice E h P D hb.2.2
  apply hall.mono
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨b, hb, hdes, hJ, hmem⟩ := hc.2.2
  choose m hm using fun σ => MonoidHom.mem_range.mp (hmem σ)
  have hl : IsLocallyConstant m := by
    refine IsLocallyConstant.desc m (wideMap P.i) ?_ (TransporterConcrete.wideMap_injective P.closedI)
    have he : (wideMap P.i) ∘ m = fun σ => (P.constantPoint (b σ))⁻¹ * c σ := funext hm
    rw [he]
    exact (hb.comp P.constantPoint).inv.mul hc.1
  have := P.connected.isAffineHom
  have := P.connected.smooth
  have : IsAffine P.I.X.left := isAffine_of_isAffineHom P.I.X.hom
  obtain ⟨E, x, hx⟩ := factor_cochain (G := P.I) (A := Adeles F) m hl
  refine Set.mem_iUnion₂.mpr ⟨b, ⟨hb, hdes, hJ⟩, Set.mem_iUnion.mpr ⟨E, c, ⟨hc, x, ?_⟩, rfl⟩⟩
  intro σ
  rw [hx, hm, mul_inv_cancel_left]

end Langlands.Stabilization.TwistedElliptic.DiscrepancyCount
