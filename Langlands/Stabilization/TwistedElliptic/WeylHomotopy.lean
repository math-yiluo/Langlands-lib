import Langlands.Stabilization.TwistedElliptic.EndoscopicTransportReduction
import Langlands.Stabilization.TwistedElliptic.FixedTateGeometry
import Langlands.Stabilization.TwistedElliptic.FixedTorusGenerationProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicCorrectionProof

/-! # Homotopy of a split Weyl displacement -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.WeylHomotopy

open GroupScheme GaloisH1 GeometricRoot Adelic TorusResolution FixedTate

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {S U : CommGroupScheme (Spec (CommRingCat.of F))}

abbrev arrow (f : overClosure S.toGrp ⟶ overClosure U.toGrp) : geometric S ⟶ geometric U :=
  Additive.ofMul f

omit [NumberField F] in
theorem at_iso (f : overClosure S.toGrp ≅ overClosure U.toGrp) (x : Geom S.toGrp) :
    atGeom (CommGroupScheme.groupHom (arrow f.hom : geometric S ⟶ geometric U)) x =
      geomIso f x := rfl

variable {I : PreIndex L} {w : I.TorusMap I} (l : I.Lift I w)

local notation "R" => geomTorusMap I.T.R.r
local notation "V" => geomTorusMap I.T.R.v
local notation "J" => geomTorusMap I.T.j
local notation "P" => step I
local notation "T" => geometric I.T.R.T
local notation "B" => geometric I.T.R.Tsc
local notation "A" => geometric I.P.A
local notation "C" => geometric I.T.R.V

theorem cancel_r (hS : IsTorus S.toGrp) {f g : geometric S ⟶ B}
    (h : f ≫ R = g ≫ R) : f = g :=
  WeylCorrection.cancel_cover I.T hS h

theorem cancel_pre (hS : IsTorus S.toGrp) {f g : geometric S ⟶ A}
    (h : f ≫ P = g ≫ P) : f = g := by
  apply (split hS).hom_ext_of_cocharacters_over_field
  intro x
  apply step_injective I
  change (_ ≫ _) ≫ _ = (_ ≫ _) ≫ _
  rw [Category.assoc, Category.assoc, h]

theorem cancel_v (hI : I.Good) (hS : IsTorus S.toGrp) {f g : C ⟶ geometric S}
    (h : V ≫ f = V ≫ g) : f = g := by
  apply WeylPoints.hom_ext_atGeom (split I.T.R.torusV) (split hS)
  intro z
  obtain ⟨x,hx⟩ := (hI.2.1.2.2.2.1 (AlgebraicClosure F)).1 z
  change onPoints I.T.R.v x = z at hx
  rw [← hx, ← at_base, ← at_comp, ← at_comp, h]

theorem fixed_zero : J ≫ R ≫ V = 0 := by
  apply WeylPoints.hom_ext_atGeom (split I.T.torusUsc) (split I.T.R.torusV)
  intro x
  rw [at_comp, at_comp, at_base, at_base, at_base, fixed_point, WeylCorrection.at_zero]

theorem pre_zero : P ≫ R ≫ V = 0 := by
  unfold step
  rw [EndoscopicTorus.geomTorusMap_comp, Category.assoc, fixed_zero, Limits.comp_zero]

/-- A splitting on the full maximal torus gives a homotopy in all three degrees. -/
theorem chain (hI : I.Good) (H : T ⟶ A) (k : C ⟶ B)
    (ht : (arrow l.t.hom : T ⟶ T) - 𝟙 T = (H ≫ P + V ≫ k) ≫ R) :
    (arrow l.a.hom : A ⟶ A) = 𝟙 _ + P ≫ R ≫ H ∧
    (arrow l.b.hom : B ⟶ B) = 𝟙 _ + (R ≫ H) ≫ P + (R ≫ V) ≫ k ∧
    (arrow l.c.hom : C ⟶ C) = 𝟙 _ + k ≫ R ≫ V := by
  have ht' := sub_eq_iff_eq_add'.mp ht
  have hb : (arrow l.b.hom : B ⟶ B) = 𝟙 _ + (R ≫ H) ≫ P + (R ≫ V) ≫ k := by
    apply cancel_r I.T.R.maxTsc.1
    calc
      _ = R ≫ (arrow l.t.hom : T ⟶ T) := by
        apply WeylPoints.hom_ext_atGeom (split I.T.R.maxTsc.1) (split I.T.R.maxT.1)
        intro x
        rw [at_comp, at_base, at_iso, at_comp, at_base, at_iso]
        exact l.cover x
      _ = _ := by simp only [ht', Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
        Category.id_comp, Category.comp_id, add_assoc]
  refine ⟨?_, hb, ?_⟩
  · apply cancel_pre I.P.torus
    calc
      _ = P ≫ (arrow l.b.hom : B ⟶ B) := by
        apply WeylPoints.hom_ext_atGeom (split I.P.torus) (split I.T.R.maxTsc.1)
        intro x
        unfold step
        rw [at_comp, at_base, at_iso, at_comp, at_base, at_iso]
        exact l.pre x
      _ = _ := by
        rw [hb, Preadditive.comp_add, ← Category.assoc _ (R ≫ V), pre_zero, Limits.zero_comp,
          add_zero, Preadditive.comp_add, Preadditive.add_comp, Category.comp_id, Category.id_comp]
        simp only [Category.assoc]
  · apply cancel_v hI I.T.R.torusV
    calc
      _ = (arrow l.t.hom : T ⟶ T) ≫ V := by
        apply WeylPoints.hom_ext_atGeom (split I.T.R.maxT.1) (split I.T.R.torusV)
        intro x
        rw [at_comp, at_base, at_iso, at_comp, at_base, at_iso]
        exact (l.quotient x).symm
      _ = _ := by simp only [ht', Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
        Category.id_comp, Category.comp_id, pre_zero, Limits.comp_zero, zero_add]

variable (q : l.Correction) (H : geometric I.T.R.T ⟶ geometric I.P.A)
  (k : geometric I.T.R.V ⟶ geometric I.T.R.Tsc)

/-- The two expressions for the Galois discrepancy agree before applying the isogeny. -/
theorem discrepancy
    (ht : (arrow l.t.hom : T ⟶ T) - 𝟙 T = (H ≫ P + V ≫ k) ≫ R) (σ : Gal F) :
    ((arrow (q.Z σ) : T ⟶ A) - (conjugate σ H - H)) ≫ P =
      V ≫ (conjugate σ k - k - arrow (q.V σ)) := by
  have ht' (z : I.T.Points) : geomIso l.t z = z * onPoints I.T.R.r
      (onPoints (I.P.i ≫ I.T.j) (atGeom (CommGroupScheme.groupHom H) z) *
        atGeom (CommGroupScheme.groupHom k) (onPoints I.T.R.v z)) := by
    have e := congrArg (fun f => atGeom (CommGroupScheme.groupHom f) z)
      (sub_eq_iff_eq_add'.mp ht)
    unfold step at e
    rw [at_iso, at_add, GeometricRoot.atGeom_id, at_comp, at_base, at_add, at_comp,
      at_comp, at_base, at_base] at e
    exact e
  have hd : (arrow (q.Z σ) : T ⟶ A) ≫ P + V ≫ arrow (q.V σ) =
      (conjugate σ H - H) ≫ P + V ≫ (conjugate σ k - k) := by
    apply cancel_r I.T.R.maxT.1
    apply WeylPoints.hom_ext_atGeom (split I.T.R.maxT.1) (split I.T.R.maxT.1)
    intro x
    obtain ⟨z,rfl⟩ := MulAction.surjective σ x
    unfold step
    simp only [at_comp, at_add, at_base, PreIndex.atGeom_groupHom_sub, onPoints_smul, conjugate_at]
    have e := (q.displacement σ z).symm
    rw [ht', ht', smul_mul', mul_div_mul_left_eq_div, onPoints_smul I.T.R.v,
      ← onPoints_smul I.T.R.r, ← map_div, smul_mul', ← div_mul_div_comm,
      ← onPoints_smul (I.P.i ≫ I.T.j), ← map_div] at e
    exact e
  rw [Preadditive.sub_comp, Preadditive.comp_sub]
  exact sub_eq_sub_iff_add_eq_add.mpr (hd.trans (add_comm _ _))

/-- The difference between the given and split corrections vanishes on the entire
fixed subgroup, including its components supplied by the centre. -/
theorem kills_fixed (hI : I.Good)
    (hc : ∀ z, IsCentralPoint (I.T.incl z) → atGeom (CommGroupScheme.groupHom H) z = 1)
    (ht : (arrow l.t.hom : T ⟶ T) - 𝟙 T = (H ≫ P + V ≫ k) ≫ R)
    (σ : Gal F) (z : I.T.Points) (hz : onPoints I.T.R.v z = 1) :
    atGeom (CommGroupScheme.groupHom ((arrow (q.Z σ) : T ⟶ A) -
      (conjugate σ H - H))) z = 1 := by
  let D : T ⟶ A := arrow (q.Z σ) - (conjugate σ H - H)
  have hD : J ≫ R ≫ D = 0 := by
    apply cancel_pre I.T.torusUsc
    rw [Category.assoc, Category.assoc, show D ≫ P = _ from discrepancy l q H k ht σ,
      ← Category.assoc R, ← Category.assoc J, fixed_zero, Limits.zero_comp, Limits.zero_comp]
  have hunit (x : I.T.Points) (hx : onPoints I.T.R.v x = 1) (hcx : IsCentralPoint (I.T.incl x)) :
      atGeom (CommGroupScheme.groupHom D) x = 1 := by
    have hxc : IsCentralPoint (I.T.incl (σ⁻¹ • x)) := by
      rw [I.T.incl_smul]
      exact (GroupScheme.center L.group).comp_mem
        ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (σ⁻¹).toAlgHom).op) hcx
    have e := conjugate_at σ H (σ⁻¹ • x)
    rw [smul_inv_smul, hc _ hxc, smul_one] at e
    unfold D
    rw [PreIndex.atGeom_groupHom_sub, PreIndex.atGeom_groupHom_sub, e, hc _ hcx, div_one, div_one]
    exact q.center σ x hx hcx
  have hmem := ((hI.2.1.2.2.2.1 (AlgebraicClosure F)).2 z).mp hz
  rw [I.T.toral] at hmem
  obtain ⟨a,ha⟩ := hmem
  obtain ⟨y,hy⟩ := fixedTorusGeneration I.T a
  let t := onPoints I.T.R.r (onPoints I.T.j y)
  have hct : IsCentralPoint (I.T.incl (z / t)) := by
    change onPoints I.T.i a = I.T.incl z at ha
    rw [ha, StableIndexCount.onPoints_comp, StableIndexCount.onPoints_comp] at hy
    rw [map_div, div_eq_mul_inv]
    exact hy
  have hDy : atGeom (CommGroupScheme.groupHom D) t = 1 := by
    unfold t
    have e := congrArg (fun f => atGeom (CommGroupScheme.groupHom f) y) hD
    rw [at_comp, at_comp, at_base, at_base, WeylCorrection.at_zero] at e
    exact e
  have ht1 : onPoints I.T.R.v t = 1 := fixed_point I.T y
  have e := hunit (z / t) (by rw [map_div, hz, ht1, div_one]) hct
  have hd : atGeom (CommGroupScheme.groupHom D) (z / t) =
      atGeom (CommGroupScheme.groupHom D) z / atGeom (CommGroupScheme.groupHom D) t := by
    simp only [atGeom, map_div]
  rw [hd, hDy, div_one] at e
  exact e

/-- Given the descent of the difference through the quotient, recover the two
remaining homotopies from the displacement and second correction equations. -/
theorem higher (hI : I.Good)
    (ht : (arrow l.t.hom : T ⟶ T) - 𝟙 T = (H ≫ P + V ≫ k) ≫ R)
    (K : Gal F → (C ⟶ A))
    (hK : ∀ σ, V ≫ K σ = (arrow (q.Z σ) : T ⟶ A) - (conjugate σ H - H)) :
    (∀ σ, (arrow (q.Z σ) : T ⟶ A) = conjugate σ H - H + V ≫ K σ) ∧
    (∀ σ, (arrow (q.V σ) : C ⟶ B) = conjugate σ k - k - K σ ≫ P) ∧
    ∀ σ τ, (arrow (q.W σ τ) : C ⟶ A) = K (σ * τ) - (conjugate σ (K τ) + K σ) := by
  have hv (σ : Gal F) : (arrow (q.V σ) : C ⟶ B) = conjugate σ k - k - K σ ≫ P := by
    have h : K σ ≫ P = conjugate σ k - k - arrow (q.V σ) := by
      apply cancel_v hI I.T.R.maxTsc.1
      rw [← Category.assoc, hK, discrepancy l q H k ht]
    rw [h, sub_sub_cancel]
  refine ⟨fun σ => sub_eq_iff_eq_add'.mp (hK σ).symm, hv, ?_⟩
  intro σ τ
  have hw : (arrow (q.W σ τ) : C ⟶ A) ≫ P =
      conjugate σ (arrow (q.V τ) : C ⟶ B) + arrow (q.V σ) -
        arrow (q.V (σ * τ)) := by
    apply WeylPoints.hom_ext_atGeom (split I.T.R.torusV) (split I.T.R.maxTsc.1)
    intro x
    obtain ⟨z,rfl⟩ := MulAction.surjective (σ * τ) x
    unfold step
    simp only [at_comp, at_base, PreIndex.atGeom_groupHom_sub, at_add, mul_smul, conjugate_at]
    have e := q.second σ τ z
    simp only [mul_smul] at e
    exact e
  have hg : conjugate σ (arrow (q.V τ) : C ⟶ B) =
      conjugate (σ * τ) k - conjugate σ k - conjugate σ (K τ) ≫ P := by
    rw [hv τ]
    apply WeylPoints.hom_ext_atGeom (split I.T.R.torusV) (split I.T.R.maxTsc.1)
    intro x
    obtain ⟨z,rfl⟩ := MulAction.surjective (σ * τ) x
    unfold step
    rw [PreIndex.atGeom_groupHom_sub, PreIndex.atGeom_groupHom_sub, conjugate_at (σ * τ)]
    simp only [mul_smul, conjugate_at, PreIndex.atGeom_groupHom_sub, at_comp, at_base,
      smul_div', onPoints_smul]
  apply cancel_pre I.T.R.torusV
  rw [hw, hg, hv σ, hv (σ * τ), Preadditive.sub_comp, Preadditive.add_comp]
  abel

end Langlands.Stabilization.TwistedElliptic.WeylHomotopy
