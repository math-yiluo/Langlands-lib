import Langlands.Stabilization.StandardModel.TwoPlaceProduct

/-! # Factorization by successive evaluation -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.StandardModel

open Global Global.HeckeData TwoPlaceForms

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {p : FinitePlace F} {q : Place F}

local notation "Y" => PlaceGroupPoints F G q

private def joint (A : TwoPlaceForms G p q) (D : HeckeData F G) (σ : Symmetries F G) :
    D.symmetric σ →ₗ[ℂ] ℂ :=
  A.rest.comp ((contract A.here fun y (z : (awayKernel F G {.inr p, q})) => (y,z)).comp
    ((contract A.aux fun x (u : Y × ↥(awayKernel F G {.inr p, q})) =>
      ofPlace F G (.inr p) x * (ofPlace F G q u.1 * u.2.val)).comp (D.symmetric σ).subtype))

private theorem apply_product {i : Place F} (D : HeckeData F G) (σ : Symmetries F G)
    (h : D.Splits σ i) (f : D.localTests σ i) (g : D.awayTests σ i)
    (x : PlaceGroupPoints F G i) (a : AdelicGroupPoints F G) (ha : atPlace F G i a = 1) :
    (D.prodAt σ i h f g).val (ofPlace F G i x * a) = f.val x * g.val (awayPart i a) := by
  unfold prodAt multiplyAt
  simp only [map_mul, atPlace_ofPlace_same, ha, mul_one]
  refine congrArg (fun z => f.val x * g.val z) ?_
  apply Subtype.ext
  simp only [awayPart, map_mul, atPlace_ofPlace_same, ha, mul_one, inv_mul_cancel_left,
    map_one, inv_one, one_mul]

private theorem first_product (D : HeckeData F G) (σ : Symmetries F G)
    (hne : (.inr p : Place F) ≠ q) (h : D.Splits σ (.inr p)) (A : TwoPlaceForms G p q)
    (f : D.localTests σ (.inr p)) (g : D.awayTests σ (.inr p)) :
    joint A D σ (D.prodAt σ (.inr p) h f g) = A.atAux D σ f * A.awayAux D σ g := by
  let b (z : (awayKernel F G {.inr p, q})) (y : Y) := g.val (awayPart (.inr p) (ofPlace F G q y * z.val))
  change A.rest (fun z : (awayKernel F G {.inr p, q}) => A.here fun y => A.aux fun x =>
    (D.prodAt σ (.inr p) h f g).val (ofPlace F G (.inr p) x * (ofPlace F G q y * z.val))) =
    A.aux f.val • A.rest (fun z => A.here (b z))
  rw [← map_smul]
  apply congrArg A.rest
  funext z
  rw [Pi.smul_apply, ← map_smul]
  apply congrArg A.here
  funext y
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  change _ = b z y • A.aux f.val
  rw [← map_smul]
  apply congrArg A.aux
  funext x
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  apply apply_product D σ h f g x
  rw [map_mul, atPlace_ofPlace_of_ne F G _ _ hne, z.property _ (by simp), one_mul]

private theorem second_product (D : HeckeData F G) (σ : Symmetries F G)
    (hne : (.inr p : Place F) ≠ q) (h : D.Splits σ q) (A : TwoPlaceForms G p q)
    (f : D.localTests σ q) (g : D.awayTests σ q) :
    joint A D σ (D.prodAt σ q h f g) = A.atPlaceForm D σ f * A.away D σ g := by
  let b (z : (awayKernel F G {.inr p, q})) (x : PlaceGroupPoints F G (.inr p)) :=
    g.val (awayPart q (ofPlace F G (.inr p) x * z.val))
  change A.rest (fun z : (awayKernel F G {.inr p, q}) => A.here fun y => A.aux fun x =>
    (D.prodAt σ q h f g).val (ofPlace F G (.inr p) x * (ofPlace F G q y * z.val))) =
    A.here f.val • A.rest (fun z => A.aux (b z))
  rw [← map_smul]
  apply congrArg A.rest
  funext z
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  change _ = A.aux (b z) • A.here f.val
  rw [← map_smul]
  apply congrArg A.here
  funext y
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  change _ = f.val y • A.aux (b z)
  rw [← map_smul]
  apply congrArg A.aux
  funext x
  rw [← mul_assoc, (ofPlace_commute F G _ _ hne x y).eq, mul_assoc]
  apply apply_product D σ h f g y
  rw [map_mul, atPlace_ofPlace_of_ne F G _ _ hne.symm, z.property _ (by simp), one_mul]

theorem twoPlaceProduct : TwoPlaceProductStatement := by
  intro hs F _ _ G _ D σ p q hne hp hq A f g
  have e := (hs D σ p hp).2 (A.atAux D σ) (A.awayAux D σ)
  rw [e.unique e.exists.choose_spec (first_product D σ hne hp A)]
  exact second_product D σ hne hq A f g

end Langlands.Stabilization.StandardModel
