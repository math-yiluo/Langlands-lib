import Langlands.Stabilization.TwistedElliptic.AdelicPartialSection
import Langlands.Stabilization.TwistedElliptic.CriterionCrossedRealization
import Langlands.Stabilization.TwistedElliptic.SpecialTransport

/-! # Trivializing crossed cocycles outside finitely many places -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open GroupScheme GroupScheme.GaloisCocycle Global GaloisCover GeometricTransport

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F]

local notation "S" => Spec (CommRingCat.of (Adeles F))
local notation "K" => AlgebraicClosure F
local notation "bA" => Spec.algebraMap F (Adeles F)
local notation:max "U" E:max => Functor.obj (Over.pullback bA) (GaloisCocycle.cover F E)

/-- Equality on the affine tests lying over a given finite completion. -/
def AgreeAt {X Y : Over S} (v : FinitePlace F) (a b : X ⟶ Y) : Prop :=
  ∀ (Z : Over S) [IsAffine Z.left] (p : Z.left ⟶ Spec (CommRingCat.of (FiniteCompletion F v))),
    Z.hom = p ≫ Spec.map (CommRingCat.ofHom (finiteProjection F v)) →
    ∀ d : Z ⟶ X, d ≫ a = d ≫ b

/-- On an affine flat surjective cover, a cocycle under a smooth affine
connected group admits simultaneous cancellation at almost all places. -/
theorem partial_coboundary {H : GroupScheme S}
    [IsAffineHom H.X.hom] [Smooth H.X.hom] [GeometricallyConnected H.X.hom]
    {T : Over S} [IsAffine T.left] [Flat T.hom] [Surjective T.hom] (ξ : Cocycle H T) :
    ∃ f : T ⟶ H.X, ∀ᶠ v : FinitePlace F in cofinite,
      ∀ {V : Over S} (a b : V ⟶ T), AgreeAt v ((a ≫ f) * ξ.toFun a b) (b ≫ f) := by
  let X := CocycleTorsor.torsor ξ
  let : ModObj H.X X := CocycleTorsor.modObj ξ
  have hX : IsIso (ModObj.leftSMul H.X X) := CocycleTorsor.isIso_leftSMul ξ
  have : Smooth X.hom := CocycleTorsor.smooth_hom ξ
  have : IsAffine X.left := inferInstanceAs (IsAffine (CocycleTorsor.torsor ξ).left)
  have : GeometricallyConnected X.hom :=
    AlmostAllPlacesTorsorPoints.geometricallyConnected_of_isIso_leftSMul
      H X (CocycleTorsor.surjective_hom ξ) hX
  let x := CocycleTorsor.point ξ
  obtain ⟨y, hy⟩ := exists_partial_section x
  let f := torsorDiff hX x y
  have hf : f • x = y := torsorDiff_smul hX _ _
  refine ⟨f, ?_⟩
  filter_upwards [hy] with v hv
  intro V a b Z _ p hp d
  rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← ξ.naturality]
  have h : (((d ≫ a) ≫ f) * ξ.toFun (d ≫ a) (d ≫ b)) • ((d ≫ b) ≫ x) = (d ≫ a) ≫ y := by
    rw [← smul_smul, CocycleTorsor.toFun_smul_point, ← ModObj.comp_smul, hf]
  have h' : ((d ≫ b) ≫ f) • ((d ≫ b) ≫ x) = (d ≫ a) ≫ y := by
    rw [← ModObj.comp_smul, hf, hv Z p hp (d ≫ b) (d ≫ a)]
  exact (eq_torsorDiff hX h).trans (eq_torsorDiff hX h').symm

variable {G : GroupScheme (Spec (CommRingCat.of F))}

private theorem specialize_test (v : FinitePlace F) :
    (ringTestMap F ((specialize (.inr v)).restrictScalars F) ≫
      (testIso F K (Adeles F)).hom).left ≫ (U K).hom =
    (ringTestMap F (Algebra.TensorProduct.includeRight :
      (placeCompletion F (.inr v)) →ₐ[F] LocalCoefficients (.inr v))).left ≫
      Spec.map (CommRingCat.ofHom (finiteProjection F v)) := by
  rw [Over.comp_left, Category.assoc]
  change _ ≫ (pullbackSpecIso F K (Adeles F)).inv ≫ pullback.snd _ _ = _
  rw [pullbackSpecIso_inv_snd, ringTestMap_left, ringTestMap_left, ← Spec.map_comp, ← Spec.map_comp]
  congr 1

private theorem specialize_of_agree {v : FinitePlace F}
    {a b : U K ⟶ ((GroupScheme.baseChange bA).obj G).X} (h : AgreeAt v a b) :
    specializePoint G (.inr v) (points K (Adeles F) G a) =
    specializePoint G (.inr v) (points K (Adeles F) G b) := by
  let t := ringTestMap F ((specialize (.inr v)).restrictScalars F) ≫ (testIso F K (Adeles F)).hom
  let Z : Over S := Over.mk (t.left ≫ (U K).hom)
  have : IsAffine Z.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of (LocalCoefficients (.inr v)))))
  let d : Z ⟶ U K := Over.homMk t.left rfl
  have h' := congrArg (baseChangePointsEquiv bA G Z) (h Z _ (specialize_test v) d)
  rw [baseChangePointsEquiv_naturality, baseChangePointsEquiv_naturality] at h'
  simp only [specializePoint, Lie.affineMap_apply, GaloisCover.points, MulEquiv.trans_apply]
  apply Over.OverMorphism.ext
  have h'' := congrArg (fun z => z.left) h'
  simp only [Over.comp_left, Over.map_map_left, d, Over.homMk_left, t, Category.assoc] at h'' ⊢
  exact h''

private theorem partial_on_cover (hG : IsConnectedReductive G)
    (L : Type u) [Field L] [Algebra F L]
    (ξ : Cocycle ((baseChange bA).obj G) (U L)) :
    ∃ f : U L ⟶ ((baseChange bA).obj G).X, ∀ᶠ v : FinitePlace F in cofinite,
      ∀ a b : U K ⟶ U L, AgreeAt v ((a ≫ f) * ξ.toFun a b) (b ≫ f) := by
  let T := ringTest F L
  obtain ⟨hs, hf, _⟩ := fieldExtension_fpqc F L
  have : Surjective T.hom := hs
  have : Flat T.hom := hf
  have : IsAffine T.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of L)))
  have : Surjective (U L).hom := inferInstanceAs (Surjective (pullback.snd T.hom bA))
  have : Flat (U L).hom := inferInstanceAs (Flat (pullback.snd T.hom bA))
  have : IsAffine (U L).left := inferInstanceAs (IsAffine (pullback T.hom bA))
  have := hG.smooth
  have := hG.isAffineHom
  have := hG.connectedSpace
  have : GeometricallyConnected G.X.hom := G.geometricallyConnected_of_connected
  have : IsAffineHom ((baseChange bA).obj G).X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd G.X.hom bA))
  have : Smooth ((baseChange bA).obj G).X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom bA))
  have : GeometricallyConnected ((baseChange bA).obj G).X.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd G.X.hom bA))
  obtain ⟨f, hf⟩ := partial_coboundary ξ
  exact ⟨f, hf.mono fun _ hv a b => hv a b⟩

theorem finite_partial_coboundary (hG : IsConnectedReductive G)
    (L : IntermediateField F K) [FiniteDimensional F L] [IsGalois F L]
    (m : (L ≃ₐ[F] L) → Lie.AffinePoints G (L ⊗[F] Adeles F))
    (hm : ∀ σ τ, m (σ * τ) = m σ * TensorGaloisPoint.conjugate F L (Adeles F) G σ (m τ)) :
    ∃ w : WidePoints G, ∀ᶠ v : FinitePlace F in cofinite, ∀ σ : Gal F,
      specializePoint G (.inr v) (w * Lie.affineMap G (Elliptic.levelMap L) (m (σ.restrictNormal L))) =
        specializePoint G (.inr v) (action G σ w) := by
  obtain ⟨f, hf⟩ := partial_on_cover hG L (tensorCocycle (Adeles F) G m hm)
  let a := (Over.pullback bA).map (ringTestMap F L.val)
  refine ⟨GaloisCover.points K (Adeles F) G (a ≫ f), ?_⟩
  filter_upwards [hf] with v hv
  intro σ
  have ha : translate bA σ ≫ a = a ≫ translate bA (σ.restrictNormal L) := by
    change (Over.pullback bA).map (arrow F K σ) ≫ (Over.pullback bA).map (coverMap F L K) =
      (Over.pullback bA).map (coverMap F L K) ≫ (Over.pullback bA).map (arrow F L _)
    rw [← Functor.map_comp, ← Functor.map_comp, arrow_coverMap]
  have h := specialize_of_agree (hv a (translate bA σ ≫ a))
  rw [map_mul (GaloisCover.points _ _ _), Category.assoc, points_translate, ha,
    tensorCocycle_apply] at h
  exact h

/-- One geometric adelic point cancels a locally constant crossed cocycle
after specialization to almost every finite place, for all Galois elements. -/
theorem crossed_partial_coboundary (hG : IsConnectedReductive G) (m : Gal F → WidePoints G)
    (hm : IsLocallyConstant m) (hc : ∀ σ τ, m (σ * τ) = m σ * action G σ (m τ)) :
    ∃ w : WidePoints G, ∀ᶠ v : FinitePlace F in cofinite, ∀ σ : Gal F,
      specializePoint G (.inr v) (w * m σ) = specializePoint G (.inr v) (action G σ w) := by
  have := hG.smooth
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨E, n, hn⟩ := factor_cochain (G := G) (A := Adeles F) m hm
  obtain ⟨w, hw⟩ := finite_partial_coboundary hG E.1 n
    (crossed_of_inflation (G := G) (A := Adeles F) m hc E.1 n hn)
  exact ⟨w, hw.mono fun _ hv σ => by rw [← hn σ]; exact hv σ⟩

end Langlands.Stabilization.TwistedElliptic.Adelic
