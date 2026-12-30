import Langlands.Stabilization.TwistedElliptic.InnerDescent
import Langlands.Global.AdelicCoverTorusProductNhdsProof
import Langlands.Stabilization.TwistedElliptic.CriterionGalois
import Langlands.Stabilization.TwistedElliptic.GeomAdelicDescent
import Langlands.AlgebraicGeometry.PointTopology.AffineSchemeMapProofs
import Langlands.GroupScheme.BaseChangeReflection
import Langlands.AlgebraicGeometry.GeometricallyConnectedDescent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # Adelic lifting with control of an auxiliary coordinate -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing Topology

universe u

namespace Langlands.Stabilization.TwistedElliptic.InnerDescent

open GroupScheme Global Adelic Langlands.AlgebraicGeometry.PointTopology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {F : Type u} [Field F] [NumberField F]

local notation "S" => Spec (CommRingCat.of F)
local notation "baseMap" => toAlgebraicClosure F

abbrev closureSpec (F : Type u) [Field F] :=
  (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (AlgebraicClosure F)))

abbrev galMap (σ : Gal F) : closureSpec F ⟶ closureSpec F :=
  (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom σ.toAlgHom).op

abbrev geometric (F : Type u) [Field F] [NumberField F] : geomAdelicSpec F ⟶ closureSpec F :=
  (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom
    (Algebra.TensorProduct.includeLeft : AlgebraicClosure F →ₐ[F] GeomAdeles F)).op

variable {G T : GroupScheme (Spec (CommRingCat.of F))}

/-- Pass between the evaluation topology on affine schemes and the one on
groups, and apply adelic openness to the inverse image of a neighborhood. -/
theorem image_nhds [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine T.X.left]
    {Y : Over S} [IsAffine Y.left] (f : Y ⟶ G.X) (t : Y ⟶ T.X)
    [Smooth f.left] [Surjective f.left] [GeometricallyConnected f.left]
    (y : adelicSpec F ⟶ Y) (hf : y ≫ f = 1) (ht : y ≫ t = 1)
    (W : Set (AdelicGroupPoints F T)) (hW : W ∈ 𝓝 1) :
    {g : AdelicGroupPoints F G | ∃ z : adelicSpec F ⟶ Y, z ≫ f = g ∧ z ≫ t ∈ W} ∈ 𝓝 1 := by
  have : IsAffineHom Y.hom := isAffineHom_of_isAffine _
  have : IsAffineHom G.X.hom := isAffineHom_of_isAffine _
  have : LocallyOfFiniteType Y.hom := by rw [← Over.w f]; infer_instance
  obtain ⟨U, X, hX, hXc, ⟨e⟩⟩ := numberFieldSpreadExistence F ∅ Y
  obtain ⟨V, Z, hZ, hZc, ⟨d⟩⟩ := numberFieldSpreadExistence F ∅ G.X
  have hop := adelicSpreadSmoothOpen.2 F U.val V.val X Z Y G.X e d f
  rw [numberFieldSpreadAffineTopology F U.val X Y e,
    numberFieldSpreadAffineTopology F V.val Z G.X d] at hop
  let A := CommAlgCat.of F 𝔸[F]
  let φ : RingPoint F Y 𝔸[F] → AdelicGroupPoints F G := fun z => z ≫ f
  let ψ : RingPoint F Y 𝔸[F] → AdelicGroupPoints F T := fun z => z ≫ t
  have ho : IsOpenMap φ := by
    have he : (fun z : RingPoint F Y 𝔸[F] =>
        (G.affinePointsRingPointHomeomorph A).symm (z ≫ f)) = φ :=
      funext fun z => G.affinePointsRingPointHomeomorph_symm_apply A (z ≫ f)
    rw [← he]
    exact (G.affinePointsRingPointHomeomorph A).symm.isOpenMap.comp hop
  have hc : Continuous ψ := by
    have he : (fun z : RingPoint F Y 𝔸[F] =>
        (T.affinePointsRingPointHomeomorph A).symm (z ≫ t)) = ψ :=
      funext fun z => T.affinePointsRingPointHomeomorph_symm_apply A (z ≫ t)
    rw [← he]
    exact (T.affinePointsRingPointHomeomorph A).symm.continuous.comp
      (continuous_affineSchemePointMap F 𝔸[F] t)
  let y' : RingPoint F Y 𝔸[F] := y
  have hm : ψ ⁻¹' W ∈ 𝓝 y' := hc.continuousAt.preimage_mem_nhds
    (by rw [show ψ y' = 1 from ht]; exact hW)
  have him := ho.image_mem_nhds hm
  rw [show φ y' = 1 from hf] at him
  apply Filter.mem_of_superset him
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, rfl, hz⟩

omit [NumberField F] in
/-- Transfer the three geometric conditions from a scalar extension. -/
theorem geometric_properties {P Y : Scheme.{u}} {p : P ⟶ (closureSpec F).left}
    {q : P ⟶ Y} {a : Y ⟶ S} (hpb : IsPullback p q baseMap a)
    (f : Y ⟶ G.X.left) (hf : f ≫ G.X.hom = a)
    (m : P ⟶ pullback G.X.hom baseMap)
    (hm : m ≫ pullback.snd _ _ = p) (hm' : m ≫ pullback.fst _ _ = q ≫ f)
    (hs : Smooth m) (hu : Surjective m) (hc : GeometricallyConnected m) :
    Smooth f ∧ Surjective f ∧ GeometricallyConnected f := by
  obtain ⟨h₁, h₂, h₃⟩ := fieldExtension_fpqc F (AlgebraicClosure F)
  have hh : IsPullback (m ≫ pullback.snd _ _) q baseMap (f ≫ G.X.hom) := by
    rw [hm, hf]; exact hpb
  have h := hh.of_right hm' (IsPullback.of_hasPullback G.X.hom baseMap).flip
  have hsur : Surjective (pullback.fst G.X.hom baseMap) := by infer_instance
  have : MorphismProperty.DescendsAlong (@GeometricallyConnected : MorphismProperty Scheme.{u})
      @Surjective := GeometricallyConnected.descendsAlong_surjective
  refine ⟨MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    h ⟨⟨hsur, inferInstance⟩, inferInstance⟩ hs, ?_,
    MorphismProperty.of_isPullback_of_descendsAlong
      (P := @GeometricallyConnected) (Q := @Surjective) h hsur hc⟩
  have : Surjective (q ≫ f) := by rw [← hm']; infer_instance
  exact Surjective.of_comp q f

variable {P X : Over (Spec (CommRingCat.of F))}

/-- A fixed adelic point of the descended scheme has a canonical lift to
the geometric adeles, compatible with both projections and the action. -/
theorem lift_point {Y : Over S} (p : P ⟶ closureSpec F) (q : P ⟶ Y)
    (hp : IsPullback p.left q.left baseMap Y.hom)
    (α : Gal F → (P ⟶ P)) (hc : ∀ σ, α σ ≫ p = p ≫ galMap σ) (hq : ∀ σ, α σ ≫ q = q)
    (y : adelicSpec F ⟶ Y) :
    ∃ z : geomAdelicSpec F ⟶ P, z ≫ p = geometric F ∧ z ≫ q = AdelicPair.scalarExtension F ≫ y ∧
      ∀ σ, Adelic.sigmaSpec σ ≫ z = z ≫ α σ := by
  let a := AdelicPair.scalarExtension F ≫ y
  have hw : (geometric F).left ≫ baseMap = a.left ≫ Y.hom :=
    (Over.w (geometric F)).trans (Over.w a).symm
  let l := hp.lift _ _ hw
  have hl : l ≫ p.left = (geometric F).left := hp.lift_fst _ _ _
  let z : geomAdelicSpec F ⟶ P := Over.homMk l (by
    rw [← Over.w p, ← Category.assoc, hl, Over.w])
  have hzp : z ≫ p = geometric F := Over.OverMorphism.ext hl
  have hzq : z ≫ q = a := Over.OverMorphism.ext (hp.lift_snd _ _ _)
  refine ⟨z, hzp, hzq, fun σ => ?_⟩
  apply Over.OverMorphism.ext
  apply hp.hom_ext
  · have he : (Adelic.sigmaSpec σ ≫ z) ≫ p = (z ≫ α σ) ≫ p := by
      rw [Category.assoc, hzp, Category.assoc, hc, ← Category.assoc z, hzp]
      exact Over.OverMorphism.ext (TwistedInnerForm.specSigma_structure σ)
    exact congrArg (fun e => e.left) he
  · have he : (Adelic.sigmaSpec σ ≫ z) ≫ q = (z ≫ α σ) ≫ q := by
      rw [Category.assoc, hzq, Category.assoc, hq, hzq]
      unfold a
      rw [← Category.assoc, sigmaSpec_scalar]
    exact congrArg (fun e => e.left) he

/-- Descend a smooth surjection with geometrically connected fibers and
an invariant auxiliary map. Lift points near the identity while constraining
the auxiliary coordinate to a prescribed neighborhood. -/
theorem lift_near_one [IsAffine X.left] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine T.X.left] (p : P ⟶ closureSpec F) (x : P ⟶ X)
    (hp : IsPullback p.left x.left baseMap X.hom)
    (α : Gal F → (P ⟶ P)) (h₁ : α 1 = 𝟙 P) (hm : ∀ σ τ, α (σ * τ) = α σ ≫ α τ)
    (hc : ∀ σ, α σ ≫ p = p ≫ galMap σ) (hl : IsLocallyConstant (fun σ => α σ ≫ x))
    (f : P ⟶ G.X) (t : P ⟶ T.X) (hf : ∀ σ, α σ ≫ f = f) (ht : ∀ σ, α σ ≫ t = t)
    (e : closureSpec F ⟶ P) (he : ∀ σ, e ≫ α σ = galMap σ ≫ e)
    (hef : e ≫ f = 1) (het : e ≫ t = 1)
    (m : P.left ⟶ pullback G.X.hom baseMap) (hmp : m ≫ pullback.snd _ _ = p.left)
    (hmf : m ≫ pullback.fst _ _ = f.left)
    (hs : Smooth m) (hu : Surjective m) (hconn : GeometricallyConnected m)
    (W : Set (AdelicGroupPoints F T)) (hW : W ∈ 𝓝 1) :
    {g : AdelicGroupPoints F G | ∃ s ∈ W, ∃ z : geomAdelicSpec F ⟶ P,
      z ≫ p = geometric F ∧ z ≫ f = extend G g ∧ z ≫ t = extend T s ∧
        ∀ σ, Adelic.sigmaSpec σ ≫ z = z ≫ α σ} ∈ 𝓝 1 := by
  have : IsAffine (closureSpec F).left := inferInstanceAs (IsAffine (Spec _))
  have : IsAffine P.left := IsAffine.of_isPullback hp
  obtain ⟨Y, hY, a, q, hq, hi, hd⟩ := descend (F := F) (K := AlgebraicClosure F) hp
    (fun σ => (α σ).left) (congrArg (fun e => e.left) h₁)
    (fun σ τ => congrArg (fun e => e.left) (hm σ τ))
    (fun σ => congrArg (fun e => e.left) (hc σ)) (hl.comp (fun e => e.left))
  obtain ⟨hfc, hfl, _⟩ := fieldExtension_fpqc F (AlgebraicClosure F)
  have : Surjective q := MorphismProperty.of_isPullback (P := @Surjective) hq hfc
  have : Flat q := MorphismProperty.of_isPullback (P := @Flat) hq hfl
  have : Epi q := Flat.epi_of_flat_of_surjective q
  have hbase : Epi baseMap := Flat.epi_of_flat_of_surjective baseMap
  have hqa : q ≫ a = P.hom := hq.w.symm.trans (Over.w p)
  let Q : P ⟶ Over.mk a := Over.homMk q hqa
  obtain ⟨f', hf'⟩ := hd G.X.left f.left (fun σ => congrArg (fun e => e.left) (hf σ))
  obtain ⟨t', ht'⟩ := hd T.X.left t.left (fun σ => congrArg (fun e => e.left) (ht σ))
  have hwf : f' ≫ G.X.hom = a := (cancel_epi q).mp (by
    rw [← Category.assoc, hf', Over.w f, hqa])
  have hwt : t' ≫ T.X.hom = a := (cancel_epi q).mp (by
    rw [← Category.assoc, ht', Over.w t, hqa])
  let r : Over.mk a ⟶ G.X := Over.homMk f' hwf
  let v : Over.mk a ⟶ T.X := Over.homMk t' hwt
  have hQr : Q ≫ r = f := Over.OverMorphism.ext hf'
  have hQv : Q ≫ v = t := Over.OverMorphism.ext ht'
  have hQ (σ) : α σ ≫ Q = Q := Over.OverMorphism.ext (hi σ)
  obtain ⟨u, hu'⟩ := fixed_point (F := F) (K := AlgebraicClosure F) (e.left ≫ q) (by
    intro σ
    have h : galMap σ ≫ e ≫ Q = e ≫ Q := by rw [← Category.assoc, ← he, Category.assoc, hQ]
    exact congrArg (fun d => d.left) h)
  have hwa : u ≫ a = 𝟙 _ := (cancel_epi baseMap).mp (by
    rw [← Category.assoc, hu', Category.assoc, hqa, Over.w e, Category.comp_id]; rfl)
  let U : adelicSpec F ⟶ Over.mk a := Over.homMk ((adelicSpec F).hom ≫ u) (by
    change ((adelicSpec F).hom ≫ u) ≫ a = _
    rw [Category.assoc, hwa, Category.comp_id])
  have hunit {H : GroupScheme S} (d : Over.mk a ⟶ H.X) (he' : e ≫ Q ≫ d = 1) : U ≫ d = 1 := by
    let j : closureSpec F ⟶ Over.mk (𝟙 S) := Over.homMk baseMap (Category.comp_id _)
    let k : Over.mk (𝟙 S) ⟶ Over.mk a := Over.homMk u hwa
    have hj : Epi j := Over.epi_of_epi_left j (hk := hbase)
    have hjk : j ≫ k = e ≫ Q := Over.OverMorphism.ext hu'
    have hk : k ≫ d = 1 := (cancel_epi j).mp (by
      rw [← Category.assoc, hjk, Category.assoc, he', MonObj.comp_one])
    let i : adelicSpec F ⟶ Over.mk (𝟙 S) := Over.homMk (adelicSpec F).hom (Category.comp_id _)
    change (i ≫ k) ≫ d = 1
    rw [Category.assoc, hk, MonObj.comp_one]
  obtain ⟨hr₁, hr₂, hr₃⟩ := geometric_properties (G := G) hq f' hwf m hmp
    (hmf.trans hf'.symm) hs hu hconn
  have : IsAffine (Over.mk a).left := hY
  have : Smooth r.left := hr₁
  have : Surjective r.left := hr₂
  have : GeometricallyConnected r.left := hr₃
  have hn := image_nhds (G := G) (T := T) r v U (hunit (H := G) r (by rw [hQr, hef]))
    (hunit (H := T) v (by rw [hQv, het])) W hW
  apply Filter.mem_of_superset hn
  rintro _ ⟨y, rfl, hy⟩
  obtain ⟨z, hz, hzy, hα⟩ := lift_point p Q hq α hc hQ y
  refine ⟨y ≫ v, hy, z, hz, ?_, ?_, hα⟩
  · rw [← hQr, ← Category.assoc, hzy, Category.assoc]; rfl
  · rw [← hQv, ← Category.assoc, hzy, Category.assoc]; rfl

end Langlands.Stabilization.TwistedElliptic.InnerDescent
