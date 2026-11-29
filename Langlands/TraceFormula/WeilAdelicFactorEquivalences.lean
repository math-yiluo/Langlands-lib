import Langlands.TraceFormula.BaseChangeSmoothingGlobalization
import Langlands.Global.AdelicOpenIwasawaCompact

/-! # Infinite and finite group factors of the actual adelic Weil equivalence -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsDedekindDomain NumberField
open Langlands.Global hiding InfinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000

private theorem atFinitePlace_of_finite_eq {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {x y : AdelicGroupPoints F G} (h : finite F G x = finite F G y)
    (v : Langlands.Global.FinitePlace F) :
    atPlace F G (.inr v) x = atPlace F G (.inr v) y := by
  apply G.affinePointEvaluation_injective
  funext a
  change G.affinePointEvaluation _ (atFinitePlace F G v x) a =
    G.affinePointEvaluation _ (atFinitePlace F G v y) a
  have he (z : AdelicGroupPoints F G) :
      G.affinePointEvaluation (CommAlgCat.of F (FiniteAdeleRing (𝓞 F) F))
        (finite F G z) a =
      (G.affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) z a).2 := by
    change G.affinePointEvaluation _
      (G.affinePointMap (CommAlgCat.ofHom
        (AlgHom.snd F (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))) z) a = _
    rw [G.affinePointEvaluation_map]
    rfl
  rw [atFinitePlace_evaluation, atFinitePlace_evaluation, ← he, ← he, h]

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ)
  [IsAffine (cyclicWeilGroup K L (r + 1)).X.left]

set_option hygiene false in
local notation "n" => (r + 1)
set_option hygiene false in
local notation "W" => cyclicWeilGroup K L n
set_option hygiene false in
local notation "E" => cyclicWeilAdelicHomeomorph K L r
set_option hygiene false in
local notation "A∞" => InfiniteAdelicGroupPoints K W
set_option hygiene false in
local notation "Af" => FiniteAdelicGroupPoints K W
set_option hygiene false in
local notation "GL∞" => InfiniteAdelicGL L n
set_option hygiene false in
local notation "GLf" => FiniteAdelicGL L n

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme

private theorem finite_cyclicWeilAdelicHomeomorph_ofInfinite (a : A∞) :
    AdelicGL.finite L n (E (ofInfinite K W a)) = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply FiniteAdeleRing.ext
  intro w
  let v := w.under (𝓞 K)
  let q : FinitePlacesAbove L v := ⟨w, inferInstance⟩
  have hfin : finite K W (ofInfinite K W a) = finite K W 1 :=
    (finite_ofInfinite K W a).trans (map_one (finite K W)).symm
  have hloc : atPlace K W (.inr v) (ofInfinite K W a) = 1 := by
    rw [atFinitePlace_of_finite_eq hfin v, map_one]
  have hw : FiniteAdelicGL.localProjection L n w (AdelicGL.finite L n (E (ofInfinite K W a))) = 1 := by
    rw [cyclicWeilAdelicHomeomorph_apply, cyclicWeilAdelicMap_finiteProjection K L n v q,
      hloc, map_one, map_one]
  have hw' := congrArg (fun g : FiniteLocalGL L n w => g i j) hw
  calc
    _ = (1 : FiniteLocalGL L n w) i j := hw'
    _ = _ := by rw [← map_one (FiniteAdelicGL.localProjection L n w)]; rfl

private theorem infinite_cyclicWeilAdelicHomeomorph_ofFinite (b : Af) :
    AdelicGL.infinite L n (E (ofFinite K W b)) = 1 := by
  apply (infiniteAdelicGLCoordinates L n).injective
  funext w
  let v := w.comap (algebraMap K L)
  let q : InfinitePlacesAbove L v := ⟨w, ⟨rfl⟩⟩
  have hloc : atPlace K W (.inl v) (ofFinite K W b) = 1 := by
    change atInfinitePlace K W v (ofFinite K W b) = _
    rw [atInfinitePlace_eq_atPlace_infinite, infinite_ofFinite, map_one]
  change Matrix.GeneralLinearGroup.map (adeleProjection L (.inl w)).toRingHom
    (E (ofFinite K W b)) = _
  rw [cyclicWeilAdelicHomeomorph_apply, cyclicWeilAdelicMap_infiniteProjection K L n v q,
    hloc, map_one, map_one, map_one]
  rfl

private def upperInfinite : A∞ →ₜ* GL∞ :=
  (AdelicGL.infinite L n).comp
    ((ContinuousMonoidHom.toContinuousMonoidHom (E)).comp (ofInfinite K W))

private def upperFinite : Af →ₜ* GLf :=
  (AdelicGL.finite L n).comp
    ((ContinuousMonoidHom.toContinuousMonoidHom (E)).comp (ofFinite K W))

omit [NumberField L] in
private theorem ofInfinite_mul_ofFinite (a : A∞) (b : Af) :
    ofInfinite K W a * ofFinite K W b = pair K W a b := by
  rw [ofInfinite_eq_pair, ofFinite_eq_pair, pair_mul, mul_one, one_mul]

private theorem upperInfinite_proj (g : AdelicGroupPoints K W) :
    upperInfinite K L r (infinite K W g) = AdelicGL.infinite L n (E g) := by
  have hg := (ofInfinite_mul_ofFinite K L r (infinite K W g) (finite K W g)).trans (pair_projections K W g)
  conv_rhs => rw [← hg]
  rw [map_mul E, map_mul (AdelicGL.infinite L n),
    infinite_cyclicWeilAdelicHomeomorph_ofFinite, mul_one]
  rfl

private theorem upperFinite_proj (g : AdelicGroupPoints K W) :
    upperFinite K L r (finite K W g) = AdelicGL.finite L n (E g) := by
  have hg := (ofInfinite_mul_ofFinite K L r (infinite K W g) (finite K W g)).trans (pair_projections K W g)
  conv_rhs => rw [← hg]
  rw [map_mul E, map_mul (AdelicGL.finite L n),
    finite_cyclicWeilAdelicHomeomorph_ofInfinite, one_mul]
  rfl

private theorem upperInfinite_inclusion (a : A∞) :
    E (ofInfinite K W a) = AdelicGL.ofInfinite L n (upperInfinite K L r a) := by
  apply (AdelicGL.split L n).injective
  change (AdelicGL.infinite L n _, AdelicGL.finite L n _) =
    (AdelicGL.infinite L n _, AdelicGL.finite L n _)
  simp only [AdelicGL.infinite_ofInfinite, AdelicGL.finite_ofInfinite,
    finite_cyclicWeilAdelicHomeomorph_ofInfinite]
  rfl

private theorem upperFinite_inclusion (b : Af) :
    E (ofFinite K W b) = AdelicGL.ofFinite L n (upperFinite K L r b) := by
  apply (AdelicGL.split L n).injective
  change (AdelicGL.infinite L n _, AdelicGL.finite L n _) =
    (AdelicGL.infinite L n _, AdelicGL.finite L n _)
  simp only [AdelicGL.infinite_ofFinite, AdelicGL.finite_ofFinite,
    infinite_cyclicWeilAdelicHomeomorph_ofFinite]
  rfl

/-- The infinite factor of the adelic Weil equivalence in actual upper matrix coordinates. -/
def cyclicWeilInfiniteHomeomorph : A∞ ≃ₜ* GL∞ where
  toFun := upperInfinite K L r
  invFun x := infinite K W ((E).symm (AdelicGL.ofInfinite L n x))
  left_inv x := by
    change infinite K W ((E).symm (AdelicGL.ofInfinite L n (upperInfinite K L r x))) = x
    rw [← upperInfinite_inclusion, (E).symm_apply_apply, infinite_ofInfinite]
  right_inv y := by
    change upperInfinite K L r (infinite K W ((E).symm (AdelicGL.ofInfinite L n y))) = y
    rw [upperInfinite_proj, (E).apply_symm_apply, AdelicGL.infinite_ofInfinite]
  map_mul' := map_mul (upperInfinite K L r)
  continuous_toFun := (upperInfinite K L r).continuous
  continuous_invFun := (infinite K W).continuous.comp ((E).symm.continuous.comp
    (AdelicGL.ofInfinite L n).continuous)

/-- The finite factor of the adelic Weil equivalence in actual upper matrix coordinates. -/
def cyclicWeilFiniteHomeomorph : Af ≃ₜ* GLf where
  toFun := upperFinite K L r
  invFun x := finite K W ((E).symm (AdelicGL.ofFinite L n x))
  left_inv x := by
    change finite K W ((E).symm (AdelicGL.ofFinite L n (upperFinite K L r x))) = x
    rw [← upperFinite_inclusion, (E).symm_apply_apply, finite_ofFinite]
  right_inv y := by
    change upperFinite K L r (finite K W ((E).symm (AdelicGL.ofFinite L n y))) = y
    rw [upperFinite_proj, (E).apply_symm_apply, AdelicGL.finite_ofFinite]
  map_mul' := map_mul (upperFinite K L r)
  continuous_toFun := (upperFinite K L r).continuous
  continuous_invFun := (finite K W).continuous.comp ((E).symm.continuous.comp
    (AdelicGL.ofFinite L n).continuous)

@[simp] theorem cyclicWeilAdelicHomeomorph_ofInfinite (a : A∞) :
    E (ofInfinite K W a) = AdelicGL.ofInfinite L n (cyclicWeilInfiniteHomeomorph K L r a) :=
  upperInfinite_inclusion K L r a

@[simp] theorem cyclicWeilAdelicHomeomorph_ofFinite (b : Af) :
    E (ofFinite K W b) = AdelicGL.ofFinite L n (cyclicWeilFiniteHomeomorph K L r b) :=
  upperFinite_inclusion K L r b

/-- The adelic Weil equivalence splits in the original infinite and finite factors. -/
def WeilAdelicFactorEquivalencesStatement : Prop :=
  ∀ g : AdelicGroupPoints K W,
    AdelicGL.split L n (E g) =
      (cyclicWeilInfiniteHomeomorph K L r (infinite K W g),
        cyclicWeilFiniteHomeomorph K L r (finite K W g))

theorem weilAdelicFactorEquivalences : WeilAdelicFactorEquivalencesStatement K L r := by
  intro g
  exact Prod.ext (upperInfinite_proj K L r g).symm (upperFinite_proj K L r g).symm

end Langlands.TraceFormula
