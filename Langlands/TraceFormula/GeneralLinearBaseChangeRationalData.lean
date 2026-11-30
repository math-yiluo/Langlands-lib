import Langlands.TraceFormula.GeneralLinearBaseChangeGoodPlaces
import Langlands.TraceFormula.GeneralLinearWeilAdelicTwistProof
import Langlands.TraceFormula.GeneralLinearWeilTwistedClosedOrbitProof
import Langlands.TraceFormula.AdelicRegularConjugacy
import Langlands.TraceFormula.AdelicRegularCentralizer
import Langlands.Global.AdelicNormOneDecomposition

/-!
# Rational norm pairs for cyclic base change of `GL_n`: coordinates and closed orbits

For rational norm-one points `r` of `W = Res_{L/K} GL_n` and `q` of `GL_n`, the adelic
comparisons give rational matrices `a ∈ GL_n(L)` and `Q₀ ∈ GL_n(K)` with `Φ(r) = a`,
`Φ(N r) = N(a)` and `ΦG(q) = Q₀`.  A relation `Φ(N r) y = y ΦG(q)` with `y ∈ GL_n(L)` is the
norm association `y⁻¹ N(a) y = Q₀` in `GL_n(L)`.  If `Φ(N r)` is regular elliptic at a finite
place of `L`, or `q` at a finite place of `K`, then `Q₀` is regular elliptic over `K`; the
twisted norm-one orbit of `r` and the norm-one conjugacy orbit of `q` are then closed.
Conversely a global norm `Q₀` produces a rational norm-one `r` and `y` with
`Φ(N r) y = y ΦG(q)`.  See `GeneralLinearBaseChangeRationalData.md`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.PositiveRealTorus Langlands.BaseChange Langlands.JacquetLanglands
open Langlands.TraceFormula.AdelicGroupAutomorphism

namespace Langlands.TraceFormula

set_option linter.unusedSectionVars false

local instance rationalDataIsAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance rationalDataSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "Wₙ" => weilGroup K L GLₙ

variable (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (n : ℕ)

/-- The adelic comparison `Φ : W(𝔸_K) → GL_n(𝔸_L)`. -/
abbrev weilAdelicMap (g : AdelicGroupPoints K Wₙ) : AdelicGL L n :=
  GeneralLinearGroupPoints.adelicHomeomorph L n
    (AdelicGroupPoints.map L (AffineWeil.unitBaseChange K L GLₙ)
      (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of L))
      (GroupScheme.GeneralLinear.baseChangeIso (Fin n) (Spec.algebraMap K L)).hom
      (AdelicGaloisUnit.weilAdelicEquiv K L GLₙ g))

/-- The adelic map `ΦG : GL_n(𝔸_K) → GL_n(𝔸_L)`. -/
abbrev glAdelicMap (g : AdelicGroupPoints K GLₙ) : AdelicGL L n :=
  Matrix.GeneralLinearGroup.map (AdelicFunctoriality.adeleInclusion (K := K) (L := L))
    (GeneralLinearGroupPoints.adelicHomeomorph K n g)

/-- The adelic norm `N(g) = g θ(g) ⋯ θ^{l-1}(g)`. -/
abbrev weilAdelicNorm (σ : L ≃ₐ[K] L) (l : ℕ) (g : AdelicGroupPoints K Wₙ) :
    AdelicGroupPoints K Wₙ :=
  ((List.range l).map fun k => adelicAut K (unitGaloisAut K L GLₙ σ ^ k) g).prod

set_option maxRecDepth 4000 in
/-- Rational points of `W` have rational images under `Φ`. -/
theorem exists_weilAdelicMap_eq_rational {g : AdelicGroupPoints K Wₙ}
    (hg : g ∈ rationalSubgroup K Wₙ) : ∃ a : GL (Fin n) L,
      weilAdelicMap K L n g = AdelicGL.rational L n a := by
  obtain ⟨⟨E, hE⟩, -, hRat⟩ := generalLinearWeilAdelicTwist K L n
  obtain ⟨a, ha⟩ := (hRat g).mp hg
  exact ⟨a, ha.symm⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
/-- The adelic norm of a point with rational image `a` has rational image `N(a)`. -/
theorem weilAdelicMap_norm (σ : L ≃ₐ[K] L) (l : ℕ)
    {g : AdelicGroupPoints K Wₙ} {a : GL (Fin n) L}
    (ha : weilAdelicMap K L n g = AdelicGL.rational L n a) :
    weilAdelicMap K L n (weilAdelicNorm K L n σ l g) =
      AdelicGL.rational L n (cyclicNorm σ l a) := by
  obtain ⟨⟨E, hE⟩, hTwist, -⟩ := generalLinearWeilAdelicTwist K L n
  have hEΦ : (E : AdelicGroupPoints K Wₙ → AdelicGL L n) = weilAdelicMap K L n := hE
  have hmul : ∀ x y, weilAdelicMap K L n (x * y) = weilAdelicMap K L n x * weilAdelicMap K L n y := by
    intro x y
    rw [← hEΦ]
    exact map_mul E x y
  have hlist : ∀ xs : List (AdelicGroupPoints K Wₙ),
      weilAdelicMap K L n xs.prod = (xs.map (weilAdelicMap K L n)).prod := by
    intro xs
    rw [← hEΦ]
    exact map_list_prod E xs
  change weilAdelicMap K L n (((List.range l).map fun k =>
    adelicAut K (unitGaloisAut K L GLₙ σ ^ k) g).prod) = _
  rw [hlist, cyclicNorm, map_list_prod, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply]
  rw [← unitGaloisAutHom_apply, ← map_pow, unitGaloisAutHom_apply]
  calc weilAdelicMap K L n (adelicAut K (unitGaloisAut K L GLₙ (σ ^ j)) g)
        = AdelicGLTransport.adelicEquiv n (σ ^ j).toRingEquiv (weilAdelicMap K L n g) :=
          hTwist (σ ^ j) g
    _ = _ := by
        rw [ha]
        exact AdelicGLTransport.adelicEquiv_rational n (σ ^ j).toRingEquiv a

/-- Rational points of `GL_n` have rational images under `ΦG`. -/
theorem exists_glAdelicMap_eq_rational {g : AdelicGroupPoints K GLₙ}
    (hg : g ∈ rationalSubgroup K GLₙ) : ∃ Q₀ : GL (Fin n) K,
      GeneralLinearGroupPoints.adelicHomeomorph K n g = AdelicGL.rational K n Q₀ ∧
      glAdelicMap K L n g = AdelicGL.rational L n
        (Matrix.GeneralLinearGroup.map (algebraMap K L) Q₀) := by
  obtain ⟨x, rfl⟩ := hg
  refine ⟨GeneralLinearGroupPoints.rationalEquiv K n x,
    GeneralLinearGroupPoints.adelicHomeomorph_rational K n x, ?_⟩
  change Matrix.GeneralLinearGroup.map _ (GeneralLinearGroupPoints.adelicHomeomorph K n _) = _
  rw [GeneralLinearGroupPoints.adelicHomeomorph_rational]
  ext p q
  exact AdelicFunctoriality.adeleInclusion_diagonal _

/-- The relation `Φ(N r) y = y ΦG(q)` is the norm association `y⁻¹ N(a) y = Q₀`. -/
theorem normAssociation_of_relation (σ : L ≃ₐ[K] L) (l : ℕ) {a : GL (Fin n) L}
    {Q₀ : GL (Fin n) K} {y : GL (Fin n) L}
    (h : AdelicGL.rational L n (cyclicNorm σ l a) * AdelicGL.rational L n y =
      AdelicGL.rational L n y *
        AdelicGL.rational L n (Matrix.GeneralLinearGroup.map (algebraMap K L) Q₀)) :
    y⁻¹ * cyclicNorm σ l a * y = baseChange K L n Q₀ := by
  rw [← map_mul, ← map_mul] at h
  have h' := AdelicGL.rational_injective L n h
  rw [mul_assoc, h', ← mul_assoc, inv_mul_cancel, one_mul]
  rfl

/-- The characteristic polynomial of the norm is that of `Q₀`. -/
theorem charpoly_cyclicNorm_of_association (σ : L ≃ₐ[K] L) (l : ℕ) {a : GL (Fin n) L}
    {Q₀ : GL (Fin n) K} {y : GL (Fin n) L}
    (h : y⁻¹ * cyclicNorm σ l a * y = baseChange K L n Q₀) :
    ((cyclicNorm σ l a : GL (Fin n) L) : Matrix (Fin n) (Fin n) L).charpoly =
      ((Q₀ : Matrix (Fin n) (Fin n) K)).charpoly.map (algebraMap K L) := by
  rw [← Matrix.charpoly_map]
  have h2 := congrArg (fun g : GL (Fin n) L => (g : Matrix (Fin n) (Fin n) L)) h
  simp only [Units.val_mul] at h2
  rw [← Matrix.charpoly_units_conj' y, ← Matrix.coe_units_inv, h2]
  rfl

/-- Regular ellipticity descends from a completion to the global field. -/
theorem isRegularElliptic_of_map {F E : Type*} [Field F] [Field E] (f : F →+* E)
    (g : GL (Fin n) F)
    (h : IsRegularElliptic (Matrix.GeneralLinearGroup.map f g)) : IsRegularElliptic g := by
  have hc : ((Matrix.GeneralLinearGroup.map f g : GL (Fin n) E) :
      Matrix (Fin n) (Fin n) E).charpoly = (g : Matrix (Fin n) (Fin n) F).charpoly.map f := by
    change ((g : Matrix (Fin n) (Fin n) F).map f).charpoly = _
    rw [Matrix.charpoly_map]
  obtain ⟨h1, h2⟩ := h
  change ((Matrix.GeneralLinearGroup.map f g : GL (Fin n) E) :
    Matrix (Fin n) (Fin n) E).charpoly.Separable at h1
  change Irreducible ((Matrix.GeneralLinearGroup.map f g : GL (Fin n) E) :
    Matrix (Fin n) (Fin n) E).charpoly at h2
  rw [hc] at h1 h2
  exact ⟨(Polynomial.separable_map f).mp h1,
    Polynomial.Monic.irreducible_of_irreducible_map f _ (Matrix.charpoly_monic _) h2⟩

/-- Regular ellipticity of `q` at a finite place of `K` gives regular ellipticity of `Q₀`. -/
theorem isRegularElliptic_of_finite_place (v : Langlands.Global.FinitePlace K)
    (Q₀ : GL (Fin n) K)
    (h : IsRegularElliptic (FiniteAdelicGL.localProjection K n v
      (AdelicGL.finite K n (AdelicGL.rational K n Q₀)))) : IsRegularElliptic Q₀ :=
  isRegularElliptic_of_map n (algebraMap K (Langlands.Global.FiniteCompletion K v)) Q₀ h

/-- Regular ellipticity of `N(a)` at a finite place of `L`, for `y⁻¹ N(a) y = Q₀`, gives
regular ellipticity of `Q₀`. -/
theorem isRegularElliptic_of_norm_finite_place (σ : L ≃ₐ[K] L) (l : ℕ)
    (w : Langlands.Global.FinitePlace L) {a : GL (Fin n) L} {Q₀ : GL (Fin n) K}
    {y : GL (Fin n) L} (hassoc : y⁻¹ * cyclicNorm σ l a * y = baseChange K L n Q₀)
    (h : IsRegularElliptic (FiniteAdelicGL.localProjection L n w
      (AdelicGL.finite L n (AdelicGL.rational L n (cyclicNorm σ l a))))) :
    IsRegularElliptic Q₀ := by
  have hN := isRegularElliptic_of_map n (algebraMap L (Langlands.Global.FiniteCompletion L w))
    (cyclicNorm σ l a) h
  obtain ⟨h1, h2⟩ := hN
  change ((cyclicNorm σ l a : GL (Fin n) L) : Matrix (Fin n) (Fin n) L).charpoly.Separable at h1
  change Irreducible ((cyclicNorm σ l a : GL (Fin n) L) : Matrix (Fin n) (Fin n) L).charpoly at h2
  rw [charpoly_cyclicNorm_of_association K L n σ l hassoc] at h1 h2
  exact ⟨(Polynomial.separable_map _).mp h1,
    Polynomial.Monic.irreducible_of_irreducible_map _ _ (Matrix.charpoly_monic _) h2⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- The twisted norm-one orbit of a rational point with σ-elliptic image is closed. -/
theorem isClosed_weil_twistedOrbit (σ : L ≃ₐ[K] L) (l : ℕ) (hσ : IsCyclicAlgebra σ l)
    (r : normOneSubgroup K Wₙ) (hr : r ∈ rationalNormOneSubgroup K Wₙ) {a : GL (Fin n) L}
    (ha : weilAdelicMap K L n (r : AdelicGroupPoints K Wₙ) = AdelicGL.rational L n a)
    (hell : IsSigmaElliptic σ l a) :
    IsClosed (Set.range fun x : normOneSubgroup K Wₙ =>
      twistedConj (normOneAut K (unitGaloisAut K L GLₙ σ)) x r) :=
  generalLinearWeilTwistedClosedOrbit K L σ l hσ n ⟨r, hr⟩ a ha hell

variable (T₀ : CommGroupScheme (Spec (CommRingCat.of K))) (iG : T₀.toGrp ⟶ GLₙ)
  (hiG : Function.Injective (characterRestrict iG)) [(characterRestrict iG).range.FiniteIndex]
  (I : Type u) [Fintype I] (e₀ : T₀.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)

include hiG e₀ in
/-- The norm-one conjugacy orbit of a point with rational regular semisimple image is
closed. -/
theorem isClosed_gl_normOneOrbit (hc : IsCentral iG) (q : normOneSubgroup K GLₙ)
    {Q₀ : GL (Fin n) K}
    (hq : GeneralLinearGroupPoints.adelicHomeomorph K n (q : AdelicGroupPoints K GLₙ) =
      AdelicGL.rational K n Q₀)
    (hs : (Q₀ : Matrix (Fin n) (Fin n) K).charpoly.Separable) :
    IsClosed (Set.range fun x : normOneSubgroup K GLₙ =>
      twistedConj (MonoidHom.id (normOneSubgroup K GLₙ)) x q) := by
  let E := GeneralLinearGroupPoints.adelicHomeomorph K n
  have heq : (Set.range fun x : normOneSubgroup K GLₙ =>
      twistedConj (MonoidHom.id (normOneSubgroup K GLₙ)) x q) =
      (fun y : normOneSubgroup K GLₙ => E (y : AdelicGroupPoints K GLₙ)) ⁻¹'
        Set.range (fun z : AdelicGL K n => z⁻¹ * AdelicGL.rational K n Q₀ * z) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨E (x : AdelicGroupPoints K GLₙ), ?_⟩
      change _ = E ((x⁻¹ * q * x : normOneSubgroup K GLₙ) : AdelicGroupPoints K GLₙ)
      rw [← hq]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
      rfl
    · rintro ⟨z, hz⟩
      let x₀ : AdelicGroupPoints K GLₙ := E.symm z
      let x₁ := normOneFactor K GLₙ T₀ iG hiG I e₀ x₀
      let p := positivePointMap K GLₙ T₀ iG (positiveFactor K GLₙ T₀ iG hiG I e₀ x₀)
      have hx : p * (x₁ : AdelicGroupPoints K GLₙ) = x₀ :=
        positivePointMap_mul_normOneFactor K GLₙ T₀ iG hiG I e₀ x₀
      refine ⟨x₁, ?_⟩
      apply Subtype.ext
      apply E.injective
      change E ((x₁ : AdelicGroupPoints K GLₙ)⁻¹ * (q : AdelicGroupPoints K GLₙ) *
        (x₁ : AdelicGroupPoints K GLₙ)) = _
      have hcomm : ∀ g : AdelicGroupPoints K GLₙ, Commute p g := fun g =>
        positivePointMap_commute K GLₙ T₀ iG hc _ g
      have hpq : p⁻¹ * (q : AdelicGroupPoints K GLₙ) * p = q := by
        rw [mul_assoc, ← (hcomm _).eq, inv_mul_cancel_left]
      have hx' : x₀⁻¹ * (q : AdelicGroupPoints K GLₙ) * x₀ =
          (x₁ : AdelicGroupPoints K GLₙ)⁻¹ * (q : AdelicGroupPoints K GLₙ) *
            (x₁ : AdelicGroupPoints K GLₙ) := by
        rw [← hx]
        calc (p * (x₁ : AdelicGroupPoints K GLₙ))⁻¹ * (q : AdelicGroupPoints K GLₙ) *
              (p * (x₁ : AdelicGroupPoints K GLₙ)) =
            (x₁ : AdelicGroupPoints K GLₙ)⁻¹ * (p⁻¹ * (q : AdelicGroupPoints K GLₙ) * p) *
              (x₁ : AdelicGroupPoints K GLₙ) := by group
          _ = _ := by rw [hpq]
      rw [← hx', map_mul, map_mul, map_inv, hq, ContinuousMulEquiv.apply_symm_apply]
      exact hz
  rw [heq]
  exact (isClosed_adelicRationalConjugacyOrbit K n Q₀ hs).preimage
    (E.continuous.comp continuous_subtype_val)

set_option maxRecDepth 4000 in
/-- A global norm gives a rational norm-one point `r` and `y` with `Φ(N r) y = y ΦG(q)`. -/
theorem exists_relation_of_isNorm (σ : L ≃ₐ[K] L) (l : ℕ) {q : AdelicGroupPoints K GLₙ}
    {Q₀ : GL (Fin n) K}
    (hq : glAdelicMap K L n q =
      AdelicGL.rational L n (Matrix.GeneralLinearGroup.map (algebraMap K L) Q₀))
    (hnorm : IsNorm σ l Q₀) :
    ∃ r ∈ rationalNormOneSubgroup K Wₙ, ∃ y : GL (Fin n) L,
      weilAdelicMap K L n (weilAdelicNorm K L n σ l (r : AdelicGroupPoints K Wₙ)) *
          AdelicGL.rational L n y =
        AdelicGL.rational L n y * glAdelicMap K L n q := by
  obtain ⟨δ, g, hg⟩ := hnorm
  obtain ⟨⟨E, hE⟩, -, hRat⟩ := generalLinearWeilAdelicTwist K L n
  have hEΦ : (E : AdelicGroupPoints K Wₙ → AdelicGL L n) = weilAdelicMap K L n := hE
  let x : AdelicGroupPoints K Wₙ := E.symm (AdelicGL.rational L n δ)
  have hxΦ : weilAdelicMap K L n x = AdelicGL.rational L n δ := by
    rw [← hEΦ]
    exact E.apply_symm_apply _
  have hxr : x ∈ rationalSubgroup K Wₙ := (hRat x).mpr ⟨δ, hxΦ.symm⟩
  obtain ⟨x₀, hx₀⟩ := hxr
  refine ⟨rationalNormOne K Wₙ x₀, ⟨x₀, rfl⟩, g, ?_⟩
  have hr : ((rationalNormOne K Wₙ x₀ : normOneSubgroup K Wₙ) : AdelicGroupPoints K Wₙ) = x :=
    hx₀
  rw [hr, weilAdelicMap_norm K L n σ l hxΦ, hq, ← map_mul, ← map_mul]
  congr 1
  have hg' : cyclicNorm σ l δ * g = g * baseChange K L n Q₀ := by
    rw [← hg]
    group
  exact hg'

end Langlands.TraceFormula
