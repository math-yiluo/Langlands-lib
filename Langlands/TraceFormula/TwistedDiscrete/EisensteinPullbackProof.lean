import Langlands.TraceFormula.TwistedDiscrete.EisensteinPullbackStatement
import Langlands.Global.AdelicRelativeSpectralTransformPlancherel

/-! # Transport of the Eisenstein sum by an automorphism and character: proof -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedDiscrete

open Global Global.AdelicGroupPoints

set_option autoImplicit false

namespace EisensteinPullback

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
/-- Restricting a complex parameter along `f` is adjoint to pushing a height forward
along `f`. -/
private theorem pairing_parameterRestrict {H H' : GroupScheme (Spec (CommRingCat.of F))}
    (f : H' ⟶ H) (lam : ComplexCharacterParameter F H) (Y : RealCharacterDual F H') :
    complexParameterPairing F H' (parameterRestrict f lam) Y =
      complexParameterPairing F H lam (realCharacterDualMap F H' H f Y) := by
  induction lam using TensorProduct.inductionOn with
  | tmul s χ => rfl
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- Group-scheme morphisms preserve rational points. -/
private theorem map_mem_rationalSubgroup {A B : GroupScheme (Spec (CommRingCat.of F))}
    (f : A ⟶ B) {x : AdelicGroupPoints F A} (hx : x ∈ rationalSubgroup F A) :
    map F A B f x ∈ rationalSubgroup F B := by
  obtain ⟨r, rfl⟩ := hx
  exact ⟨_, DFunLike.congr_fun (rational_naturality F A f) r⟩

/-- `τ⁻¹ (τ g) = g` on adelic points. -/
private theorem map_inv_map_hom {A B : GroupScheme (Spec (CommRingCat.of F))} (τ : A ≅ B)
    (g : AdelicGroupPoints F A) :
    map F B A τ.inv (map F A B τ.hom g) = g := by
  rw [← map_comp_apply_of_hom, Iso.hom_inv_id]
  exact Category.comp_id g

/-- `τ (τ⁻¹ g) = g` on adelic points. -/
private theorem map_hom_map_inv {A B : GroupScheme (Spec (CommRingCat.of F))} (τ : A ≅ B)
    (g : AdelicGroupPoints F B) :
    map F A B τ.hom (map F B A τ.inv g) = g :=
  map_inv_map_hom τ.symm g

variable {G P Q : GroupScheme (Spec (CommRingCat.of F))}

/-- The automorphism `τ⁻¹` restricted to the rational points of `G`. -/
private def rationalAut (τ : G ≅ G) : rationalSubgroup F G ≃* rationalSubgroup F G where
  toFun z := ⟨map F G G τ.inv z, map_mem_rationalSubgroup τ.inv z.2⟩
  invFun z := ⟨map F G G τ.hom z, map_mem_rationalSubgroup τ.hom z.2⟩
  left_inv z := Subtype.ext (map_hom_map_inv τ z.1)
  right_inv z := Subtype.ext (map_inv_map_hom τ z.1)
  map_mul' x y := Subtype.ext (map_mul (map F G G τ.inv) x.1 y.1)

private theorem rationalAut_coe (τ : G ≅ G) (z : rationalSubgroup F G) :
    ((rationalAut τ z : rationalSubgroup F G) : AdelicGroupPoints F G) =
      map F G G τ.inv (z : AdelicGroupPoints F G) :=
  rfl

/-- Under `p ∘ e = τ⁻¹ ∘ q`, the image of `q(x)` under `τ⁻¹` is `p(e(x))`. -/
private theorem map_inv_map_q {p : P ⟶ G} {q : Q ⟶ G} (τ : G ≅ G) (e : Q ≅ P)
    (he : e.hom ≫ p = q ≫ τ.inv) (x : AdelicGroupPoints F Q) :
    map F G G τ.inv (map F Q G q x) = map F P G p (map F Q P e.hom x) := by
  rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, he]

/-- `τ⁻¹` carries `q(Q(F))` onto `p(P(F))`. -/
private theorem rationalAut_mem_iff {p : P ⟶ G} {q : Q ⟶ G} (τ : G ≅ G) (e : Q ≅ P)
    (he : e.hom ≫ p = q ≫ τ.inv) (z : rationalSubgroup F G) :
    rationalAut τ z ∈ parabolicRationalSubgroup F p ↔ z ∈ parabolicRationalSubgroup F q := by
  simp only [parabolicRationalSubgroup, Subgroup.mem_subgroupOf, Subgroup.mem_map,
    rationalAut_coe]
  constructor
  · rintro ⟨y, hy, hyz⟩
    refine ⟨map F P Q e.inv y, map_mem_rationalSubgroup e.inv hy, ?_⟩
    have h : map F G G τ.inv (map F Q G q (map F P Q e.inv y)) =
        map F G G τ.inv (z : AdelicGroupPoints F G) := by
      rw [map_inv_map_q τ e he, map_hom_map_inv e]
      exact hyz
    have h' := congrArg (map F G G τ.hom) h
    rwa [map_hom_map_inv τ, map_hom_map_inv τ] at h'
  · rintro ⟨x, hx, hxz⟩
    refine ⟨map F Q P e.hom x, map_mem_rationalSubgroup e.hom hx, ?_⟩
    change map F P G p (map F Q P e.hom x) = map F G G τ.inv (z : AdelicGroupPoints F G)
    rw [← map_inv_map_q τ e he]
    exact congrArg (map F G G τ.inv) hxz

/-- The bijection `Q(F) \ G(F) → P(F) \ G(F)` induced by `τ⁻¹`. -/
private def cosetEquiv {p : P ⟶ G} {q : Q ⟶ G} (τ : G ≅ G) (e : Q ≅ P)
    (he : e.hom ≫ p = q ≫ τ.inv) :
    ParabolicRationalCosets F q ≃ ParabolicRationalCosets F p :=
  Quotient.congr (rationalAut τ).toEquiv fun z w => by
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change _ ↔ rationalAut τ w * (rationalAut τ z)⁻¹ ∈ _
    rw [← map_inv, ← map_mul, rationalAut_mem_iff τ e he]

/-- The chosen representative of the image coset differs from the image of the chosen
representative by an element of `p(P(F))` on the left. -/
private theorem exists_out_cosetEquiv {p : P ⟶ G} {q : Q ⟶ G} (τ : G ≅ G) (e : Q ≅ P)
    (he : e.hom ≫ p = q ≫ τ.inv) (c : ParabolicRationalCosets F q) :
    ∃ y ∈ rationalSubgroup F P,
      map F G G τ.inv ((Quotient.out c : rationalSubgroup F G) : AdelicGroupPoints F G) =
        map F P G p y *
          ((Quotient.out (cosetEquiv τ e he c) : rationalSubgroup F G) :
            AdelicGroupPoints F G) := by
  have hc : cosetEquiv τ e he c =
      Quotient.mk (QuotientGroup.rightRel (parabolicRationalSubgroup F p))
        (rationalAut τ (Quotient.out c)) := by
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  have hrel : QuotientGroup.rightRel (parabolicRationalSubgroup F p)
      (Quotient.out (cosetEquiv τ e he c)) (rationalAut τ (Quotient.out c)) :=
    Quotient.exact ((Quotient.out_eq (cosetEquiv τ e he c)).trans hc)
  rw [QuotientGroup.rightRel_apply] at hrel
  obtain ⟨y, hy, hyz⟩ := Subgroup.mem_map.mp (Subgroup.mem_subgroupOf.mp hrel)
  refine ⟨y, hy, ?_⟩
  change map F P G p y = _ at hyz
  rw [hyz, Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right, rationalAut_coe]

variable [IsAffine G.X.left] [IsAffine P.X.left] [IsAffine Q.X.left]
  {p : P ⟶ G} {q : Q ⟶ G} [IsClosedImmersion p.hom.hom.left]
  [IsClosedImmersion q.hom.hom.left] {K L : Subgroup (AdelicGroupPoints F G)}

/-- The `P`-height of `τ⁻¹ g` is the push-forward along `e` of the `Q`-height of `g`. -/
private theorem height_map_inv (hK : IsIwasawaCompact p K) (hL : IsIwasawaCompact q L)
    (τ : G ≅ G) (e : Q ≅ P) (he : e.hom ≫ p = q ≫ τ.inv)
    (hKL : ∀ g ∈ L, map F G G τ.inv g ∈ K) (g : AdelicGroupPoints F G) :
    hK.height (map F G G τ.inv g) = realCharacterDualMap F Q P e.hom (hL.height g) := by
  obtain ⟨x, k, hk, rfl⟩ := hL.exists_eq g
  rw [hL.height_eq hk rfl, ← characterLog_map]
  apply hK.height_eq (hKL k hk)
  rw [map_mul, map_inv_map_q τ e he]

private theorem heightPower_parameterRestrict (hK : IsIwasawaCompact p K)
    (hL : IsIwasawaCompact q L) (τ : G ≅ G) (e : Q ≅ P) (he : e.hom ≫ p = q ≫ τ.inv)
    (hKL : ∀ g ∈ L, map F G G τ.inv g ∈ K) (lam : ComplexCharacterParameter F P)
    (g : AdelicGroupPoints F G) :
    hL.heightPower (parameterRestrict e.hom lam) g = hK.heightPower lam (map F G G τ.inv g) := by
  unfold IsIwasawaCompact.heightPower
  rw [height_map_inv hK hL τ e he hKL g, pairing_parameterRestrict]

omit [IsAffine G.X.left] [IsAffine Q.X.left] [IsClosedImmersion q.hom.hom.left] in
private theorem heightPower_add (hL : IsIwasawaCompact q L)
    (a b : ComplexCharacterParameter F Q) (g : AdelicGroupPoints F G) :
    hL.heightPower (a + b) g = hL.heightPower a g * hL.heightPower b g := by
  simp only [IsIwasawaCompact.heightPower, map_add, LinearMap.add_apply, Complex.exp_add]

omit [IsAffine G.X.left] [IsAffine Q.X.left] [IsClosedImmersion q.hom.hom.left] in
private theorem norm_heightPower_imaginary (hL : IsIwasawaCompact q L)
    (ν : RealCharacterParameter F Q) (g : AdelicGroupPoints F G) :
    ‖hL.heightPower (imaginaryParameter F Q ν) g‖ = 1 := by
  rw [IsIwasawaCompact.heightPower, complexParameterPairing_imaginaryParameter_eq_mul_I,
    Complex.norm_exp_ofReal_mul_I]

private theorem shiftedSection_apply (hL : IsIwasawaCompact q L) (τ : G ≅ G)
    (χ : AdelicGroupPoints F G →* Circle) (ν : RealCharacterParameter F Q)
    (v : AdelicGroupPoints F G → ℂ) (g : AdelicGroupPoints F G) :
    shiftedSection hL τ χ ν v g = (χ (map F G G τ.inv g) : ℂ) * v (map F G G τ.inv g) /
      hL.heightPower (imaginaryParameter F Q ν) g :=
  rfl

/-- The pointwise height-twist identity at the shifted parameter. -/
private theorem parameterTwist_shiftedSection (hK : IsIwasawaCompact p K)
    (hL : IsIwasawaCompact q L) (τ : G ≅ G) (e : Q ≅ P) (he : e.hom ≫ p = q ≫ τ.inv)
    (hKL : ∀ g ∈ L, map F G G τ.inv g ∈ K) (χ : AdelicGroupPoints F G →* Circle)
    (ν : RealCharacterParameter F Q) (lam : ComplexCharacterParameter F P)
    (v : AdelicGroupPoints F G → ℂ) (g : AdelicGroupPoints F G) :
    hL.parameterTwist (shiftedSection hL τ χ ν v)
        (parameterRestrict e.hom lam + imaginaryParameter F Q ν) g =
      (χ (map F G G τ.inv g) : ℂ) * hK.parameterTwist v lam (map F G G τ.inv g) := by
  have h0 := hL.heightPower_ne_zero (imaginaryParameter F Q ν) g
  rw [IsIwasawaCompact.parameterTwist, IsIwasawaCompact.parameterTwist, shiftedSection_apply,
    heightPower_add, heightPower_parameterRestrict hK hL τ e he hKL]
  field_simp

/-- Left translation by `p(P(F))` leaves the twist of a left `p(P(F))`-invariant function
unchanged. -/
private theorem parameterTwist_rational_mul (hK : IsIwasawaCompact p K)
    (v : AdelicGroupPoints F G → ℂ)
    (hv : ∀ x ∈ rationalSubgroup F P, ∀ g, v (map F P G p x * g) = v g)
    (lam : ComplexCharacterParameter F P) {y : AdelicGroupPoints F P}
    (hy : y ∈ rationalSubgroup F P) (g : AdelicGroupPoints F G) :
    hK.parameterTwist v lam (map F P G p y * g) = hK.parameterTwist v lam g := by
  obtain ⟨r, rfl⟩ := hy
  rw [IsIwasawaCompact.parameterTwist, IsIwasawaCompact.parameterTwist, hv _ ⟨r, rfl⟩ g,
    IsIwasawaCompact.heightPower, IsIwasawaCompact.heightPower, hK.height_rational_mul r g]

/-- Each Eisenstein term of the shifted section is `χ(τ⁻¹ g)` times the corresponding term
of `v` at `τ⁻¹ g`, reindexed by `cosetEquiv`. -/
private theorem eisensteinTerm_shiftedSection (hK : IsIwasawaCompact p K)
    (hL : IsIwasawaCompact q L) (τ : G ≅ G) (e : Q ≅ P) (he : e.hom ≫ p = q ≫ τ.inv)
    (hKL : ∀ g ∈ L, map F G G τ.inv g ∈ K) (χ : AdelicGroupPoints F G →* Circle)
    (hχ : ∀ x ∈ rationalSubgroup F G, χ x = 1) (ν : RealCharacterParameter F Q)
    (lam : ComplexCharacterParameter F P) (v : AdelicGroupPoints F G → ℂ)
    (hv : ∀ x ∈ rationalSubgroup F P, ∀ g, v (map F P G p x * g) = v g)
    (g : AdelicGroupPoints F G) (c : ParabolicRationalCosets F q) :
    hL.eisensteinTerm (shiftedSection hL τ χ ν v)
        (parameterRestrict e.hom lam + imaginaryParameter F Q ν) g c =
      (χ (map F G G τ.inv g) : ℂ) *
        hK.eisensteinTerm v lam (map F G G τ.inv g) (cosetEquiv τ e he c) := by
  obtain ⟨y, hy, hyc⟩ := exists_out_cosetEquiv τ e he c
  have hrat : map F G G τ.inv ((Quotient.out c : rationalSubgroup F G) : AdelicGroupPoints F G) ∈
      rationalSubgroup F G :=
    map_mem_rationalSubgroup τ.inv (Quotient.out c).2
  rw [IsIwasawaCompact.eisensteinTerm, IsIwasawaCompact.eisensteinTerm,
    parameterTwist_shiftedSection hK hL τ e he hKL, map_mul (map F G G τ.inv), map_mul χ,
    hχ _ hrat, one_mul, hyc, mul_assoc, parameterTwist_rational_mul hK v hv lam hy]

end EisensteinPullback

open EisensteinPullback in
/-- The character twist transports the actual Eisenstein sum and the inducing right
action after shifting the target parameter. -/
theorem eisensteinPullback : EisensteinPullbackStatement := by
  intro F _ _ G P Q _ _ _ p q _ _ K L hK hL τ e he hKL χ ν lam v
  have htwist := parameterTwist_shiftedSection hK hL τ e he hKL χ ν lam
  refine ⟨fun g => ?_, ?_, fun y => ?_, fun hχ hv => ⟨fun x hx g => ?_, fun g => ?_, ?_⟩⟩
  · -- the absolute value
    rw [shiftedSection_apply, norm_div, norm_mul, Circle.norm_coe, one_mul,
      norm_heightPower_imaginary, div_one]
  · -- the height twist
    funext g
    exact htwist v g
  · -- the positive right action
    funext g
    apply mul_right_cancel₀
      (hL.heightPower_ne_zero (parameterRestrict e.hom lam + imaginaryParameter F Q ν) g)
    have hR : ∀ (c : ℂ) (φ : AdelicGroupPoints F G → ℂ),
        (c • φ) g * hL.heightPower (parameterRestrict e.hom lam + imaginaryParameter F Q ν) g =
          c * hL.parameterTwist φ (parameterRestrict e.hom lam + imaginaryParameter F Q ν) g :=
      fun c φ => by rw [Pi.smul_apply, smul_eq_mul, IsIwasawaCompact.parameterTwist, mul_assoc]
    rw [hR]
    change hL.parameterTwist (hL.parameterRightAction _ y (shiftedSection hL τ χ ν v)) _ g = _
    rw [IsIwasawaCompact.parameterTwist_parameterRightAction, htwist, htwist,
      IsIwasawaCompact.parameterTwist_parameterRightAction, map_mul (map F G G τ.inv), map_mul χ,
      Circle.coe_mul]
    ring
  · -- rational invariance of the shifted section
    obtain ⟨r, rfl⟩ := hx
    have hy : map F Q P e.hom (rational F Q r) ∈ rationalSubgroup F P :=
      map_mem_rationalSubgroup e.hom ⟨r, rfl⟩
    have hh : hL.heightPower (imaginaryParameter F Q ν) (map F Q G q (rational F Q r) * g) =
        hL.heightPower (imaginaryParameter F Q ν) g := by
      rw [IsIwasawaCompact.heightPower, IsIwasawaCompact.heightPower, hL.height_rational_mul r g]
    rw [shiftedSection_apply, shiftedSection_apply, map_mul (map F G G τ.inv),
      map_inv_map_q τ e he, map_mul χ, hχ _ (map_mem_rationalSubgroup p hy), one_mul,
      hv _ hy, hh]
  · -- summability
    have hterm := eisensteinTerm_shiftedSection hK hL τ e he hKL χ hχ ν lam v hv g
    rw [show hL.eisensteinTerm (shiftedSection hL τ χ ν v)
        (parameterRestrict e.hom lam + imaginaryParameter F Q ν) g = _ from funext hterm,
      summable_mul_left_iff (by simp only [ne_eq, Circle.coe_ne_zero, not_false_eq_true])]
    exact (cosetEquiv τ e he).summable_iff (f := hK.eisensteinTerm v lam (map F G G τ.inv g))
  · -- the Eisenstein sums
    funext g
    have hterm := eisensteinTerm_shiftedSection hK hL τ e he hKL χ hχ ν lam v hv g
    change ∑' c, _ = (χ (map F G G τ.inv g) : ℂ) * ∑' c, _
    rw [tsum_congr hterm, tsum_mul_left,
      (cosetEquiv τ e he).tsum_eq (hK.eisensteinTerm v lam (map F G G τ.inv g))]

end Langlands.TraceFormula.TwistedDiscrete
