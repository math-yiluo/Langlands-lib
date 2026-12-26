import Langlands.TraceFormula.GeometricKernel.JordanProof
import Langlands.TraceFormula.GeometricKernel.LeviSemisimple
import Langlands.TraceFormula.TwistedOrbital
import Langlands.Global.LeftCosetSpace

/-! # Rational coordinates for a twisted unipotent radical -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme Global TwistedParabolic Dynamic.GradedCoordinates

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} {θ : G ≅ G} (b : BasedAction i ν θ) (I : Index b.perm)

local notation "N" => standardUnipotentPoints i ν (roots b.perm I)
local notation "M" => standardLeviPoints i ν (roots b.perm I)
local notation "τ" => rationalPoints.mapEquiv θ

/-- Rational points of the radical centralizing the quasi-semisimple part. -/
abbrev radicalCentralizer (s : rationalPoints G) : Subgroup (N) :=
  (twistedCentralizer (τ) s).subgroupOf (N)

variable (hG : IsConnectedReductive G)
  [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  {m s : rationalPoints G} (hm : m ∈ standardLeviPoints i ν (roots b.perm I))
  (hs : IsSemisimplePart θ m s)

include hG hi hν in
omit [NumberField F] [LocallyOfFiniteType G.X.hom] in
private theorem radical_conj_mem {a : rationalPoints G} (ha : a ∈ M) (x : N) :
    a * x.val * a⁻¹ ∈ N ∧ a * (τ) x.val * a⁻¹ ∈ N := by
  have : Smooth G.X.hom := hG.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨χ,-,hM,hN,hχ⟩ := b.exists_dynamic_of_index hG hi hν I
  have hU (p : rationalPoints G) : p ∈ N ↔ p ∈ rationalFiltration G χ 0 := by
    rw [rationalFiltration_zero,← hN]
  have hc : a ∈ (torusCentralizer χ).carrier (Over.mk (𝟙 _)) := by
    rw [torusCentralizer_gm_eq_dynamicCentralizer,← hM]
    exact ha
  have hx := (hU _).mp x.property
  exact ⟨(hU _).mpr (conj_mem_rationalFiltration G χ hc hx),
    (hU _).mpr (conj_mem_rationalFiltration G χ hc
      (comp_mem_rationalFiltration θ χ (isEquivariant_conjugation θ χ hχ) hx))⟩

include hG hi hν hm hs in
set_option maxHeartbeats 800000 in
/-- The fibre with fixed quasi-semisimple part in the left radical translate of `m`. -/
theorem isSemisimplePart_mul_iff (y : N) :
    IsSemisimplePart θ (y.val * m) s ↔ y ∈ radicalCentralizer b I s := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨χ,-,hM,hN,hχ⟩ := b.exists_dynamic_of_index hG hi hν I
  have hm' : m ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) := by
    rw [← hM]
    exact hm
  have hyn : y.val ∈ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)) := by
    rw [← hN]
    exact y.property
  have hsM := semisimplePart_mem_centralizer θ χ (jordan F G hG θ).1 hχ hm' hs
  obtain ⟨hss,u,hu,hmu,hms⟩ := hs
  have huM : u ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) := by
    rw [hmu] at hm'
    simpa using mul_mem hm' (inv_mem hsM)
  change _ ↔ y.val⁻¹ * s * (τ) y.val = s
  rw [mul_assoc,inv_mul_eq_iff_eq_mul]
  constructor
  · rintro ⟨-,v,-,hv,hv'⟩
    have h : v = y.val * u := by
      apply mul_right_cancel (b := s)
      rw [← hv,mul_assoc,← hmu]
    rw [h,map_mul,← mul_assoc] at hv'
    rw [hms,← mul_assoc] at hv'
    exact (mul_right_cancel hv').symm
  · intro he
    refine ⟨hss,y.val * u,?_,by rw [hmu,mul_assoc],?_⟩
    · simpa only [inv_mul_cancel_left] using
        (isUnipotentSection_mul_of_mem_unipotent χ huM hyn hu).conj u
    · rw [hms,map_mul,← mul_assoc,← mul_assoc,he]

/-- Twisted conjugation by `x` in the radical coordinate of `y * m`. -/
def radicalAction (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (hm : m ∈ M) (x y : N) : N :=
  ⟨x.val⁻¹ * (y.val * m) * (τ) x.val * m⁻¹,by
    rw [← mul_assoc x.val⁻¹, mul_assoc (x.val⁻¹ * y.val), mul_assoc (x.val⁻¹ * y.val)]
    exact mul_mem (mul_mem (inv_mem x.property) y.property)
      (radical_conj_mem b I hG hi hν (a := m) hm x).2⟩

local notation "act" => radicalAction b I hG hi hν (m := m) hm

omit [NumberField F] [LocallyOfFiniteType G.X.hom] in
theorem radicalAction_mul (x y : N) :
    ((act) x y).val * m = x.val⁻¹ * (y.val * m) * (τ) x.val := by
  exact inv_mul_cancel_right _ _

omit [NumberField F] [LocallyOfFiniteType G.X.hom] in
theorem radicalAction_inv (x y : N) : (act) x ((act) x⁻¹ y) = y := by
  apply Subtype.ext
  apply mul_right_cancel (b := m)
  rw [radicalAction_mul,radicalAction_mul,Subgroup.coe_inv,map_inv]
  group

include hs in
theorem radicalAction_fibre (x : N) (y : radicalCentralizer b I s) :
    IsSemisimplePart θ (((act) x y.val).val * m) (x.val⁻¹ * s * (τ) x.val) := by
  rw [radicalAction_mul]
  exact ((isSemisimplePart_mul_iff b I hG hi hν hm hs y.val).mpr y.property).twistedConj _

local notation "C" => radicalCentralizer b I s
local notation "Q" => LeftCosetSpace (C)

include hG hi hν hm hs in
private theorem exists_fibre (n : N) :
    ∃ q : Q, IsSemisimplePart θ (n.val * m) (q.out.val⁻¹ * s * (τ) q.out.val) := by
  obtain ⟨t,ht,-⟩ := (jordan F G hG θ).1 (n.val * m)
  have hwn : m⁻¹ * n.val * m ∈ N := by
    simpa using (radical_conj_mem b I hG hi hν (a := m⁻¹) (inv_mem hm) n).1
  obtain ⟨r,hr,rfl⟩ := leviSemisimpleConjugacy jordan hG hi hν b I m hm _ hwn s t hs
    (by rwa [← mul_assoc,mul_inv_cancel_left])
  let x : N := ⟨r,hr⟩
  let q : Q := LeftCosetSpace.mk (C) x
  have he : LeftCosetSpace.mk (C) x = LeftCosetSpace.mk (C) q.out := (Quotient.out_eq q).symm
  have hc : q.out.val * x.val⁻¹ ∈ twistedCentralizer (τ) s :=
    (LeftCosetSpace.mk_eq_mk_iff (C) x q.out).mp he
  have heq := twistedConj_left_mul (τ) s ⟨_,hc⟩ x.val
  simp only [inv_mul_cancel_right] at heq
  exact ⟨q,by rw [heq]; exact ht⟩

include hs in
set_option maxHeartbeats 900000 in
theorem radicalAction_bijective :
    Function.Bijective (fun p : Q × C => (act) p.1.out p.2.val) := by
  constructor
  · rintro ⟨q,y⟩ ⟨r,z⟩ (h : (act) q.out y.val = (act) r.out z.val)
    have hq := radicalAction_fibre b I hG hi hν hm hs q.out y
    have hr := radicalAction_fibre b I hG hi hν hm hs r.out z
    rw [h] at hq
    have he := ((jordan F G hG θ).1 _).unique hq hr
    have hc : r.out.val * q.out.val⁻¹ ∈ twistedCentralizer (τ) s := by
      rw [mem_twistedCentralizer]
      calc
        _ = q.out.val * (r.out.val⁻¹ * s * (τ) r.out.val) * ((τ) q.out.val)⁻¹ := by
          rw [map_mul,map_inv]; group
        _ = _ := by rw [← he]; group
    have hqr : q = r := (Quotient.out_eq q).symm.trans
      (((LeftCosetSpace.mk_eq_mk_iff (C) q.out r.out).mpr hc).trans (Quotient.out_eq r))
    subst r
    have hyz : y = z := by
      have hh := congrArg ((act) q.out⁻¹) h
      apply Subtype.ext
      have hi' (w : N) : (act) q.out⁻¹ ((act) q.out w) = w := by
        simpa only [inv_inv] using radicalAction_inv b I hG hi hν hm q.out⁻¹ w
      simpa only [hi'] using hh
    rw [hyz]
  · intro n
    obtain ⟨q,hq⟩ := exists_fibre b I hG hi hν hm hs n
    have hy : (act) q.out⁻¹ n ∈ C := by
      rw [← isSemisimplePart_mul_iff b I hG hi hν hm hs,radicalAction_mul]
      have hh := hq.twistedConj (q.out⁻¹).val
      rw [show (q.out⁻¹).val⁻¹ * (q.out.val⁻¹ * s * (τ) q.out.val) * (τ) (q.out⁻¹).val = s by
        rw [Subgroup.coe_inv,map_inv]
        group] at hh
      exact hh
    exact ⟨(q,⟨_,hy⟩),radicalAction_inv b I hG hi hν hm q.out n⟩

/-- Parametrize the entire rational radical by a left centralizer coset and
an element of the radical centralizer, using one representative for each coset. -/
def radicalEquiv (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (hm : m ∈ M) (hs : IsSemisimplePart θ m s) : (Q × C) ≃ N :=
  Equiv.ofBijective _ (radicalAction_bijective b I hG hi hν hm hs)

theorem radicalEquiv_mul (q : Q) (y : C) :
    (radicalEquiv b I hG hi hν hm hs (q,y)).val * m =
      q.out.val⁻¹ * (y.val.val * m) * (τ) q.out.val :=
  radicalAction_mul b I hG hi hν hm q.out y.val

include hG hi hν hm hs in
/-- Reindex a summable rational row in the parabolic kernel. -/
theorem tsum_radical (f : rationalPoints G → ℂ) (hf : Summable fun n : N => f (n.val * m)) :
    (∑' n : N, f (n.val * m)) =
      ∑' q : Q, ∑' y : C, f (q.out.val⁻¹ * (y.val.val * m) * (τ) q.out.val) := by
  let e := radicalEquiv b I hG hi hν hm hs
  have he : Summable (fun p : Q × C => f ((e p).val * m)) := e.summable_iff.mpr hf
  rw [← e.tsum_eq (fun n : N => f (n.val * m)),he.tsum_prod]
  simp only [e,radicalEquiv_mul]

end Langlands.TraceFormula.GeometricKernel
