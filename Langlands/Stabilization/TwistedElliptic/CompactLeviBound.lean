import Langlands.Stabilization.TwistedElliptic.CompactSplitFactors
import Langlands.Global.AdelicConstantTermTransitivity
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Global.AdelicPositiveImageClosed
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Dynamic.LimitMap
import Langlands.GroupScheme.Rational.StandardCocharacterProof

/-! Projection of bounded twisted conjugates to the rational points of a Levi. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField Opposite
open scoped CategoryTheory.MonObj Pointwise Classical

namespace Langlands.Stabilization.TwistedElliptic.CompactClasses

open GroupScheme Global Global.AdelicGroupPoints TraceFormula.TwistedParabolic
  TraceFormula.GeometricKernel GroupScheme.RealTorusSpace Global.ArthurTruncation Global.ArthurParabolicSpaces
  Global.AdelicSiegelFactors

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "Gₐ" => AdelicGroupPoints F G

omit [NumberField F] in
/-- Restrict an ambient automorphism to a represented stable subgroup. -/
theorem restrict_automorphism {H : GroupScheme (Spec (CommRingCat.of F))}
    {j : H ⟶ G} {A : SubgroupFunctor G} (hj : A.IsRepresentedBy j)
    (θ : G ≅ G) (hA : A = A.comap θ.hom) : ∃ e : H ≅ H, e.hom ≫ j = j ≫ θ.hom := by
  have h : A.comap θ.inv = A := by
    calc
      _ = (A.comap θ.hom).comap θ.inv := congrArg (fun B : SubgroupFunctor G => B.comap θ.inv) hA
      _ = A := by rw [← SubgroupFunctor.comap_comp, θ.inv_hom_id, SubgroupFunctor.comap_id]
  have hj' := hj.comp_iso θ
  rw [h] at hj'
  exact ⟨hj'.isoOfIsRepresentedBy hj, hj'.isoOfIsRepresentedBy_hom_comp hj⟩

variable [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : StandardParabolicFamily F G) (J : StandardIndex F G D.i D.ν)

local notation "P" => D.P J
local notation "M" => D.M J
local notation "U" => D.U J
local notation "pA" => map F P G (D.p J)
local notation "lA" => map F M P (D.l J)
local notation "uA" => map F U P (D.iU J)
local notation "jA" => map F M G (D.l J ≫ D.p J)
local notation "π" => D.leviProjection J
local notation "AdeleBase" => Functor.obj (algSpec (CommRingCat.of F)) (op (CommAlgCat.of F (Adeles F)))

set_option maxHeartbeats 800000 in
/-- Projection eliminates the radical. The two unbounded central factors
combine into a single positive central translation of the rational Levi point. -/
theorem finite_projected (θ : G ≅ G)
    (hL : standardLevi D.i D.ν J.val = (standardLevi D.i D.ν J.val).comap θ.hom)
    {B K Ω : Set Gₐ} (hB : IsCompact B) (hK : IsCompact K) (hΩ : IsCompact Ω) :
    ∃ S : Set (rationalPoints M), S.Finite ∧
      ∀ q q' : AdelicGroupPoints F P, pA q ∈ B → pA q' ∈ B →
      ∀ w ∈ positiveCentre M, ∀ k ∈ K, ∀ m : rationalPoints M, ∀ n : AdelicGroupPoints F U,
        (pA q * jA w * k)⁻¹ * (jA (principal F M m) * pA (uA n)) *
          (pA q' * map F G G θ.hom (jA w) * map F G G θ.hom k) ∈ Ω → m ∈ S := by
  let := D.isClosedImmersion_p J
  have hre : (standardLevi D.i D.ν J.val).IsRepresentedBy (D.l J ≫ D.p J) :=
    ⟨IsClosedSubgroup.mono_overHom ((D.isCompatible J).levi.isClosedSubgroup.comp
      (D.isCompatible J).parabolic.isClosedSubgroup), (D.isCompatible J).levi_eq⟩
  obtain ⟨e, he⟩ := restrict_automorphism hre θ hL
  let f := map F G G θ.hom
  let g := map F M M e.hom
  have hfg (w : AdelicGroupPoints F M) : f (jA w) = jA (g w) := by
    dsimp only [f, g]
    rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, he]
  let B' := π '' (pA ⁻¹' B)
  let C := K * Ω * (f '' K)⁻¹
  let C' := π '' (pA ⁻¹' C)
  have hclosed := isClosedEmbedding_map F P G (D.p J)
  have hB' : IsCompact B' := (hclosed.isCompact_preimage hB).image (π).continuous
  have hC : IsCompact C := (hK.mul hΩ).mul (hK.image f.continuous).inv
  have hC' : IsCompact C' := (hclosed.isCompact_preimage hC).image (π).continuous
  refine ⟨_, finite_principal (D.isCompatible J).levi.isConnectedReductive
    ((hB'.mul hC').mul hB'.inv), ?_⟩
  intro q q' hq hq' w hw k hk m n hx
  let t := principal F M m
  let a := (q * lA w)⁻¹ * (lA t * uA n) * (q' * lA (g w))
  have ha : pA a ∈ C := by
    have hmem := Set.mul_mem_mul (Set.mul_mem_mul hk hx)
      (Set.inv_mem_inv.mpr (show f k ∈ f '' K from ⟨k, hk, rfl⟩))
    change k * ((pA q * jA w * k)⁻¹ * (jA t * pA (uA n)) *
      (pA q' * f (jA w) * f k)) * (f k)⁻¹ ∈ C at hmem
    rw [hfg] at hmem
    convert hmem using 1
    dsimp only [a]
    simp only [map_inv, map_mul, map_comp_apply_of_hom]
    group
  have hgw : g w ∈ positiveCentre M := centre_map e hw
  refine ⟨w⁻¹ * g w, mul_mem (inv_mem hw) hgw, ?_⟩
  have heq : w⁻¹ * g w * t = π q * π a * (π q')⁻¹ := by
    dsimp only [a]
    simp only [map_inv, map_mul, D.leviProjection_levi, D.leviProjection_radical, mul_one,
      mul_inv_rev]
    rw [mul_assoc w⁻¹ (g w) t, ← centre_commutes hgw t, centre_commutes hgw (π q'),
      ← mul_assoc (π q), ← mul_assoc (π q), ← mul_assoc (π q),
      centre_commutes (inv_mem hw) (π q)]
    group
  change w⁻¹ * g w * t ∈ _
  rw [heq]
  exact Set.mul_mem_mul (Set.mul_mem_mul (show π q ∈ B' from ⟨q, hq, rfl⟩)
    (show π a ∈ C' from ⟨a, ha, rfl⟩))
    (Set.inv_mem_inv.mpr (show π q' ∈ B' from ⟨q', hq', rfl⟩))

set_option maxHeartbeats 800000 in
/-- Bound the rational Levi factor on a Siegel set where the roots of the Levi
are bounded above. The lower bounds come from the defining chamber. -/
theorem finite_siegel_levi {K : Subgroup Gₐ}
    (hK : IsIwasawaCompact (Standard.parabolicHom D.i D.ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F D.i D.ν ∅))
    (C : CompactFactors F G (Standard.unipotentScheme D.i D.ν ∅) (Standard.leviScheme D.i D.ν ∅))
    (hC : C.compactSubgroup = K) (θ : G ≅ G)
    (hP : standardParabolic D.i D.ν J.val = (standardParabolic D.i D.ν J.val).comap θ.hom)
    (hL : standardLevi D.i D.ν J.val = (standardLevi D.i D.ν J.val).comap θ.hom)
    (T₁ : V D.T) {Ω : Set Gₐ} (hΩ : IsCompact Ω) (L : ℝ) :
    ∃ S : Set (rationalPoints G), S.Finite ∧
      ∀ y ∈ siegelSet D.maximalSplit hK hρ C (simpleFinset D.ν D.connectedReductive D.maximalSplit) T₁,
      (∀ β ∈ J.val, eval D.T β (height D.maximalSplit hK hρ y) ≤ L) →
      ∀ m ∈ standardLeviPoints D.i D.ν J.val,
      ∀ n ∈ standardUnipotentPoints D.i D.ν J.val,
        y⁻¹ * principal F G (m * n) * map F G G θ.hom y ∈ Ω → m ∈ S := by
  let f := map F G G θ.hom
  obtain ⟨B, hB, hbox⟩ := compact_torus D J (fun β => eval D.T β T₁) L
  let W := compactPrefix F G D.T D.i D.ν (canonicalStandardFactors F G D.T D.i D.ν) C
  have hW : IsCompact W := isCompact_compactPrefix F G D.T D.i D.ν
    (canonicalStandardFactors F G D.T D.i D.ν) C
  obtain ⟨S, hS, hmain⟩ := finite_projected D J θ hL (hW.union (hW.image f.continuous))
    (hB.mul C.compact_compactSubgroup) hΩ
  refine ⟨_, hS.image (fun m : rationalPoints M => m ≫ (D.l J ≫ D.p J).hom.hom), ?_⟩
  intro y hy hyL m hm n hn hΩy
  obtain ⟨n₀, hn₀, m₀, hm₀, a, ha, k, hk, heq, hh⟩ := exists_height_eq_of_mem_siegelSet
    D.connectedReductive D.maximalSplit D.generic hK hρ C hC hy
  have hroot (β : characterLattice D.T) :
      eval D.T β (height D.maximalSplit hK hρ (positiveTorusMap F D.i a)) =
        characterLog F D.T.toGrp a.val β := by
    rw [eval_height_positiveTorusMap]
    rfl
  obtain ⟨w, hw, t, ht, hat⟩ := hbox a (by
    intro β hβ
    have hlo := ha β ((mem_simpleFinset D.connectedReductive D.maximalSplit).mpr (J.property hβ))
    rw [map_sub, hroot, sub_pos] at hlo
    refine ⟨hlo.le, ?_⟩
    rw [← hroot, ← hh]
    exact hyL β hβ)
  let v := map F _ G (Standard.unipotentHom D.i D.ν ∅) n₀ *
    map F _ G (Standard.leviHom D.i D.ν ∅) m₀
  have hv : v ∈ W := ⟨_, ⟨n₀, hn₀, rfl⟩, _, ⟨m₀, hm₀, rfl⟩, rfl⟩
  have hvP : v ∈ (standardParabolic D.i D.ν J.val).carrier AdeleBase := by
    apply (((standardParabolicOrder F G D.connectedReductive D.T D.i D.maximalSplit D.ν
      D.generic).1 ∅ J.val (Set.empty_subset _) J.property).1.mp (Set.empty_subset _)) _
    rw [← (Standard.isRepresentedBy_parabolicHom D.i D.ν ∅).2]
    dsimp only [v]
    rw [← Standard.unipotentToParabolic_comp, ← Standard.leviToParabolic_comp,
      map_comp_apply_of_hom, map_comp_apply_of_hom, ← map_mul]
    exact ⟨_, rfl⟩
  have hfvP : f v ∈ (standardParabolic D.i D.ν J.val).carrier AdeleBase := by
    have hv' := hvP
    rw [hP] at hv'
    exact hv'
  have hp : SubgroupFunctor.range (D.p J) = standardParabolic D.i D.ν J.val :=
    (D.isCompatible J).parabolic_eq
  rw [← hp] at hvP hfvP
  obtain ⟨q, hq⟩ : ∃ q, pA q = v := hvP
  obtain ⟨q', hq'⟩ : ∃ q', pA q' = f v := hfvP
  change m ∈ (standardLevi D.i D.ν J.val).carrier (Over.mk (𝟙 _)) at hm
  change n ∈ (standardUnipotent D.i D.ν J.val).carrier (Over.mk (𝟙 _)) at hn
  have hl : SubgroupFunctor.range (D.l J ≫ D.p J) = standardLevi D.i D.ν J.val :=
    (D.isCompatible J).levi_eq
  rw [← hl] at hm
  rw [← D.range_radical_eq_standardUnipotent J] at hn
  obtain ⟨m', rfl⟩ : ∃ m' : rationalPoints M, m' ≫ (D.l J ≫ D.p J).hom.hom = m := hm
  obtain ⟨n', rfl⟩ : ∃ n' : rationalPoints U, n' ≫ (D.iU J ≫ D.p J).hom.hom = n := hn
  refine ⟨m', hmain q q' (by rw [hq]; exact Or.inl hv)
    (by rw [hq']; exact Or.inr ⟨v, hv, rfl⟩) w hw _ (Set.mul_mem_mul ht hk) m'
    (principal F U n') ?_, rfl⟩
  have hy' : y = v * jA w * (t * k) := by
    rw [← heq, hat]
    dsimp only [v]
    simp only [mul_assoc]
  rw [hy', map_mul (principal F G), principal_comp (D.l J ≫ D.p J) m',
    principal_comp (D.iU J ≫ D.p J) n',
    map_comp_apply_of_hom (f := D.iU J), map_mul (map F G G θ.hom),
    map_mul (map F G G θ.hom)] at hΩy
  rw [hq, hq']
  exact hΩy

end Langlands.Stabilization.TwistedElliptic.CompactClasses
