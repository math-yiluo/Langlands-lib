import Langlands.TraceFormula.GeometricKernel.Expansion
import Langlands.TraceFormula.TwistedParabolic.CutoffProof
import Langlands.Global.ArthurTruncationExpansion

/-! # Regrouping the geometric diagonal by the ordinary lower parabolic: the proof -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation AdelicSiegelFactors TwistedParabolic

namespace ExpansionProof

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T}

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => rationalSubgroup F G

/-- The rational image `parabolic` is the subgroup `parabolicRationalImage` of Arthur's
truncation. -/
theorem mem_parabolic_iff (J : Set (characterLattice T)) (t : A) :
    t ∈ parabolic i ν J ↔ t ∈ parabolicRationalImage (Standard.parabolicHom i ν J) := by
  rw [ArthurTruncation.mem_parabolicRationalImage_iff, rationalImage_eq_map]
  rfl

/-- `P_1(F) ⊆ P(F)` for standard `P_1 ⊆ P`, for the subgroups `parabolic`. -/
theorem parabolic_mono (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) {J₁ J₂ : Set (characterLattice T)} (h : J₁ ⊆ J₂)
    (h₂ : J₂ ⊆ simpleRelativeRoots i ν) : parabolic i ν J₁ ≤ parabolic i ν J₂ :=
  fun _ ht => (mem_parabolic_iff _ _).mpr
    (parabolicRationalImage_mono hG hi hν h h₂ ((mem_parabolic_iff _ _).mp ht))

variable [Mono i.hom.hom.left]

/-- The twisted strict cutoff of `I` is invariant under left translation by the rational
points of the ordinary parabolic with Levi roots `roots σ I`. -/
theorem twistedTauHat_mul_left (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
    {K : Subgroup A} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (σ : Equiv.Perm (simpleRelativeRoots i ν)) (I : Index σ) {t : A}
    (ht : t ∈ parabolic i ν (roots σ I)) (p : V T) (y : A) :
    tauHat hG hi D σ I (height hi hK hρ (t * y) - p) =
      tauHat hG hi D σ I (height hi hK hρ y - p) := by
  have hd := Idempotence.height_sub_mem_span hG hi hν D hK hρ (roots_subset σ I)
    ((mem_parabolic_iff _ _).mp ht) y
  have he := project_eq_zero_of_mem_corootSpan hG hi D hν σ I hd
  rw [map_sub, sub_eq_zero] at he
  unfold tauHat
  rw [map_sub, map_sub, he]

/-- For an integer family of finite support, the complex sum is the cast of the integer sum. -/
theorem cast_tsum_int_of_finite_support {I : Type*} {a : I → ℤ}
    (ha : (Function.support a).Finite) : (∑' j, (a j : ℂ)) = ((∑' j, a j : ℤ) : ℂ) := by
  classical
  have hz (j : I) (hj : j ∉ ha.toFinset) : a j = 0 := by simpa using hj
  rw [tsum_eq_sum (s := ha.toFinset) (fun j hj => by simp [hz j hj]),
    tsum_eq_sum (s := ha.toFinset) hz, Int.cast_sum]

variable [LocallyOfFiniteType G.X.hom]

/-- One parabolic term of the geometric diagonal, after inserting the relative partition
on `Q(F) \ P(F)` and regrouping, is a sum over the ordinary `Q ⊆ P` of sums on
`Q(F) \ G(F)`. -/
theorem parabolicDiagonal_eq_relativeSum (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (D : RelativeRootReflectionData i) {K : Subgroup A}
    (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
    (T₁ p : V T) (J : Set (characterLattice T)) (S : Finset (characterLattice T))
    (hSJ : (S : Set (characterLattice T)) = J) (hS : S ⊆ simpleFinset ν hG hi)
    (cut : A → ℂ) (Kd : A → A → ℂ) (x : A)
    (hcut : ∀ t ∈ parabolic i ν J, ∀ y, cut (t * y) = cut y)
    (hKd : ∀ t ∈ parabolic i ν J, ∀ y, Kd (t * y) (t * y) = Kd y y)
    (hfin : (Function.support fun c : LeftCosetSpace ((parabolic i ν J).subgroupOf Γ) =>
      cut ((c.out : Γ).val * x)).Finite)
    (hpart : ∀ S' ∈ (simpleFinset ν hG hi).powerset, ∀ y : A,
      (∀ R ∈ S'.powerset, (Function.support (fun d : RelativeCosets (F := F) (i := i) (ν := ν)
        (R : Set (characterLattice T)) (S' : Set (characterLattice T)) =>
          relativePartitionCoefficient hG hi D hK hρ C T₁ p R S'
            ((((Quotient.out d : parabolicRationalSubgroup F
              (Standard.parabolicHom i ν (S' : Set (characterLattice T)))) : Γ) : A) * y))).Finite) ∧
      ∑ R ∈ S'.powerset, ∑' d : RelativeCosets (F := F) (i := i) (ν := ν)
        (R : Set (characterLattice T)) (S' : Set (characterLattice T)),
          relativePartitionCoefficient hG hi D hK hρ C T₁ p R S'
            ((((Quotient.out d : parabolicRationalSubgroup F
              (Standard.parabolicHom i ν (S' : Set (characterLattice T)))) : Γ) : A) * y) = 1) :
    let g := fun (R : Finset (characterLattice T)) (y : A) =>
      (relativePartitionCoefficient hG hi D hK hρ C T₁ p R S y : ℂ) * (cut y * Kd y y)
    (∀ R ⊆ S, (Function.support fun δ : LeftCosetSpace
      ((parabolic i ν (R : Set (characterLattice T))).subgroupOf Γ) =>
        g R ((δ.out : Γ).val * x)).Finite) ∧
    parabolicDiagonal Γ (parabolic i ν J) cut Kd x =
      ∑ R ∈ S.powerset, ∑' δ : LeftCosetSpace
        ((parabolic i ν (R : Set (characterLattice T))).subgroupOf Γ), g R ((δ.out : Γ).val * x) := by
  classical
  subst hSJ
  intro g
  let Δ := simpleFinset ν hG hi
  have hsimple {S' : Finset (characterLattice T)} (h : S' ⊆ Δ) :
      (S' : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν :=
    fun _ ha => (mem_simpleFinset hG hi).mp (h ha)
  let P : Finset (characterLattice T) → Subgroup Γ := fun R =>
    parabolicRationalSubgroup F (Standard.parabolicHom i ν (R : Set (characterLattice T)))
  let a : Finset (characterLattice T) → Γ → ℂ := fun R q =>
    if R = S then cut ((q : A) * x) * Kd ((q : A) * x) ((q : A) * x) else 0
  let b : Finset (characterLattice T) → Finset (characterLattice T) → Γ → ℂ := fun R S' q =>
    (relativePartitionCoefficient hG hi D hK hρ C T₁ p R S' ((q : A) * x) : ℂ)
  have hle (R S' : Finset (characterLattice T)) (hRS : R ⊆ S') (hS' : S' ⊆ Δ) : P R ≤ P S' := by
    intro q hq
    rw [mem_parabolicRationalSubgroup_iff_mem_parabolicRationalImage] at hq ⊢
    exact parabolicRationalImage_mono hG hi hν (show (R : Set (characterLattice T)) ⊆ S' from hRS)
      (hsimple hS') hq
  have ha (S' : Finset (characterLattice T)) (_ : S' ⊆ Δ) (q : Γ) (hq : q ∈ P S') (y : Γ) :
      a S' (q * y) = a S' y := by
    dsimp only [a]
    split_ifs with h
    · subst h
      have hq' : (q : A) ∈ parabolic i ν (S' : Set (characterLattice T)) := hq
      rw [Subgroup.coe_mul, mul_assoc, hcut _ hq', hKd _ hq']
    · rfl
  have hb (S' : Finset (characterLattice T)) (hS' : S' ⊆ Δ) (R : Finset (characterLattice T))
      (hR : R ⊆ S') (q : Γ) (hq : q ∈ P R) (y : Γ) : b R S' (q * y) = b R S' y := by
    have hq' := (mem_parabolicRationalSubgroup_iff_mem_parabolicRationalImage _).mp hq
    dsimp only [b, relativePartitionCoefficient]
    rw [Subgroup.coe_mul, mul_assoc (q : A) (y : A) x,
      siegelIndicator_mul_left hG hi D hK hρ C T₁ p R hq',
      tau_height_mul_left parabolicSpacesComparison hG hi hν D hK hρ p _
        (hsimple (hR.trans hS')) hq']
  have hfa (S' : Finset (characterLattice T)) (_ : S' ⊆ Δ) :
      (Function.support (fun c : Quotient (QuotientGroup.rightRel (P S')) =>
        a S' (Quotient.out c))).Finite := by
    by_cases h : S' = S
    · subst h
      refine hfin.subset fun c hc hz => hc ?_
      change cut ((c.out : Γ).val * x) = 0 at hz
      simp only [a, ↓reduceIte]
      change cut ((c.out : Γ).val * x) * _ = 0
      rw [hz, zero_mul]
    · simp [a, h]
  have hp (S' : Finset (characterLattice T)) (hS' : S' ⊆ Δ) (c : Quotient (QuotientGroup.rightRel (P S'))) :
      (∀ R ⊆ S', (Function.support (fun d : Quotient (QuotientGroup.rightRel ((P R).subgroupOf (P S'))) =>
        b R S' ((Quotient.out d : P S').val * Quotient.out c))).Finite) ∧
      ∑ R ∈ S'.powerset, ∑' d : Quotient (QuotientGroup.rightRel ((P R).subgroupOf (P S'))),
        b R S' ((Quotient.out d : P S').val * Quotient.out c) = 1 := by
    obtain ⟨hf, he⟩ := hpart S' (Finset.mem_powerset.mpr hS') (((Quotient.out c : Γ) : A) * x)
    refine ⟨fun R hR => (hf R (Finset.mem_powerset.mpr hR)).subset (fun d hd hz => hd ?_), ?_⟩
    · change relativePartitionCoefficient hG hi D hK hρ C T₁ p R S'
        ((((Quotient.out d : P S') : Γ) : A) * (((Quotient.out c : Γ) : A) * x)) = 0 at hz
      simp [b, Subgroup.coe_mul, mul_assoc, hz]
    have hcast := congrArg (fun k : ℤ => (k : ℂ)) he
    rw [Int.cast_sum, Int.cast_one] at hcast
    refine (Finset.sum_congr rfl (fun R hR => ?_)).trans hcast
    simpa only [b, Subgroup.coe_mul, mul_assoc] using cast_tsum_int_of_finite_support (hf R hR)
  obtain ⟨hsupp, heq⟩ := rightCosetPartitionRegrouping _ Γ Δ P a b hle ha hb hfa hp
  have hterm (R : Finset (characterLattice T)) (c : Quotient (QuotientGroup.rightRel (P R))) :
      a S (Quotient.out c) * b R S (Quotient.out c) = g R ((c.out : Γ).val * x) := by
    simp only [a, b, g, ↓reduceIte]
    ring
  refine ⟨fun R hR => ?_, ?_⟩
  · have h := hsupp S hS R hR
    simp only [hterm] at h
    exact h
  calc
    _ = ∑' c : Quotient (QuotientGroup.rightRel (P S)), a S (Quotient.out c) := by
      unfold parabolicDiagonal
      exact tsum_congr fun c => by simp only [a, ↓reduceIte]; rfl
    _ = ∑ S' ∈ Δ.powerset, ∑' c : Quotient (QuotientGroup.rightRel (P S')), a S' (Quotient.out c) := by
      refine (Finset.sum_eq_single_of_mem (f := fun S' => ∑' c : Quotient (QuotientGroup.rightRel (P S')),
        a S' (Quotient.out c)) S (Finset.mem_powerset.mpr hS) fun S' _ hne => ?_).symm
      simp [a, hne]
    _ = _ := heq
    _ = ∑ R ∈ Δ.powerset, if R ⊆ S then
          ∑' c : Quotient (QuotientGroup.rightRel (P R)), a S (Quotient.out c) * b R S (Quotient.out c)
        else 0 := by
      refine Finset.sum_congr rfl fun R _ => ?_
      split_ifs with hRS
      · refine Finset.sum_eq_single_of_mem S
          (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, hRS⟩) fun S' _ hne => ?_
        simp [a, hne]
      · refine Finset.sum_eq_zero fun S' hS' => ?_
        have hne : S' ≠ S := fun he => hRS (he ▸ (Finset.mem_filter.mp hS').2)
        simp [a, hne]
    _ = _ := by
      rw [← Finset.sum_filter]
      have hfilter : Δ.powerset.filter (· ⊆ S) = S.powerset := by
        ext R
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h => h.2, fun h => ⟨h.trans hS, h⟩⟩
      rw [hfilter]
      exact Finset.sum_congr rfl fun R _ => tsum_congr fun c => hterm R c

end ExpansionProof

open ExpansionProof in
/-- The relative partition expansion of the geometric diagonal: invariance of each relative
summand, finite support on the rational cosets at each point, and the regrouped identity. -/
theorem expansion : ExpansionStatement := by
  intro hcb F _ _ G _ _ hG T i _ hi ν hν D θ b K hK hρ C T₁ hCK hcov hrel
  classical
  intro A Γ L
  obtain ⟨c₀, hc₀⟩ := hrel C T₁ hCK hcov
  refine ⟨c₀ + 1, fun p hp ω f s hker => ?_⟩
  have hpart := hc₀ p fun β hβ => by linarith [hp β hβ]
  let := indices hG hi b.perm
  let Δ := simpleFinset ν hG hi
  -- The ordinary Levi roots of each twisted index, as a subset of `Δ`.
  let SI : Index b.perm → Finset (characterLattice T) := fun I => Δ.filter (· ∈ roots b.perm I)
  have hSI (I : Index b.perm) : (SI I : Set (characterLattice T)) = roots b.perm I := by
    ext a
    simp only [SI, Finset.coe_filter, Set.mem_ofPred_eq, Δ, mem_simpleFinset]
    exact ⟨fun h => h.2, fun h => ⟨roots_subset _ _ h, h⟩⟩
  have hSIΔ (I : Index b.perm) : SI I ⊆ Δ := Finset.filter_subset _ _
  let cut : Index b.perm → A → ℂ := fun I y =>
    (tauHat hG hi D b.perm I (height hi hK hρ y - p) : ℂ)
  let ker : Index b.perm → A → A → ℂ := fun I => kernel i ν hG (roots b.perm I) θ ω f s
  let g : Index b.perm → Finset (characterLattice T) → A → ℂ := fun I R y =>
    (relativePartitionCoefficient hG hi D hK hρ C T₁ p R (SI I) y : ℂ) * (cut I y * ker I y y)
  -- Finite support of the twisted cutoff on `P(F) \ G(F)`, from the bound on the compact `{x}`.
  have hfinI (I : Index b.perm) (x : A) : (Function.support fun c : LeftCosetSpace
      ((parabolic i ν (roots b.perm I)).subgroupOf Γ) => cut I ((c.out : Γ).val * x)).Finite := by
    obtain ⟨-, -, -, h⟩ := hcb F G hG T i hi ν hν D b.perm I K hK hρ p
    exact (h {x} isCompact_singleton).subset fun c hc => ⟨x, rfl, hc⟩
  have hPD (I : Index b.perm) (x : A) := parabolicDiagonal_eq_relativeSum hG hi hν D hK hρ C T₁ p
    (roots b.perm I) (SI I) (hSI I) (hSIΔ I) (cut I) (ker I) x
    (fun t ht y => congrArg (fun k : ℤ => (k : ℂ))
      (twistedTauHat_mul_left hG hi hν D hK hρ b.perm I ht p y))
    (hker I) (hfinI I x) hpart
  intro W
  -- The relative summand above `Q` is the sum of the regrouped terms of the `P ⊇ Q`.
  have hW (Q : Finset (characterLattice T)) (y : A) :
      W Q y = ∑ I, if Q ⊆ SI I then (-1 : ℂ) ^ exponent b.perm I * g I Q y else 0 := by
    simp only [W, relativeKernel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases h : Q ⊆ SI I
    · have h' : (Q : Set (characterLattice T)) ⊆ roots b.perm I := by
        rw [← hSI I, Finset.coe_subset]; exact h
      simp only [relativeCoefficient, h, h', ↓reduceIte, g, relativePartitionCoefficient, cut,
        ker, hSI I]
      push_cast
      ring
    · have h' : ¬ (Q : Set (characterLattice T)) ⊆ roots b.perm I := by
        rw [← hSI I, Finset.coe_subset]; exact h
      simp only [relativeCoefficient, h, h', ↓reduceIte, Int.cast_zero, mul_zero, zero_mul]
  -- Each regrouped term above `Q` is left `Q(F)`-invariant.
  have hg_inv (I : Index b.perm) (Q : Finset (characterLattice T)) (hQ : Q ⊆ SI I) (t : A)
      (ht : t ∈ parabolic i ν Q) (y : A) : g I Q (t * y) = g I Q y := by
    have ht' := (mem_parabolic_iff _ _).mp ht
    have htI : t ∈ parabolic i ν (roots b.perm I) :=
      parabolic_mono hG hi hν (by rw [← hSI I, Finset.coe_subset]; exact hQ)
        (roots_subset _ _) ht
    simp only [g, cut, ker, relativePartitionCoefficient]
    rw [siegelIndicator_mul_left hG hi D hK hρ C T₁ p Q ht',
      tau_height_mul_left parabolicSpacesComparison hG hi hν D hK hρ p _
        (fun a ha => (mem_simpleFinset hG hi).mp (hSIΔ I (hQ ha))) ht',
      twistedTauHat_mul_left hG hi hν D hK hρ b.perm I htI p y, hker I t htI y]
  refine ⟨fun Q _ t ht y => ?_, fun x => ?_⟩
  · rw [hW Q (t * y), hW Q y]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hQ : Q ⊆ SI I
    · simp only [hQ, ↓reduceIte, hg_inv I Q hQ t ht y]
    · simp only [hQ, ↓reduceIte]
  intro R
  have hRfin (Q : Finset (characterLattice T)) (I : Index b.perm) :
      (Function.support fun δ : LeftCosetSpace ((parabolic i ν Q).subgroupOf Γ) =>
        if Q ⊆ SI I then (-1 : ℂ) ^ exponent b.perm I * g I Q ((δ.out : Γ).val * x)
        else 0).Finite := by
    by_cases h : Q ⊆ SI I
    · refine ((hPD I x).1 Q h).subset fun δ hδ hz => hδ ?_
      simp only [h, ↓reduceIte]
      rw [show g I Q ((δ.out : Γ).val * x) = 0 from hz, mul_zero]
    · simp only [h, ↓reduceIte]
      exact Set.finite_empty.subset fun _ hδ => (hδ rfl).elim
  refine ⟨fun Q _ => ?_, ?_⟩
  · have hfun : R Q = fun δ => ∑ I, if Q ⊆ SI I then
        (-1 : ℂ) ^ exponent b.perm I * g I Q ((δ.out : Γ).val * x) else 0 :=
      funext fun δ => hW Q _
    rw [hfun]
    exact (Set.Finite.biUnion Finset.univ.finite_toSet fun I _ => hRfin Q I).subset
      (Finset.support_sum _ _)
  calc diagonal hG hi D b hK hρ p ω f s x
      = ∑ I, (-1 : ℂ) ^ exponent b.perm I *
          parabolicDiagonal Γ (parabolic i ν (roots b.perm I)) (cut I) (ker I) x := rfl
    _ = ∑ I, ∑ Q ∈ L, if Q ⊆ SI I then (-1 : ℂ) ^ exponent b.perm I *
          ∑' δ : LeftCosetSpace ((parabolic i ν Q).subgroupOf Γ), g I Q ((δ.out : Γ).val * x)
        else 0 := by
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [(hPD I x).2, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun Q hQ => ?_).trans
        (Finset.sum_subset (Finset.powerset_mono.mpr (hSIΔ I)) fun Q _ hQ => ?_)
      · exact (ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_powerset.mp hQ))).symm
      · exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hQ (Finset.mem_powerset.mpr h))
    _ = ∑ Q ∈ L, ∑ I, if Q ⊆ SI I then (-1 : ℂ) ^ exponent b.perm I *
          ∑' δ : LeftCosetSpace ((parabolic i ν Q).subgroupOf Γ), g I Q ((δ.out : Γ).val * x)
        else 0 := Finset.sum_comm
    _ = ∑ Q ∈ L, ∑' δ, R Q δ := by
      refine Finset.sum_congr rfl fun Q _ => ?_
      symm
      calc ∑' δ, R Q δ
          = ∑' δ : LeftCosetSpace ((parabolic i ν Q).subgroupOf Γ), ∑ I,
              (if Q ⊆ SI I then (-1 : ℂ) ^ exponent b.perm I * g I Q ((δ.out : Γ).val * x)
              else 0) := tsum_congr fun δ => hW Q _
        _ = ∑ I, ∑' δ : LeftCosetSpace ((parabolic i ν Q).subgroupOf Γ),
              (if Q ⊆ SI I then (-1 : ℂ) ^ exponent b.perm I * g I Q ((δ.out : Γ).val * x)
              else 0) :=
            Summable.tsum_finsetSum fun I _ => summable_of_hasFiniteSupport (hRfin Q I)
        _ = _ := Finset.sum_congr rfl fun I _ => by
          by_cases h : Q ⊆ SI I
          · simp only [h, ↓reduceIte, tsum_mul_left]
          · simp only [h, ↓reduceIte, tsum_zero]

end Langlands.TraceFormula.GeometricKernel.Adelic
