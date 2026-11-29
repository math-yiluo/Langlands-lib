import Langlands.TraceFormula.RestrictedTensor.Ramification

/-!
# Products of local operators over finitely many places

Work in the setting of `LocalTrace.localProd`: an action `π` of a group `A` on a complex
Hilbert space `E` by norm-preserving operators, homomorphisms `ι p` into `A` from second
countable topological groups `Gv p` with Haar measures and continuous orbit maps, smooth
representations `ρ p` of the `Gv p` whose occurrences separate operators
(`OccurrencesSeparate`), and the ordered product `localProd l z` over a list `l` of places of
the local operators of endomorphisms `z p`. Except in the first item, the operators
`π (ι p g)` and `π (ι q h)` are assumed to commute for `p ≠ q`. Below, `z p`, `z' p` and `e p`
are Hecke operators (`IsHeckeOperator`) for every `p ∈ l`.

* `localProd_commute_of_commute`: an operator commuting with `π (ι p g)` for every `p ∈ l` and
  every `g` commutes with `localProd l z`.
* `localProd_perm`: if `l` has no repetitions and `l'` is a permutation of `l`, then
  `localProd l z = localProd l' z`.
* `localProd_comp_localProd`: if `l` has no repetitions, then
  `localProd l z ∘ localProd l z' = localProd l (z * z')`.
* `localProd_sandwich`: if `l` has no repetitions and `e p = ψ p ⊗ u p` are rank-one Hecke
  endomorphisms, then `localProd l e ∘ ∏_{p ∈ l} π (ι p (y p)) ∘ localProd l e` is the scalar
  `∏_{p ∈ l} ψ p (ρ p (y p) (u p))` times `localProd l e`.
* `localProd_comp_ne_zero`: let the groups `Gv p` moreover be Hausdorff, locally compact and
  totally disconnected, let the `ρ p` be irreducible and admissible, and let `e p = ψ p ⊗ u p`
  be smooth of finite rank (`IsSmoothFiniteRank`) with `ψ p (u p) = 1`, for every `p`. If `l`
  has no repetitions and `X ≠ 0` commutes with `π (ι p g)` for every `p ∈ l` and every `g`, then
  `localProd l e ∘ X ≠ 0`.
-/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula.RestrictedTensor

universe uA uG uE uV uI

section Product

variable {A : Type uA} [Group A]
variable {Pl : Type uI}
variable {Gv : Pl → Type uG} [∀ p, Group (Gv p)] [∀ p, TopologicalSpace (Gv p)]
  [∀ p, IsTopologicalGroup (Gv p)] [∀ p, MeasurableSpace (Gv p)] [∀ p, BorelSpace (Gv p)]
  [∀ p, SecondCountableTopology (Gv p)] (μ : ∀ p, Measure (Gv p)) [∀ p, (μ p).IsHaarMeasure]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (π : A →* (E →L[ℂ] E)) (ι : ∀ p, Gv p →* A)
variable {V : Pl → Type uV} [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
  {ρ : ∀ p, Representation ℂ (Gv p) (V p)}
variable (hπnorm : ∀ a x, ‖π a x‖ = ‖x‖) (hcont : ∀ p x, Continuous fun y => π (ι p y) x)
variable (hρ : ∀ p, IsSmooth (ρ p))
variable (hsep : ∀ p, OccurrencesSeparate π (ι p) (ρ p))
variable (hcomm : ∀ p q, p ≠ q → ∀ g h, π (ι p g) ∘L π (ι q h) = π (ι q h) ∘L π (ι p g))

include hsep in
/-- An operator commuting with the actions of the places of `l` commutes with the product over
`l` of the local operators of Hecke operators `z p`. -/
theorem localProd_commute_of_commute {l : List Pl} {z : ∀ p, Module.End ℂ (V p)}
    (hz : ∀ p ∈ l, IsHeckeOperator (μ p) (ρ p) (hρ p) (z p)) (X : E →L[ℂ] E)
    (hX : ∀ p ∈ l, ∀ g, X ∘L π (ι p g) = π (ι p g) ∘L X) :
    X ∘L localProd μ π ι hπnorm hcont hρ l z = localProd μ π ι hπnorm hcont hρ l z ∘L X := by
  induction l with
  | nil =>
    rw [localProd_nil]
    ext x
    rfl
  | cons p l ih =>
    rw [localProd_cons, ← ContinuousLinearMap.comp_assoc,
      localOperator_commute (μ p) π (ι p) hπnorm (hcont p) (hρ p) (hsep p) (hz p (by simp)) X
        (hX p (by simp)),
      ContinuousLinearMap.comp_assoc,
      ih (fun q hq => hz q (List.mem_cons_of_mem _ hq)) (fun q hq => hX q (List.mem_cons_of_mem _ hq)),
      ← ContinuousLinearMap.comp_assoc]

include hsep hcomm in
/-- The action at a place off the list commutes with the product over the list of the local
operators of Hecke operators `z p`. -/
theorem act_comp_localProd {l : List Pl} {z : ∀ p, Module.End ℂ (V p)}
    (hz : ∀ p ∈ l, IsHeckeOperator (μ p) (ρ p) (hρ p) (z p)) {p : Pl} (hp : p ∉ l)
    (g : Gv p) :
    π (ι p g) ∘L localProd μ π ι hπnorm hcont hρ l z =
      localProd μ π ι hπnorm hcont hρ l z ∘L π (ι p g) :=
  localProd_commute_of_commute μ π ι hπnorm hcont hρ hsep hz _ fun q hq h =>
    hcomm p q (fun h' => hp (h' ▸ hq)) g h

include hsep hcomm in
/-- The product of the local operators of Hecke operators `z p` over a list without repetitions
is invariant under permutations of the list. -/
theorem localProd_perm {l l' : List Pl} (hll' : l.Perm l') (hl : l.Nodup)
    {z : ∀ p, Module.End ℂ (V p)} (hz : ∀ p ∈ l, IsHeckeOperator (μ p) (ρ p) (hρ p) (z p)) :
    localProd μ π ι hπnorm hcont hρ l z = localProd μ π ι hπnorm hcont hρ l' z := by
  unfold localProd
  refine List.Perm.prod_eq' (hll'.map _) ?_
  rw [List.pairwise_map]
  refine (List.Pairwise.and_mem.mp (hl.imp fun h => h)).imp ?_
  rintro p q ⟨hp, hq, hpq⟩
  exact localOperator_commute_of_ne μ π ι hπnorm hcont hρ hsep hcomm hpq (hz p hp) (hz q hq)

include hsep hcomm in
/-- Multiplicativity of the product of local operators over a list without repetitions, for
Hecke operators `z p` and `z' p` at the places of the list. -/
theorem localProd_comp_localProd {l : List Pl} (hl : l.Nodup) {z z' : ∀ p, Module.End ℂ (V p)}
    (hz : ∀ p ∈ l, IsHeckeOperator (μ p) (ρ p) (hρ p) (z p))
    (hz' : ∀ p ∈ l, IsHeckeOperator (μ p) (ρ p) (hρ p) (z' p)) :
    localProd μ π ι hπnorm hcont hρ l z ∘L localProd μ π ι hπnorm hcont hρ l z' =
      localProd μ π ι hπnorm hcont hρ l (fun p => z p * z' p) := by
  induction l with
  | nil =>
    simp only [localProd_nil]
    ext x
    rfl
  | cons p l ih =>
    rw [List.nodup_cons] at hl
    have hzl : ∀ q ∈ l, IsHeckeOperator (μ q) (ρ q) (hρ q) (z q) :=
      fun q hq => hz q (List.mem_cons_of_mem _ hq)
    have hzl' : ∀ q ∈ l, IsHeckeOperator (μ q) (ρ q) (hρ q) (z' q) :=
      fun q hq => hz' q (List.mem_cons_of_mem _ hq)
    rw [localProd_cons, localProd_cons, localProd_cons,
      localOperator_mul (μ p) π (ι p) hπnorm (hcont p) (hρ p) (hsep p) (hz p (by simp))
        (hz' p (by simp)), ← ih hl.2 hzl hzl', ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (localProd μ π ι hπnorm hcont hρ l z),
      ← localOperator_comp_localProd μ π ι hπnorm hcont hρ hsep hcomm hl.1 (hz' p (by simp)) hzl]
    simp only [ContinuousLinearMap.comp_assoc]

include hsep hcomm in
/-- **Sandwich over a list.** Let `l` have no repetitions and let the rank-one endomorphisms
`ψ p ⊗ u p` be Hecke operators for `p ∈ l`. Compressing the product of the actions of points
`y p` at the places of `l` by the product of their local operators gives the scalar
`∏_{p ∈ l} ψ p (ρ p (y p) (u p))` times that product. -/
theorem localProd_sandwich {l : List Pl} (hl : l.Nodup) {ψ : ∀ p, Module.Dual ℂ (V p)}
    {u : ∀ p, V p}
    (he : ∀ p ∈ l, IsHeckeOperator (μ p) (ρ p) (hρ p) ((ψ p).smulRight (u p)))
    (y : ∀ p, Gv p) :
    localProd μ π ι hπnorm hcont hρ l (fun p => (ψ p).smulRight (u p)) *
        ((l.map fun p => π (ι p (y p))).prod *
          localProd μ π ι hπnorm hcont hρ l (fun p => (ψ p).smulRight (u p))) =
      (l.map fun p => ψ p (ρ p (y p) (u p))).prod •
        localProd μ π ι hπnorm hcont hρ l (fun p => (ψ p).smulRight (u p)) := by
  induction l with
  | nil =>
    simp only [localProd_nil, List.map_nil, List.prod_nil, one_mul, one_smul]
  | cons p l ih =>
    rw [List.nodup_cons] at hl
    have hel : ∀ q ∈ l, IsHeckeOperator (μ q) (ρ q) (hρ q) ((ψ q).smulRight (u q)) :=
      fun q hq => he q (List.mem_cons_of_mem _ hq)
    let X := localOperator (μ p) π (ι p) hπnorm (hcont p) (hρ p) ((ψ p).smulRight (u p))
    let L := localProd μ π ι hπnorm hcont hρ l (fun q => (ψ q).smulRight (u q))
    let Pr := (l.map fun q => π (ι q (y q))).prod
    have hLπ : Commute L (π (ι p (y p))) :=
      (act_comp_localProd μ π ι hπnorm hcont hρ hsep hcomm hel hl.1 (y p)).symm
    have hLX : Commute L X :=
      (localOperator_comp_localProd μ π ι hπnorm hcont hρ hsep hcomm hl.1 (he p (by simp))
        hel).symm
    have hPX : Commute Pr X := by
      refine Commute.list_prod_left _ _ fun Z hZ => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hZ
      exact (localOperator_commute (μ p) π (ι p) hπnorm (hcont p) (hρ p) (hsep p)
        (he p (by simp)) _ fun g => hcomm q p (fun h => hl.1 (h ▸ hq)) (y q) g)
    have hsand : X * (π (ι p (y p)) * X) = ψ p (ρ p (y p) (u p)) • X :=
      localOperator_sandwich (μ p) π (ι p) hπnorm (hcont p) (hρ p) (hsep p) (he p (by simp))
        (y p)
    have ih' : L * (Pr * L) = (l.map fun q => ψ q (ρ q (y q) (u q))).prod • L := ih hl.2 hel
    have hcons : localProd μ π ι hπnorm hcont hρ (p :: l) (fun q => (ψ q).smulRight (u q)) =
        X * L := localProd_cons μ π ι hπnorm hcont hρ p l _
    rw [hcons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    change X * L * (π (ι p (y p)) * Pr * (X * L)) = _
    calc X * L * (π (ι p (y p)) * Pr * (X * L))
        = X * (L * (π (ι p (y p)) * (Pr * (X * L)))) := by simp only [mul_assoc]
      _ = X * (π (ι p (y p)) * (L * (Pr * (X * L)))) := by rw [hLπ.left_comm]
      _ = X * (π (ι p (y p)) * (L * (X * (Pr * L)))) := by rw [← mul_assoc Pr, hPX.eq,
          mul_assoc]
      _ = X * (π (ι p (y p)) * (X * (L * (Pr * L)))) := by rw [hLX.left_comm]
      _ = (X * (π (ι p (y p)) * X)) * (L * (Pr * L)) := by simp only [mul_assoc]
      _ = _ := by rw [hsand, ih', smul_mul_smul_comm]

end Product

section Nonvanishing

variable {A : Type uA} [Group A]
variable {Pl : Type uI}
variable {Gv : Pl → Type uG} [∀ p, Group (Gv p)] [∀ p, TopologicalSpace (Gv p)]
  [∀ p, IsTopologicalGroup (Gv p)] [∀ p, MeasurableSpace (Gv p)] [∀ p, BorelSpace (Gv p)]
  [∀ p, SecondCountableTopology (Gv p)] [∀ p, T2Space (Gv p)] [∀ p, LocallyCompactSpace (Gv p)]
  [∀ p, TotallyDisconnectedSpace (Gv p)] (μ : ∀ p, Measure (Gv p)) [∀ p, (μ p).IsHaarMeasure]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (π : A →* (E →L[ℂ] E)) (ι : ∀ p, Gv p →* A)
variable {V : Pl → Type uV} [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
  {ρ : ∀ p, Representation ℂ (Gv p) (V p)}
variable (hπnorm : ∀ a x, ‖π a x‖ = ‖x‖) (hcont : ∀ p x, Continuous fun y => π (ι p y) x)
variable (hρ : ∀ p, IsAdmissible (ρ p)) (hirr : ∀ p, (ρ p).IsIrreducible)
variable (hsep : ∀ p, OccurrencesSeparate π (ι p) (ρ p))
variable (hcomm : ∀ p q, p ≠ q → ∀ g h, π (ι p g) ∘L π (ι q h) = π (ι q h) ∘L π (ι p g))

include hirr hsep hcomm in
/-- **Nonvanishing.** Let the `ρ p` be irreducible and admissible with separating occurrences,
and let `l` have no repetitions. The product over `l` of the local operators of smooth
finite-rank endomorphisms `ψ p ⊗ u p` with `ψ p (u p) = 1` does not annihilate the range of a
nonzero operator that commutes with the actions of the places of the list. -/
theorem localProd_comp_ne_zero {l : List Pl} (hl : l.Nodup) {ψ : ∀ p, Module.Dual ℂ (V p)}
    {u : ∀ p, V p} (hψu : ∀ p, ψ p (u p) = 1)
    (he : ∀ p, IsSmoothFiniteRank (ρ p) ((ψ p).smulRight (u p))) (X : E →L[ℂ] E)
    (hX : ∀ p ∈ l, ∀ g, X ∘L π (ι p g) = π (ι p g) ∘L X) (hX0 : X ≠ 0) :
    localProd μ π ι hπnorm hcont (fun p => (hρ p).1) l (fun p => (ψ p).smulRight (u p)) ∘L X ≠
      0 := by
  have hH : ∀ p, IsHeckeOperator (μ p) (ρ p) (hρ p).1 ((ψ p).smulRight (u p)) := fun p =>
    isHeckeOperator_of_isSmoothFiniteRank (μ p) (hρ p) (hirr p) (he p)
  induction l with
  | nil =>
    rw [localProd_nil]
    intro h
    apply hX0
    ext x
    exact congrArg (fun T : E →L[ℂ] E => T x) h
  | cons p l ih =>
    rw [List.nodup_cons] at hl
    have ih' := ih hl.2 fun q hq => hX q (List.mem_cons_of_mem _ hq)
    rw [localProd_cons, ContinuousLinearMap.comp_assoc]
    intro h
    apply ih'
    refine eq_zero_of_localOperator_comp_eq_zero (μ p) π (ι p) hπnorm (hcont p) (hρ p)
      (hsep p) (hψu p) (he p) (hirr p) _ (fun g => ?_) h
    rw [ContinuousLinearMap.comp_assoc, hX p (by simp) g, ← ContinuousLinearMap.comp_assoc,
      ← act_comp_localProd μ π ι hπnorm hcont (fun q => (hρ q).1) hsep hcomm
        (fun q _ => hH q) hl.1 g, ContinuousLinearMap.comp_assoc]

end Nonvanishing

end Langlands.TraceFormula.RestrictedTensor
