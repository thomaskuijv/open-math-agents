import OMAStatements.S_mo_370185
-- Problem: Forcing, constructibility, and random functions
-- Upstream: formal-conjectures statements/mo-370185.lean:0 (declaration OMA.S_mo_370185.main)
-- Credit: @thomaskuijv

/-
Proof idea. For each k, the set zeroBlock k of conditions p containing a block of zeros
f(m) = f(m+1) = ... = f(2m+k) = 0 starting at some point m of the domain of p is dense (extend
p by such a block beyond its domain) and primitive recursive, so it belongs to the family.
A generic filter of finite restrictions of f meets it, hence f vanishes on such a block for
some m. By the union bound this happens with probability at most the sum over m of
2^-(m+k+1), which is 2^-k. Letting k grow, the probability of genericity is 0.
-/

namespace OMA.P_mo_370185

open OMA.S_mo_370185 MeasureTheory Filter Topology

/-- Conditions containing a block of zeros at `x.1, x.1 + 1, ..., 2 * x.1 + k` for some
point `x.1` of their domain. -/
def zeroBlock (k : ℕ) : Set Cond :=
  {p | ∃ x ∈ p.graph, ∀ j ∈ List.range (x.1 + k + 1), (x.1 + j, false) ∈ p.graph}

theorem primrec_mem : PrimrecRel (fun (l : List (ℕ × Bool)) (a : ℕ × Bool) => a ∈ l) :=
  (PrimrecRel.exists_mem_list (Primrec.eq (α := ℕ × Bool))).of_eq (fun l a => by simp)

theorem primrec_block (k : ℕ) :
    PrimrecPred (fun l : List (ℕ × Bool) =>
      ∃ x ∈ l, ∀ j ∈ List.range (x.1 + k + 1), (x.1 + j, false) ∈ l) := by
  have h1 : PrimrecRel (fun (j : ℕ) (y : (ℕ × Bool) × List (ℕ × Bool)) =>
      (y.1.1 + j, false) ∈ y.2) :=
    primrec_mem.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.pair (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        Primrec.fst) (Primrec.const false))
  have h2 := PrimrecRel.forall_mem_list h1
  have h3 : PrimrecRel (fun (x : ℕ × Bool) (l : List (ℕ × Bool)) =>
      ∀ j ∈ List.range (x.1 + k + 1), (x.1 + j, false) ∈ l) :=
    h2.comp (Primrec.list_range.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.fst.comp Primrec.fst) (Primrec.const k)) (Primrec.const 1))) Primrec.id
  have h4 := PrimrecRel.exists_mem_list h3
  exact h4.comp Primrec.id Primrec.id

theorem isPrimrecSet_zeroBlock (k : ℕ) : IsPrimrecSet (zeroBlock k) := by
  refine ⟨fun l => decide (∃ x ∈ l, ∀ j ∈ List.range (x.1 + k + 1), (x.1 + j, false) ∈ l),
    (primrec_block k).decide, ?_⟩
  intro l p hl
  rw [decide_eq_true_iff]
  show _ ↔ ∃ x ∈ p.graph, ∀ j ∈ List.range (x.1 + k + 1), (x.1 + j, false) ∈ p.graph
  simp only [← hl, List.mem_toFinset]

theorem isDense_zeroBlock (k : ℕ) : IsDense (zeroBlock k) := by
  intro p
  set N := p.graph.sup (fun x => x.1) + 1 with hN
  let B : Finset (ℕ × Bool) := (Finset.range (N + k + 1)).image (fun j => (N + j, false))
  have hlt : ∀ x ∈ p.graph, x.1 < N := fun x hx =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun x : ℕ × Bool => x.1) hx)
  have hB : ∀ x ∈ B, N ≤ x.1 ∧ x.2 = false := by
    intro x hx
    simp only [B, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨j, _, rfl⟩ := hx
    exact ⟨Nat.le_add_right _ _, rfl⟩
  refine ⟨⟨p.graph ∪ B, ?_⟩, ?_, Finset.subset_union_left⟩
  · intro n b c hb hc
    rw [Finset.mem_union] at hb hc
    rcases hb with hb | hb <;> rcases hc with hc | hc
    · exact p.functional n b c hb hc
    · exact absurd (hlt _ hb) (not_lt.2 (hB _ hc).1)
    · exact absurd (hlt _ hc) (not_lt.2 (hB _ hb).1)
    · exact ((hB _ hb).2).trans ((hB _ hc).2).symm
  · refine ⟨(N, false), ?_, ?_⟩
    · apply Finset.mem_union_right
      simp only [B, Finset.mem_image, Finset.mem_range]
      exact ⟨0, by omega, by simp⟩
    · intro j hj
      apply Finset.mem_union_right
      simp only [B, Finset.mem_image, Finset.mem_range]
      rw [List.mem_range] at hj
      exact ⟨j, hj, rfl⟩

theorem measure_block (m k : ℕ) :
    Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)
      (Set.pi (↑(Finset.Ico m (m + (m + k + 1)))) (fun _ => ({false} : Set Bool)))
      = 2⁻¹ ^ (m + k + 1) := by
  rw [Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  simp

theorem main_aux (𝓜 : Set (Set Cond)) (h𝓜 : ∀ D : Set Cond, IsPrimrecSet D → D ∈ 𝓜) :
    Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)
      {f : ℕ → Bool | IsGenericOver 𝓜 (restrictions f)} = 0 := by
  set μ := Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure) with hμ
  set S := {f : ℕ → Bool | IsGenericOver 𝓜 (restrictions f)} with hS
  have key : ∀ k : ℕ, μ S ≤ 2⁻¹ ^ k := by
    intro k
    have hsub : S ⊆ ⋃ m : ℕ,
        Set.pi (↑(Finset.Ico m (m + (m + k + 1)))) (fun _ => ({false} : Set Bool)) := by
      intro f hf
      obtain ⟨p, hpD, hpG⟩ :=
        hf.2 (zeroBlock k) (h𝓜 _ (isPrimrecSet_zeroBlock k)) (isDense_zeroBlock k)
      obtain ⟨x, hx, hblock⟩ := hpD
      refine Set.mem_iUnion.2 ⟨x.1, ?_⟩
      intro i hi
      rw [Finset.coe_Ico, Set.mem_Ico] at hi
      have hj : i - x.1 ∈ List.range (x.1 + k + 1) := by
        rw [List.mem_range]; omega
      have hmem := hblock _ hj
      have h' := hpG _ hmem
      have e : x.1 + (i - x.1) = i := by omega
      simp only [e] at h'
      rw [Set.mem_singleton_iff]
      exact h'
    calc μ S ≤ μ (⋃ m : ℕ,
          Set.pi (↑(Finset.Ico m (m + (m + k + 1)))) (fun _ => ({false} : Set Bool))) :=
          measure_mono hsub
      _ ≤ ∑' m : ℕ, μ (Set.pi (↑(Finset.Ico m (m + (m + k + 1))))
            (fun _ => ({false} : Set Bool))) := measure_iUnion_le _
      _ = ∑' m : ℕ, (2⁻¹ : ENNReal) ^ (m + k + 1) := by
          refine tsum_congr (fun m => ?_)
          exact measure_block m k
      _ = 2⁻¹ ^ k := by
          have e : ∀ m : ℕ, (2⁻¹ : ENNReal) ^ (m + k + 1) = 2⁻¹ ^ (k + 1) * 2⁻¹ ^ m := by
            intro m; ring
          simp_rw [e]
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
            pow_succ, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            mul_one]
  have hlim : Tendsto (fun k : ℕ => (2⁻¹ : ENNReal) ^ k) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_iff.2 (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)
  exact le_antisymm (ge_of_tendsto' hlim key) bot_le

end OMA.P_mo_370185

theorem OMA.solution : type_of% @OMA.S_mo_370185.main := by
  intro 𝓜 h𝓜
  exact OMA.P_mo_370185.main_aux 𝓜 h𝓜
