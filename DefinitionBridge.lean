/- Copyright 2026 Rahil Banthia. Apache-2.0.
AI-assisted proof adaptation and public-module packaging.
Reused definitions and mathematical sources are credited in NOTICE. -/
module

public import Erdos696.Defs
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Nat.Find

@[expose] public section

/- The following three definitions are copied verbatim from FormalConjectures
696 at 7db2ea3b91bfbd0ab620215163e6c488bbb916d5, Apache-2.0.
They coexist with the upstream hChain/HChain definitions; neither is replaced. -/
namespace Erdos696

def ValidChain (n : ℕ) (P : ℕ → Prop) (s : List ℕ) : Prop :=
  s.IsChain (fun a b => a < b ∧ b ≡ 1 [MOD a]) ∧ ∀ d ∈ s, d ∣ n ∧ P d

open Classical in
noncomputable def h (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => ∃ s : List ℕ, s.length = k ∧ ValidChain n Nat.Prime s) n

open Classical in
noncomputable def H (n : ℕ) : ℕ :=
  Nat.findGreatest
    (fun k => ∃ s : List ℕ, s.length = k ∧ ValidChain n (fun _ => True) s) n

theorem chain_iff_pairwise_adjacent (s : List ℕ) :
    s.IsChain (fun a b => a < b ∧ Nat.ModEq a b 1) ↔
      s.Pairwise (· < ·) ∧
        (∀ i : Fin s.length, ∀ hi : i.val + 1 < s.length,
          Nat.ModEq (s.get i) (s.get ⟨i.val + 1, hi⟩) 1) := by
  constructor
  · intro hc
    refine ⟨(hc.imp (fun _ _ hh => hh.1)).pairwise, ?_⟩
    intro i hi
    simpa only [List.get_eq_getElem] using (hc.getElem i.val hi).2
  · rintro ⟨hp, hm⟩
    apply List.isChain_iff_getElem.mpr
    intro i hi
    refine ⟨(List.isChain_iff_pairwise.mpr hp).getElem i hi, ?_⟩
    simpa only [List.get_eq_getElem] using hm ⟨i, by omega⟩ hi

theorem prime_chain_iff_valid (n : ℕ) (s : List ℕ) :
    IsPrimeChain n s ↔ ValidChain n Nat.Prime s := by
  constructor
  · rintro ⟨hp, hpair, hmod⟩
    refine ⟨(chain_iff_pairwise_adjacent s).mpr ⟨hpair, ?_⟩, ?_⟩
    · intro i hi
      have hprime := (hp (s.get i) (List.get_mem s i)).1
      change s.get ⟨i.val+1, hi⟩ % s.get i = 1 % s.get i
      rw [Nat.mod_eq_of_lt hprime.one_lt]
      exact hmod i hi
    · intro d hd
      exact ⟨(hp d hd).2, (hp d hd).1⟩
  · rintro ⟨hc, hd⟩
    obtain ⟨hpair, hmod⟩ := (chain_iff_pairwise_adjacent s).mp hc
    refine ⟨fun d hmem => ⟨(hd d hmem).2, (hd d hmem).1⟩, hpair, ?_⟩
    intro i hi
    have hprime := (hd (s.get i) (List.get_mem s i)).2
    have hm := hmod i hi
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hprime.one_lt] using hm

theorem divisor_chain_iff_valid {n : ℕ} (hn : 0 < n) (s : List ℕ) :
    IsDivisorChain n s ↔ ValidChain n (fun _ => True) s := by
  constructor
  · rintro ⟨hd, hpair, hmod⟩
    exact ⟨(chain_iff_pairwise_adjacent s).mpr ⟨hpair, hmod⟩,
      fun d hmem => ⟨(hd d hmem).2, trivial⟩⟩
  · rintro ⟨hc, hd⟩
    obtain ⟨hpair, hmod⟩ := (chain_iff_pairwise_adjacent s).mp hc
    refine ⟨?_, hpair, hmod⟩
    intro d hmem
    refine ⟨Nat.pos_of_ne_zero ?_, (hd d hmem).1⟩
    intro hz
    have hh := (hd d hmem).1
    rw [hz, zero_dvd_iff] at hh
    omega

theorem valid_length_le {n : ℕ} (hn : 0 < n) {P : ℕ → Prop} {s : List ℕ}
    (hs : ValidChain n P s) : s.length ≤ n := by
  classical
  have hpair := ((chain_iff_pairwise_adjacent s).mp hs.1).1
  have hnodup : s.Nodup := hpair.nodup
  rw [← List.toFinset_card_of_nodup hnodup]
  have hsub : s.toFinset ⊆ Finset.Icc 1 n := by
    intro d hd
    have hmem := List.mem_toFinset.mp hd
    have hdvd := (hs.2 d hmem).1
    have hdp : 0 < d := by
      by_contra h
      have hz : d = 0 := by omega
      rw [hz, zero_dvd_iff] at hdvd
      omega
    exact Finset.mem_Icc.mpr ⟨hdp, Nat.le_of_dvd hn hdvd⟩
  exact (Finset.card_le_card hsub).trans (by simp)

theorem sSup_eq_findGreatest_of_bound (P : ℕ → Prop) (n : ℕ) (h0 : P 0)
    (hb : ∀ k, P k → k ≤ n) : sSup {k | P k} = @Nat.findGreatest P (Classical.decPred P) n := by
  classical
  apply le_antisymm
  · apply csSup_le ⟨0, h0⟩
    intro k hk
    exact Nat.le_findGreatest (hb k hk) hk
  · apply le_csSup ⟨n, hb⟩
    exact Nat.findGreatest_spec (Nat.zero_le n) h0

theorem hChain_eq_h {n : ℕ} (hn : 0 < n) : hChain n = h n := by
  classical
  have heq : {k | ∃ s : List ℕ, IsPrimeChain n s ∧ s.length = k} =
      {k | ∃ s : List ℕ, s.length = k ∧ ValidChain n Nat.Prime s} := by
    ext k
    simp only [Set.mem_setOf_eq, prime_chain_iff_valid, and_comm]
  rw [hChain, heq, h]
  apply sSup_eq_findGreatest_of_bound
  · exact ⟨[], rfl, by simp [ValidChain]⟩
  · rintro k ⟨s, rfl, hs⟩
    exact valid_length_le hn hs

theorem HChain_eq_H {n : ℕ} (hn : 2 ≤ n) : HChain n = H n := by
  classical
  have hn0 : 0 < n := by omega
  have hn1 : n ≠ 1 := by omega
  have heq : {k | ∃ s : List ℕ, IsDivisorChain n s ∧ s.length = k} =
      {k | ∃ s : List ℕ, s.length = k ∧ ValidChain n (fun _ => True) s} := by
    ext k
    simp only [Set.mem_setOf_eq, divisor_chain_iff_valid hn0, and_comm]
  rw [HChain, if_neg hn1, heq, H]
  apply sSup_eq_findGreatest_of_bound
  · exact ⟨[], rfl, by simp [ValidChain]⟩
  · rintro k ⟨s, rfl, hs⟩
    exact valid_length_le hn0 hs

/-- The convention discrepancy is explicit, not erased by definitional replacement. -/
theorem H_one : H 1 = 1 := by
  classical
  apply Nat.findGreatest_eq
  exact ⟨[1], rfl, by simp [ValidChain]⟩

theorem HChain_one : HChain 1 = 0 := by simp [HChain]

#print axioms hChain_eq_h
#print axioms HChain_eq_H
#print axioms H_one

end Erdos696

