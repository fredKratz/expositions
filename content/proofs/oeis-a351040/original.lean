import OMAStatements.S_oeis_a351040
import Mathlib

namespace Counter
open OMA.S_oeis_a351040 Finset

private lemma same_label {α : Type} [DecidableEq α] (f : ℕ → α) (i j : ℕ) :
    rgs f (i+1) = rgs f (j+1) ↔ f (i+1) = f (j+1) := by
  let g := fun k => f (k+1)
  let seen := fun n => (range (n+1)).image g
  change (seen (first g i)).card=(seen (first g j)).card ↔ g i=g j
  have spec (n : ℕ) : g (first g n)=g n := by unfold first; exact Nat.find_spec (p := fun k => g k=g n) _
  have least (m n : ℕ) (h : g m=g n) : first g n ≤ m := by unfold first; exact Nat.find_min' (p := fun k => g k=g n) _ h
  have growth (u v : ℕ) (h : first g u<first g v) :
      (seen (first g u)).card < (seen (first g v)).card := by
    apply card_lt_card
    apply (ssubset_iff_of_subset (image_subset_image (range_mono (by omega)))).mpr
    refine ⟨g v,mem_image.mpr ⟨first g v,mem_range.mpr (by omega),spec v⟩,?_⟩
    rintro hh
    obtain ⟨m,hm,he⟩ := mem_image.mp hh
    have H := least m v he
    have H' := mem_range.mp hm
    omega
  constructor
  · intro h
    have eq : first g i = first g j := by
      rcases lt_trichotomy (first g i) (first g j) with h'|h'|h'
      · exact False.elim ((growth _ _ h').ne h)
      · exact h'
      · exact False.elim ((growth _ _ h').ne h.symm)
    exact (spec i).symm.trans (eq ▸ spec j)
  · intro eq
    have hh : first g i=first g j :=
      Nat.le_antisymm (least _ i ((spec j).trans eq.symm)) (least _ j ((spec i).trans eq))
    rw [hh]

private abbrev x : ℕ := 1575773496518793
private abbrev y : ℕ := 1689439791457775
private def L : List ℕ := [3,11,11,11,11,11,13,13,23,23,191,191]
private def M : List ℕ := [5,5,7,7,23,23,23,23,23,47,47,97]

private lemma cert (n : ℕ) (l : List ℕ) (hp : l.prod=n) (hpr : ∀ p ∈ l, Nat.Prime p)
    (hs : l.Pairwise (· ≤ ·)) (ho : l.filter (fun p => p≠2)=l) : primes n=l := by
  have he := List.Perm.eq_of_pairwise' hs (Nat.primeFactorsList_sorted n).pairwise
    (Nat.primeFactorsList_unique hp hpr)
  simpa only [primes,←he] using ho

private lemma lx : primes x=L := by
  apply cert
  · decide
  · intro p hp
    simp [L] at hp
    rcases hp with h|h|h|h|h <;> subst p <;> norm_num
  · decide
  · decide

private lemma my : primes y=M := by
  apply cert
  · decide
  · intro p hp
    simp [M] at hp
    rcases hp with h|h|h|h|h <;> subst p <;> norm_num
  · decide
  · decide

private lemma raw_original : original x=original y := by
  rw [original,original,lx,my]
  have sig : exponents L = exponents M := by decide +kernel
  have sigma : oddSigma L=oddSigma M := by decide
  have F : fullProduct L=fullProduct M := by decide +kernel
  rw [sig,sigma,F]

private lemma raw_current : current x≠current y := by
  intro h
  have H := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) h
  change plusProduct (primes x)=plusProduct (primes y) at H
  rw [lx,my] at H
  exact (by decide : plusProduct L≠plusProduct M) H

end Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a351040.main) := by
  intro h
  have hs := (Counter.same_label OMA.S_oeis_a351040.original
    (Counter.x-1) (Counter.y-1)).mpr Counter.raw_original
  rw [←h _ (by decide), ←h _ (by decide)] at hs
  exact Counter.raw_current ((Counter.same_label _ _ _).mp hs)
