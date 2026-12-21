/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.Product

namespace ConjectureMachines.UC

open Finset Classical

/-- The three characters of a rule string. -/
inductive Tok | z | o | sc
  deriving DecidableEq

abbrev Str := List Tok

/-- The first word and the other words of a string split at `;`. -/
def splitWords : Str → List Bool × List (List Bool)
  | [] => ([], [])
  | Tok.sc :: t => ([], (splitWords t).1 :: (splitWords t).2)
  | Tok.z :: t => (false :: (splitWords t).1, (splitWords t).2)
  | Tok.o :: t => (true :: (splitWords t).1, (splitWords t).2)

def words (s : Str) : List (List Bool) := (splitWords s).1 :: (splitWords s).2

/-- The positions of the `1`s of a word. -/
def setOf (w : List Bool) : Finset ℕ := (range w.length).filter (fun i => w.getD i false = true)

/-- Words paired as rules `(A, B)`; an unpaired last word has `B = ∅`. -/
def pairRules : List (List Bool) → List Rule
  | [] => []
  | [a] => [(setOf a, ∅)]
  | a :: b :: rest => (setOf a, setOf b) :: pairRules rest

def strRules (s : Str) : List Rule := pairRules (words s)

/-- `W`: the length of the first word as written. -/
def strW (s : Str) : ℕ := (splitWords s).1.length

/-- The string passes the test of the machine. -/
def PassStr (s : Str) : Prop := Test (strRules s) (strW s)

/-! ## Every list of rules is a string -/

/-- A word of length `n` with the given set of ones (inside `range n`). -/
def wordOf (n : ℕ) (A : Finset ℕ) : List Bool := (List.range n).map (fun i => decide (i ∈ A))

theorem wordOf_length (n : ℕ) (A : Finset ℕ) : (wordOf n A).length = n := by simp [wordOf]

theorem setOf_wordOf {n : ℕ} {A : Finset ℕ} (h : A ⊆ range n) : setOf (wordOf n A) = A := by
  ext i
  simp only [setOf, mem_filter, mem_range, wordOf_length]
  constructor
  · rintro ⟨hi, hb⟩
    simp only [wordOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some, decide_eq_true_eq] at hb
    exact hb
  · intro hi
    have := mem_range.1 (h hi)
    refine ⟨this, ?_⟩
    simp only [wordOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this,
      Option.map_some, Option.getD_some, decide_eq_true_eq]
    exact hi

def wordToks : List Bool → Str
  | [] => []
  | false :: w => Tok.z :: wordToks w
  | true :: w => Tok.o :: wordToks w

def wordsToStr : List (List Bool) → Str
  | [] => []
  | [w] => wordToks w
  | w :: v :: vs => wordToks w ++ Tok.sc :: wordsToStr (v :: vs)

theorem split_wordToks (w : List Bool) (t : Str) :
    splitWords (wordToks w ++ Tok.sc :: t) = (w, (splitWords t).1 :: (splitWords t).2) := by
  induction w with
  | nil => simp [wordToks, splitWords]
  | cons b w ih => cases b <;> simp [wordToks, splitWords, ih]

theorem split_wordToks' (w : List Bool) : splitWords (wordToks w) = (w, []) := by
  induction w with
  | nil => simp [wordToks, splitWords]
  | cons b w ih => cases b <;> simp [wordToks, splitWords, ih]

theorem words_wordsToStr (w : List Bool) (ws : List (List Bool)) : words (wordsToStr (w :: ws)) = w :: ws := by
  induction ws generalizing w with
  | nil => simp [wordsToStr, words, split_wordToks']
  | cons v vs ih =>
    have := ih v
    simp only [words] at this
    simp only [wordsToStr, words, split_wordToks, this]

theorem strW_wordsToStr (w : List Bool) (ws : List (List Bool)) : strW (wordsToStr (w :: ws)) = w.length := by
  cases ws with
  | nil => simp [wordsToStr, strW, split_wordToks']
  | cons v vs => simp [wordsToStr, strW, split_wordToks]

/-- The words of a rule list: `A` as a word of length `W`, `B` as a word of length `W + 1`. -/
def ruleWords (W : ℕ) (R : List Rule) : List (List Bool) :=
  R.flatMap fun r => [wordOf W r.1, wordOf (W + 1) r.2]

theorem pairRules_ruleWords (W : ℕ) (R : List Rule) (h : ∀ r ∈ R, r.1 ⊆ range W ∧ r.2 ⊆ range (W + 1)) :
    pairRules (ruleWords W R) = R := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    have h1 := h r (List.mem_cons_self)
    have h2 : ∀ r' ∈ R, r'.1 ⊆ range W ∧ r'.2 ⊆ range (W + 1) := fun r' hr' => h r' (List.mem_cons_of_mem _ hr')
    simp only [ruleWords, List.flatMap_cons] at ih ⊢
    simp only [List.cons_append, List.nil_append]
    have := ih h2
    simp only [pairRules, setOf_wordOf h1.1, setOf_wordOf h1.2, this]

/-- A nonempty rule list with the right shape is the rule list of a string of width `W`. -/
theorem exists_str {W : ℕ} {R : List Rule} (hR : R ≠ [])
    (h : ∀ r ∈ R, r.1 ⊆ range W ∧ r.2 ⊆ range (W + 1)) : ∃ s, strRules s = R ∧ strW s = W := by
  obtain ⟨r, R', rfl⟩ := List.exists_cons_of_ne_nil hR
  have hw : ruleWords W (r :: R') = wordOf W r.1 :: wordOf (W + 1) r.2 :: ruleWords W R' := by
    simp [ruleWords]
  refine ⟨wordsToStr (ruleWords W (r :: R')), ?_, ?_⟩
  · unfold strRules
    rw [hw, words_wordsToStr, ← hw]
    exact pairRules_ruleWords W _ h
  · rw [hw, strW_wordsToStr, wordOf_length]

theorem exists_pass_of_strong {F : Finset (Finset ℕ)} {W : ℕ} (hS : Strong F W) : ∃ s, PassStr s := by
  have hne : rulesOf F W ≠ [] := by
    unfold rulesOf
    intro h
    have := List.map_eq_nil_iff.1 h
    have h0 : (∅ : Finset ℕ) ∈ (range W).powerset.toList := Finset.mem_toList.2 (empty_mem_powerset _)
    rw [this] at h0
    simp at h0
  have hb : ∀ r ∈ rulesOf F W, r.1 ⊆ range W ∧ r.2 ⊆ range (W + 1) := by
    intro r hr
    unfold rulesOf at hr
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hr
    exact ⟨mem_powerset.1 (Finset.mem_toList.1 hA), fun y hy => (mem_filter.1 hy).1⟩
  obtain ⟨s, h1, h2⟩ := exists_str hne hb
  refine ⟨s, ?_⟩
  unfold PassStr
  rw [h1, h2]
  exact realize hS

/-- A string passes the test iff there is a counterexample (one direction of the machine's claim). -/
theorem pass_iff : (∃ s, PassStr s) ↔ ∃ F, Counterexample F := by
  constructor
  · rintro ⟨s, hs⟩
    exact sound hs
  · rintro ⟨F, hF⟩
    obtain ⟨F', W, hS⟩ := strong_of_counter hF
    exact exists_pass_of_strong hS

/-! ## The enumeration of all strings -/

/-- Successor in the enumeration: little-endian, digit order `z < o < sc`. -/
def succStr : Str → Str
  | [] => [Tok.z]
  | Tok.z :: t => Tok.o :: t
  | Tok.o :: t => Tok.sc :: t
  | Tok.sc :: t => Tok.z :: succStr t

/-- The `n`-th string. -/
def strs : ℕ → Str
  | 0 => []
  | n + 1 => succStr (strs n)

def digit : Tok → ℕ
  | Tok.z => 1
  | Tok.o => 2
  | Tok.sc => 3

def idx : Str → ℕ
  | [] => 0
  | d :: t => digit d + 3 * idx t

theorem idx_succ (s : Str) : idx (succStr s) = idx s + 1 := by
  induction s with
  | nil => simp [succStr, idx, digit]
  | cons d t ih => cases d <;> simp [succStr, idx, digit, ih] <;> omega

theorem idx_strs (n : ℕ) : idx (strs n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [strs, idx_succ, ih]

theorem idx_inj : ∀ s s' : Str, idx s = idx s' → s = s'
  | [], [], _ => rfl
  | [], d :: t, h => by cases d <;> simp [idx, digit] at h <;> omega
  | d :: t, [], h => by cases d <;> simp [idx, digit] at h <;> omega
  | d :: t, d' :: t', h => by
    have ih := idx_inj t t'
    cases d <;> cases d' <;> simp [idx, digit] at h ⊢ <;> first | omega | (apply ih; omega)

theorem strs_surj (s : Str) : ∃ n, strs n = s :=
  ⟨idx s, idx_inj _ _ (idx_strs _)⟩

end ConjectureMachines.UC
