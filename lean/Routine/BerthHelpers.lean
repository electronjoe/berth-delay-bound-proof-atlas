import Prelude

namespace Routine

/-- Increasing the evaluation time `t₁ ≤ t₂` can only decrease remaining
positive backlog `max 0 (q - t)`. -/
theorem max_zero_sub_antitone {q t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    max 0 (q - t₂) ≤ max 0 (q - t₁) := by
  exact max_le_max_left 0 (by linarith)

/-- Adding a non-negative duration `d` on top of `max t q` increases the
remaining work at time `t` by exactly `d`. -/
theorem max_zero_max_add_sub {q t d : ℝ} (hd : 0 ≤ d) :
    max 0 ((max t q + d) - t) = max 0 (q - t) + d := by
  rcases le_total t q with htq | hqt
  · have h1 : max t q = q := max_eq_right htq
    have h2 : max 0 (q - t) = q - t := max_eq_right (by linarith)
    rw [h1, h2, show (q + d) - t = (q - t) + d by linarith]
    exact max_eq_right (by linarith)
  · have h1 : max t q = t := max_eq_left hqt
    have h2 : max 0 (q - t) = 0 := max_eq_left (by linarith)
    rw [h1, h2]
    have h3 : (t + d) - t = d := by linarith
    rw [h3, zero_add]
    exact max_eq_right hd

/-- Updating one slot `i` in a `p`-slot table by `max t (slot i) + d` (`d ≥ 0`)
increases the total remaining work at time `t` by exactly `d`. -/
theorem sum_update_max_zero {p : ℕ} (slot : Fin p → ℝ) (i : Fin p) {t d : ℝ} (hd : 0 ≤ d) :
    (∑ j : Fin p, max 0 ((if j = i then max t (slot i) + d else slot j) - t)) =
      (∑ j : Fin p, max 0 (slot j - t)) + d := by
  have h1 :
      (∑ j : Fin p, max 0 ((if j = i then max t (slot i) + d else slot j) - t)) =
        (∑ j : Fin p, (max 0 (slot j - t) + if j = i then d else 0)) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases hji : j = i
    · subst hji
      simp [max_zero_max_add_sub hd]
    · simp [hji]
  rw [h1, Finset.sum_add_distrib]
  have h2 : (∑ x : Fin p, if x = i then d else 0) = d := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [hbi]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h2]

/-- If every element of a list maps to at most `c`, then the mapped sum is at
most `(l.length : ℝ) * c`. -/
theorem list_sum_map_le_length_mul {α : Type*} (l : List α) (g : α → ℝ) (c : ℝ)
    (h : ∀ x ∈ l, g x ≤ c) :
    (l.map g).sum ≤ (l.length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha : g a ≤ c := h a (by simp)
    have htl : (tl.map g).sum ≤ (tl.length : ℝ) * c :=
      ih (fun x hx => h x (by simp [hx]))
    linarith

/-- Sum of pointwise sums over a mapped list splits into the sum of sums. -/
theorem list_sum_map_add {α : Type*} (l : List α) (g h : α → ℝ) :
    (l.map (fun x => g x + h x)).sum = (l.map g).sum + (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith

end Routine
