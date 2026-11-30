import OMAStatements.S_oeis_a084030

/-!
Witnesses: for `3 ≤ n ≤ 130` the kernel builds them as digit lists (least significant first): a 6-digit tail with
the right digit sum in the progression that makes the number divisible by `n`, then zeros, ones and a leading digit.
For `n ≥ 131`, `N = n + 10^c * y * (10^k - 1)` with `n ∣ y`: the block `y * (10^k - 1)` has digit sum `9k`
(nines' complement), `9k = n - digitsum n`, and `y` runs over `n` multiples of `n` of the same length.
`n = 1, 2` are decided directly.
-/

open Nat

def E : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, y => y % 10 :: E f (y / 10)

def A (n s w : ℕ) (T : List ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | f + 1, y, c + 1 =>
    if (E w y).sum = s then (E w y ++ T) :: A n s w T f (y + n) c else A n s w T f (y + n) (c + 1)
  | _, _, _ => []

def G (n w : ℕ) : List ℕ → ℕ → List (List ℕ)
  | [], _ => []
  | d :: D, c =>
    let k := if 7 < n then n - (d + 27) else 0
    let T := .replicate (n - (w + 1) - k) 0 ++ .replicate k 1 ++ [d]
    let l := A n (n - (d + k)) w T (10 ^ w / n + 1) ((n - ofDigits 10 T * 10 ^ w % n) % n) c
    l ++ G n w D (c - l.length)

def W (n : ℕ) := G n (min (n - 1) 6) (.range' 1 9) n

def ok (n : ℕ) (l : List (List ℕ)) : Bool :=
  n ≤ l.length && l.all (fun L => L.all (· < 10) && L.getLast? != some 0 && L.length == n && L.sum == n &&
    ofDigits 10 L % n == 0) && decide ((l.map (ofDigits 10)).IsChain (· < ·))

theorem c : ∀ n < 131, 3 ≤ n → ok n (W n) := by decide +kernel

theorem small (n : ℕ) (h3 : 3 ≤ n) (h : n ≤ 130) :
    ∃ s : Finset ℕ, n ≤ s.card ∧ ∀ N ∈ s, n ∣ N ∧ (Nat.digits 10 N).length = n ∧ (Nat.digits 10 N).sum = n := by
  have := c n (by omega) h3
  generalize W n = l at this
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, bne_iff_ne] at this
  refine ⟨(l.map (ofDigits 10)).toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup (List.isChain_iff_pairwise.mp this.2).nodup, List.length_map]; exact this.1.1
  · simp only [List.mem_toFinset, List.mem_map]
    rintro _ ⟨L, hL, rfl⟩
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this.1.2 L hL
    rw [digits_ofDigits 10 (by omega) L h1 fun h => by simpa [List.getLast?_eq_some_getLast h] using h2]
    exact ⟨dvd_of_mod_eq_zero h5, h3, h4⟩

theorem dsum (x : ℕ) : (digits 10 x).sum = x % 10 + (digits 10 (x / 10)).sum := by
  rcases x.eq_zero_or_pos with rfl | h
  · simp
  · rw [digits_def' (by norm_num) h, List.sum_cons]

theorem comp : ∀ k x, x < 10 ^ k → (digits 10 x).sum + (digits 10 (10 ^ k - 1 - x)).sum = 9 * k
  | 0, x, h => by simp_all
  | k + 1, x, h => by
    rw [pow_succ] at h ⊢
    have := comp k (x / 10) (by omega)
    rw [dsum x, dsum (10 ^ k * 10 - 1 - x), show (10 ^ k * 10 - 1 - x) / 10 = 10 ^ k - 1 - x / 10 by omega]
    omega

theorem large (n : ℕ) (hn : 131 ≤ n) :
    ∃ s : Finset ℕ, n ≤ s.card ∧ ∀ N ∈ s, n ∣ N ∧ (Nat.digits 10 N).length = n ∧ (Nat.digits 10 N).sum = n := by
  set l := (digits 10 n).length
  have hl : 0 < l := List.length_pos_iff.2 (digits_ne_nil_iff_ne_zero.2 (by omega))
  have h1 := (lt_digits_length_iff (by norm_num) n).1 (show l - 1 < l by omega)
  have h2 := (digits_length_le_iff (by norm_num) n).1 (le_refl l)
  set s := (digits 10 n).sum
  have hs : s ≤ l * 9 := by
    simpa using List.sum_le_card_nsmul _ 9 fun x hx => Nat.le_of_lt_succ (digits_lt_base (by norm_num) hx)
  have h9 : n % 9 = s % 9 := modEq_nine_digits_sum n
  have hb : 27 * l + 9 ≤ n := by
    rcases le_or_gt l 4 with h | h
    · omega
    have := Nat.lt_pow_self (n := l - 4) (show 1 < 10 by norm_num)
    rw [show l - 1 = 3 + (l - 4) by omega, pow_add] at h1
    norm_num at h1
    omega
  obtain ⟨k, hk⟩ : ∃ k, n = s + 9 * k := ⟨(n - s) / 9, by omega⟩
  set Z := 10 ^ (2 * l) / n + 1
  set g := n - l - k - (2 * l + 1) with hg
  let F i := n + 10 ^ (l + g) * (n * (Z + i) * (10 ^ k - 1))
  have hK : 10 * 10 ^ (2 * l) ≤ 10 ^ k := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP : 0 < 10 ^ (2 * l) := by positivity
  have hn2 : n * n < 10 ^ (2 * l) := by rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' h2 h2
  have hZ := Nat.lt_div_mul_add (a := 10 ^ (2 * l)) (show 0 < n by omega)
  have hZ' := Nat.div_mul_le_self (10 ^ (2 * l)) n
  refine ⟨(Finset.range n).image F, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ fun i j h => ?_, Finset.card_range]
    have := Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel h)
    have := Nat.eq_of_mul_eq_mul_right (by omega) this
    have := Nat.eq_of_mul_eq_mul_left (by omega) this
    omega
  · simp only [Finset.mem_image, Finset.mem_range]
    rintro _ ⟨i, hi, rfl⟩
    simp only [F]
    set y := n * (Z + i)
    have hy : y = n * Z + n * i := mul_add _ _ _
    have hy1 : n * i ≤ n * n := Nat.mul_le_mul_left _ hi.le
    have := Nat.le_mul_self n
    have hZn : n * Z = 10 ^ (2 * l) / n * n + n := by show n * (_ + 1) = _; ring
    have hw := (digits_length_le_iff (by norm_num) (10 ^ k - y)).2 (show 10 ^ k - y < 10 ^ k by omega)
    have hv1 := (digits_length_le_iff (by norm_num) (y - 1)).2 (show y - 1 < 10 ^ (2 * l + 1) by rw [pow_succ]; omega)
    have hv2 := (lt_digits_length_iff (by norm_num) (y - 1)).2 (show 10 ^ (2 * l) ≤ y - 1 by omega)
    have hA : y * (10 ^ k - 1) = (10 ^ k - y) +
        10 ^ ((digits 10 (10 ^ k - y)).length + (k - (digits 10 (10 ^ k - y)).length)) * (y - 1) := by
      rw [Nat.add_sub_cancel' hw]; zify [show 1 ≤ y by omega, show y ≤ 10 ^ k by omega,
        show 1 ≤ 10 ^ k by omega]; ring
    refine ⟨dvd_add dvd_rfl (Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_mul_right _ _) _) _), ?_⟩
    rw [hA, ← digits_append_zeroes_append_digits (by norm_num) ?_, ← digits_append_zeroes_append_digits (by norm_num) ?_]
    · have hc := comp k (y - 1) (by omega)
      rw [show 10 ^ k - 1 - (y - 1) = 10 ^ k - y by omega] at hc
      simp only [List.length_append, List.length_replicate, List.sum_append, List.sum_replicate, smul_zero]
      exact ⟨by omega, by omega⟩
    all_goals omega

theorem OMA.solution : type_of% @OMA.S_oeis_a084030.main := by
  intro n hn
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> decide
  obtain ⟨s, hs, hm⟩ := if h' : n ≤ 130 then small n h h' else large n (by omega)
  have : n ≤ (OMA.S_oeis_a084030.witnesses n).card := hs.trans (Finset.card_le_card fun N hN =>
    Finset.mem_filter.2 ⟨Finset.mem_range.2 ((hm N hN).2.1 ▸ lt_base_pow_length_digits (by norm_num)), hm N hN⟩)
  omega
