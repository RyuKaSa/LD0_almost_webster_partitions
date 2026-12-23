/-
  Partitions of the positive integers into almost Webster sequences, for ALL densities (rational densities included).

  Source of the question: X. Li, "Webster sequences, apportionment problems, and just-in-time sequencing",
  arXiv:2006.16237v4, Discrete Applied Mathematics (2022), Section 8 (Concluding Remarks).

  Known (Theorem 2.2 of the paper): if α, β, γ are IRRATIONAL, α + β + γ = 1, β < 1/2 and α < γ, then the positive integers
  have a partition into the exact Webster sequence of α and two sequences whose n-th terms differ from the n-th terms
  of the Webster sequences of β and γ by at most 1.
  Open question (Section 8): is the error 1 still possible when some densities are rational? The paper gets only error 2.
  It also asks for weaker hypotheses on α, β, γ.

  Answer (theorem `webster_three`): yes, for all positive densities (rational or not) with α < 1/2. No condition on β, γ.
  The limit 1/2 is sharp (theorem `half_is_sharp`).
  Extension to k sequences: theorems `webster_one_exact`, `webster_all_perturbed`, `floor_half_is_optimal`.

  Densities are elements of any linearly ordered field `R` (for example the rational numbers or the real numbers).
  Core Lean 4.29.0 only. No Mathlib.
-/

namespace Webster

universe u

-- Use the canonical map from the natural numbers to a field, so that `(n : R)` is permitted.
attribute [local instance] Lean.Grind.Semiring.natCast

/-! ## Input definitions -/

section Definitions

variable {R : Type u} [Lean.Grind.Field R] [LE R] [LT R]

/-- `w` is the Webster sequence of density `d`: `w n = ⌈(n - 1/2) / d⌉` for every `n ≥ 1`.
(`w n` is the integer with `(n - 1/2)/d ≤ w n < (n - 1/2)/d + 1`. The value `w 0` is not used.) -/
def IsWebster (d : R) (w : Nat → Nat) : Prop :=
  ∀ n : Nat, 1 ≤ n → ((n : R) - 1 / 2) / d ≤ (w n : R) ∧ (w n : R) < ((n : R) - 1 / 2) / d + 1

/-- The sum `d 0 + d 1 + ... + d (k-1)`. -/
def total (d : Nat → R) : Nat → R
  | 0 => 0
  | k + 1 => total d k + d k

end Definitions

/-- The `k` sequences `s 0, ..., s (k-1)` (terms `s i 1, s i 2, ...`) are strictly increasing sequences of positive
integers, and every positive integer is a term of exactly one of them. -/
structure IsPartition (k : Nat) (s : Nat → Nat → Nat) : Prop where
  positive : ∀ i n, i < k → 1 ≤ n → 1 ≤ s i n
  increasing : ∀ i n, i < k → 1 ≤ n → s i n < s i (n + 1)
  covers : ∀ m, 1 ≤ m → ∃ i n, (i < k ∧ 1 ≤ n ∧ s i n = m) ∧
    ∀ i' n', i' < k → 1 ≤ n' → s i' n' = m → i' = i ∧ n' = n

/-- For every `n ≥ 1`, the `n`-th terms of `s` and `w` differ by at most `E`. -/
def Within (E : Nat) (s w : Nat → Nat) : Prop :=
  ∀ n, 1 ≤ n → s n ≤ w n + E ∧ w n ≤ s n + E

/-- Three objects `a, b, c` as a family with the indices 0, 1, 2. -/
def triple {T : Type u} (a b c : T) : Nat → T
  | 0 => a
  | 1 => b
  | _ => c

/-! ## Counting lemmas -/

open Classical in
/-- Number of `v < m` with `P v`. -/
noncomputable def cnt (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | m + 1 => cnt P m + (if P m then 1 else 0)

theorem cnt_pos {P : Nat → Prop} {m : Nat} (h : P m) : cnt P (m + 1) = cnt P m + 1 := by
  simp [cnt, h]

theorem cnt_neg {P : Nat → Prop} {m : Nat} (h : ¬ P m) : cnt P (m + 1) = cnt P m := by
  simp [cnt, h]

theorem cnt_mono (P : Nat → Prop) {m n : Nat} (h : m ≤ n) : cnt P m ≤ cnt P n := by
  induction n with
  | zero => have : m = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ n ih =>
    by_cases hm : m = n + 1
    · subst hm; exact Nat.le_refl _
    · have h1 := ih (by omega)
      have h2 : cnt P n ≤ cnt P (n + 1) := Nat.le_add_right _ _
      omega

theorem cnt_lt {P : Nat → Prop} {u v : Nat} (h : P u) (huv : u < v) : cnt P u < cnt P v := by
  have h1 := cnt_pos h
  have h2 := cnt_mono P (show u + 1 ≤ v by omega)
  omega

theorem cnt_inj {P : Nat → Prop} {u v : Nat} (hu : P u) (hv : P v) (h : cnt P u = cnt P v) : u = v := by
  rcases Nat.lt_trichotomy u v with h1 | h1 | h1
  · have := cnt_lt hu h1; omega
  · exact h1
  · have := cnt_lt hv h1; omega

theorem cnt_find (P : Nat → Prop) (K : Nat) : ∀ N, K < cnt P N → ∃ u, u < N ∧ P u ∧ cnt P u = K := by
  intro N
  induction N with
  | zero => intro h; exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro h
    by_cases h1 : K < cnt P N
    · obtain ⟨u, hu, hp⟩ := ih h1
      exact ⟨u, by omega, hp⟩
    · by_cases hN : P N
      · have := cnt_pos hN
        exact ⟨N, by omega, hN, by omega⟩
      · rw [cnt_neg hN] at h; exact absurd h h1

/-! ## Finite sums of natural numbers -/

/-- `f 0 + ... + f (k-1)`. -/
def nsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => nsum f k + f k

theorem nsum_congr {f g : Nat → Nat} : ∀ k, (∀ i, i < k → f i = g i) → nsum f k = nsum g k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    simp only [nsum]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem nsum_update {f g : Nat → Nat} {j e : Nat} : ∀ k, j < k → (∀ i, i < k → i ≠ j → g i = f i) →
    g j = f j + e → nsum g k = nsum f k + e := by
  intro k
  induction k with
  | zero => intro h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro hj h hg
    simp only [nsum]
    by_cases hjk : j = k
    · subst hjk
      rw [nsum_congr j (fun i hi => h i (by omega) (by omega)), hg]; omega
    · rw [ih (by omega) (fun i hi => h i (by omega)) hg, h k (by omega) (fun h' => hjk h'.symm)]; omega

/-! ## Increasing sequences and their counting functions -/

/-- `m` is a term of the sequence `w`. -/
def hit (w : Nat → Nat) (m : Nat) : Prop := ∃ n, 1 ≤ n ∧ w n = m

theorem inc_lt {w : Nat → Nat} (hinc : ∀ n, 1 ≤ n → w n < w (n + 1)) {i j : Nat} (hi : 1 ≤ i) (hij : i < j) :
    w i < w j := by
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero _)
  | succ j ih =>
    by_cases h : i = j
    · subst h; exact hinc i hi
    · have h1 := ih (by omega)
      have h2 := hinc j (by omega)
      omega

theorem inc_inj {w : Nat → Nat} (hinc : ∀ n, 1 ≤ n → w n < w (n + 1)) {i j : Nat} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h : w i = w j) : i = j := by
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · have := inc_lt hinc hi h1; omega
  · exact h1
  · have := inc_lt hinc hj h1; omega

theorem cnt_hit {w : Nat → Nat} (hinc : ∀ n, 1 ≤ n → w n < w (n + 1)) :
    ∀ m, (cnt (hit w) m = 0 ∨ w (cnt (hit w) m) < m) ∧ m ≤ w (cnt (hit w) m + 1) := by
  intro m
  induction m with
  | zero => exact ⟨Or.inl rfl, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    by_cases h : hit w m
    · rw [cnt_pos h]
      obtain ⟨n, hn, hw⟩ := h
      have hnc : n = cnt (hit w) m + 1 := by
        rcases Nat.lt_trichotomy n (cnt (hit w) m + 1) with h3 | h3 | h3
        · exfalso
          rcases h1 with h1 | h1
          · omega
          · by_cases h4 : n = cnt (hit w) m
            · rw [h4] at hw; omega
            · have := inc_lt hinc hn (show n < cnt (hit w) m by omega); omega
        · exact h3
        · have := inc_lt hinc (show 1 ≤ cnt (hit w) m + 1 by omega) h3; omega
      rw [← hnc]
      have h5 := hinc n hn
      exact ⟨Or.inr (by omega), by omega⟩
    · rw [cnt_neg h]
      have h3 : m ≠ w (cnt (hit w) m + 1) := fun h3 => h ⟨cnt (hit w) m + 1, by omega, h3.symm⟩
      refine ⟨?_, by omega⟩
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by omega)

/-! ## The assignment: the K-th job goes to the K-th free slot -/

section Assignment

/-- Sum of the counting functions of all sequences `w i`, `i < k`, `i ≠ x`. -/
noncomputable def S (k x : Nat) (w : Nat → Nat → Nat) (m : Nat) : Nat :=
  nsum (fun i => if i = x then 0 else cnt (hit (w i)) m) k

/-- The code `m * k + i` is a job when the sequence `i ≠ x` has the term `m`. -/
def Job (k x : Nat) (w : Nat → Nat → Nat) (u : Nat) : Prop := u % k ≠ x ∧ hit (w (u % k)) (u / k)

theorem code_mod {k i : Nat} (m : Nat) (hi : i < k) : (m * k + i) % k = i := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

theorem code_div {k i : Nat} (m : Nat) (hi : i < k) : (m * k + i) / k = m := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi]; rfl

theorem cnt_job (k x : Nat) (w : Nat → Nat → Nat) (m : Nat) : cnt (Job k x w) (m * k) = S k x w m := by
  induction m with
  | zero =>
    have : ∀ k, S k x w 0 = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have h : S (k + 1) x w 0 = S k x w 0 + (if k = x then 0 else cnt (hit (w k)) 0) := rfl
        rw [h, ih]; split <;> rfl
    rw [this, Nat.zero_mul]; rfl
  | succ m ih =>
    have inner : ∀ j, j ≤ k → cnt (Job k x w) (m * k + j) =
        nsum (fun i => if i = x then 0 else cnt (hit (w i)) (if i < j then m + 1 else m)) k := by
      intro j
      induction j with
      | zero => intro _; simpa [S] using ih
      | succ j ihj =>
        intro hj
        have ih' := ihj (by omega)
        have hjk : j < k := by omega
        by_cases hJ : Job k x w (m * k + j)
        · have h1 := cnt_pos hJ
          unfold Job at hJ
          rw [code_mod m hjk, code_div m hjk] at hJ
          have h2 := nsum_update (f := fun i => if i = x then 0 else cnt (hit (w i)) (if i < j then m + 1 else m))
            (g := fun i => if i = x then 0 else cnt (hit (w i)) (if i < j + 1 then m + 1 else m)) (j := j) (e := 1) k hjk
            (by
              intro i _ hij
              have : (i < j + 1) = (i < j) := by apply propext; omega
              simp only [this])
            (by
              have h3 := cnt_pos hJ.2
              simp only [if_neg hJ.1, if_neg (Nat.lt_irrefl j), if_pos (Nat.lt_succ_self j)]
              exact h3)
          rw [h2, ← ih', ← h1]; rfl
        · have h1 := cnt_neg hJ
          unfold Job at hJ
          rw [code_mod m hjk, code_div m hjk] at hJ
          have h2 := nsum_update (f := fun i => if i = x then 0 else cnt (hit (w i)) (if i < j then m + 1 else m))
            (g := fun i => if i = x then 0 else cnt (hit (w i)) (if i < j + 1 then m + 1 else m)) (j := j) (e := 0) k hjk
            (by
              intro i _ hij
              have : (i < j + 1) = (i < j) := by apply propext; omega
              simp only [this])
            (by
              by_cases hx : j = x
              · simp only [if_pos hx]
              · have h3 := cnt_neg (fun h => hJ ⟨hx, h⟩)
                simp only [if_neg hx, if_neg (Nat.lt_irrefl j), if_pos (Nat.lt_succ_self j)]
                exact h3)
          rw [h2, ← ih']; exact h1
    have h := inner k (Nat.le_refl k)
    rw [Nat.succ_mul, h]
    exact nsum_congr k (fun i hi => by simp only [if_pos hi])

variable {k x E : Nat} {w : Nat → Nat → Nat} {Q : Nat → Prop}

/-- Every job at position `m` gets a free slot `t` with the same rank, and `t` is within `E` of `m`. -/
theorem slot_of_job (H1 : ∀ m, S k x w (m + 1) ≤ cnt Q (m + 1 + E)) (H2 : ∀ m, cnt Q (m + 1) ≤ S k x w (m + 1 + E))
    {i m : Nat} (hi : i < k) (hx : i ≠ x) (hm : hit (w i) m) :
    ∃ t, Q t ∧ cnt Q t = cnt (Job k x w) (m * k + i) ∧ t ≤ m + E ∧ m ≤ t + E := by
  have hJ : Job k x w (m * k + i) := by
    unfold Job; rw [code_mod m hi, code_div m hi]; exact ⟨hx, hm⟩
  have h1 : cnt (Job k x w) (m * k + i) < cnt (Job k x w) ((m + 1) * k) :=
    cnt_lt hJ (by rw [Nat.succ_mul]; omega)
  rw [cnt_job] at h1
  obtain ⟨t, ht, hQ, hc⟩ := cnt_find Q _ _ (Nat.lt_of_lt_of_le h1 (H1 m))
  refine ⟨t, hQ, hc, by omega, ?_⟩
  apply Decidable.byContradiction
  intro hlt
  have h2 : cnt (Job k x w) (m * k) ≤ cnt (Job k x w) (m * k + i) := cnt_mono _ (by omega)
  have h3 : cnt (Job k x w) ((t + 1 + E) * k) ≤ cnt (Job k x w) (m * k) :=
    cnt_mono _ (Nat.mul_le_mul_right k (by omega))
  rw [cnt_job] at h3
  have h4 := H2 t
  have h5 := cnt_pos hQ
  omega

/-- Every free slot gets a job of the same rank. -/
theorem job_of_slot (H2 : ∀ m, cnt Q (m + 1) ≤ S k x w (m + 1 + E)) (hk : 0 < k) {t : Nat} (hQ : Q t) :
    ∃ i m, i < k ∧ i ≠ x ∧ hit (w i) m ∧ cnt (Job k x w) (m * k + i) = cnt Q t := by
  have h1 := cnt_pos hQ
  have h2 := H2 t
  rw [← cnt_job] at h2
  obtain ⟨u, _, hJ, hc⟩ := cnt_find (Job k x w) (cnt Q t) _ (show cnt Q t < cnt (Job k x w) ((t + 1 + E) * k) by omega)
  refine ⟨u % k, u / k, Nat.mod_lt _ hk, hJ.1, hJ.2, ?_⟩
  rw [Nat.mul_comm, Nat.div_add_mod]
  exact hc

/-- Combinatorial core: counting conditions `H1`, `H2` give the partition. -/
theorem partition_of_counts (hk : 0 < k) (hpos : ∀ i n, i < k → 1 ≤ n → 1 ≤ w i n)
    (hinc : ∀ i, i < k → ∀ n, 1 ≤ n → w i n < w i (n + 1))
    (hQ : ∀ t, Q t ↔ 1 ≤ t ∧ ¬ (x < k ∧ hit (w x) t))
    (H1 : ∀ m, S k x w (m + 1) ≤ cnt Q (m + 1 + E)) (H2 : ∀ m, cnt Q (m + 1) ≤ S k x w (m + 1 + E)) :
    ∃ s : Nat → Nat → Nat, IsPartition k s ∧ (∀ n, x < k → s x n = w x n) ∧ ∀ i, i < k → Within E (s i) (w i) := by
  -- choose the slot of each job
  have hch : ∀ i m, ∃ t, i < k → i ≠ x → hit (w i) m →
      Q t ∧ cnt Q t = cnt (Job k x w) (m * k + i) ∧ t ≤ m + E ∧ m ≤ t + E := by
    intro i m
    by_cases h : i < k ∧ i ≠ x ∧ hit (w i) m
    · obtain ⟨t, ht⟩ := slot_of_job H1 H2 h.1 h.2.1 h.2.2
      exact ⟨t, fun _ _ _ => ht⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  have hch' : ∃ T : Nat → Nat → Nat, ∀ i m, i < k → i ≠ x → hit (w i) m →
      Q (T i m) ∧ cnt Q (T i m) = cnt (Job k x w) (m * k + i) ∧ T i m ≤ m + E ∧ m ≤ T i m + E :=
    ⟨fun i m => Classical.choose (hch i m), fun i m => Classical.choose_spec (hch i m)⟩
  obtain ⟨T, hT⟩ := hch'
  have hhit : ∀ i n, 1 ≤ n → hit (w i) (w i n) := fun i n hn => ⟨n, hn, rfl⟩
  have job : ∀ i n, i < k → i ≠ x → 1 ≤ n → Job k x w (w i n * k + i) := by
    intro i n hi hx hn
    unfold Job; rw [code_mod _ hi, code_div _ hi]; exact ⟨hx, hhit i n hn⟩
  refine ⟨fun i n => if i = x then w x n else T i (w i n), ⟨?_, ?_, ?_⟩, fun n _ => by simp, ?_⟩
  · -- positive
    intro i n hi hn
    by_cases hx : i = x
    · simp only [if_pos hx]; exact hpos x n (hx ▸ hi) hn
    · simp only [if_neg hx]
      exact ((hQ _).mp (hT i (w i n) hi hx (hhit i n hn)).1).1
  · -- increasing
    intro i n hi hn
    by_cases hx : i = x
    · simp only [if_pos hx]; exact hinc x (hx ▸ hi) n hn
    · simp only [if_neg hx]
      have a1 := hT i (w i n) hi hx (hhit i n hn)
      have a2 := hT i (w i (n + 1)) hi hx (hhit i (n + 1) (by omega))
      have h1 := cnt_lt (job i n hi hx hn) (v := w i (n + 1) * k + i)
        (by have := Nat.mul_lt_mul_of_pos_right (hinc i hi n hn) hk; omega)
      apply Decidable.byContradiction
      intro hle
      have h2 := cnt_mono Q (Nat.le_of_not_lt hle)
      omega
  · -- covers
    intro m hm
    by_cases hmx : x < k ∧ hit (w x) m
    · obtain ⟨hxk, n, hn, hw⟩ := hmx
      refine ⟨x, n, ⟨hxk, hn, by simp [hw]⟩, ?_⟩
      intro i' n' hi' hn' hs
      by_cases hx : i' = x
      · subst hx
        simp only at hs
        exact ⟨rfl, inc_inj (hinc i' hxk) hn' hn (by simpa [hw] using hs)⟩
      · simp only [if_neg hx] at hs
        have a1 := (hT i' (w i' n') hi' hx (hhit i' n' hn')).1
        rw [hs] at a1
        exact absurd ⟨hxk, n, hn, hw⟩ ((hQ m).mp a1).2
    · have hQm : Q m := (hQ m).mpr ⟨hm, hmx⟩
      obtain ⟨i, p, hi, hx, ⟨n, hn, hw⟩, hc⟩ := job_of_slot H2 hk hQm
      subst hw
      have a1 := hT i (w i n) hi hx (hhit i n hn)
      refine ⟨i, n, ⟨hi, hn, ?_⟩, ?_⟩
      · simp only [if_neg hx]
        exact cnt_inj a1.1 hQm (by omega)
      · intro i' n' hi' hn' hs
        by_cases hx' : i' = x
        · subst hx'
          simp only at hs
          exact absurd ⟨hi', n', hn', by simpa using hs⟩ hmx
        · simp only [if_neg hx'] at hs
          have a2 := hT i' (w i' n') hi' hx' (hhit i' n' hn')
          rw [hs] at a2
          have h1 : w i' n' * k + i' = w i n * k + i :=
            cnt_inj (job i' n' hi' hx' hn') (job i n hi hx hn) (by omega)
          have h2 : i' = i := by
            have := congrArg (· % k) h1
            simpa only [code_mod _ hi', code_mod _ hi] using this
          have h3 : w i' n' = w i n := by
            have := congrArg (· / k) h1
            simpa only [code_div _ hi', code_div _ hi] using this
          subst h2
          exact ⟨rfl, inc_inj (hinc i' hi') hn' hn h3⟩
  · -- error at most E
    intro i hi n hn
    by_cases hx : i = x
    · subst hx; simp only; exact ⟨by simp, by simp⟩
    · simp only [if_neg hx]
      exact (hT i (w i n) hi hx (hhit i n hn)).2.2

end Assignment

/-! ## Webster sequences in an ordered field -/

section Field

variable {R : Type u} [Lean.Grind.Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R]
  [Lean.Grind.OrderedRing R]

theorem half_add : (1 : R) / 2 + 1 / 2 = 1 := by
  have : (0 : R) < 2 := by grind
  grind

/-- The defining inequalities without division. -/
theorem webster_mul {d : R} {w : Nat → Nat} (hd : 0 < d) (h : IsWebster d w) {n : Nat} (hn : 1 ≤ n) :
    (n : R) - 1 / 2 ≤ (w n : R) * d ∧ (w n : R) * d < (n : R) - 1 / 2 + d := by
  obtain ⟨h1, h2⟩ := h n hn
  have hdne : d ≠ 0 := by grind
  have e : ((n : R) - 1 / 2) / d * d = (n : R) - 1 / 2 := by
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Semiring.mul_assoc, Lean.Grind.Field.inv_mul_cancel hdne,
      Lean.Grind.Semiring.mul_one]
  have h3 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right h1 (by grind : 0 ≤ d)
  have h4 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h2 hd
  rw [e] at h3
  rw [Lean.Grind.Semiring.right_distrib, e, Lean.Grind.Semiring.one_mul] at h4
  exact ⟨h3, h4⟩

theorem webster_pos {d : R} {w : Nat → Nat} (hd : 0 < d) (h : IsWebster d w) {n : Nat} (hn : 1 ≤ n) : 1 ≤ w n := by
  have h1 := (webster_mul hd h hn).1
  have h2 : ((1 : Nat) : R) ≤ (n : R) := Lean.Grind.OrderedRing.natCast_le_natCast_of_le 1 n hn
  rw [Lean.Grind.Semiring.natCast_one] at h2
  have hh := half_add (R := R)
  apply Decidable.byContradiction
  intro h0
  have h3 : w n = 0 := by omega
  rw [h3, Lean.Grind.Semiring.natCast_zero, Lean.Grind.Semiring.zero_mul] at h1
  have : (0 : R) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  grind

theorem webster_inc {d : R} {w : Nat → Nat} (hd : 0 < d) (hd1 : d ≤ 1) (h : IsWebster d w) {n : Nat} (hn : 1 ≤ n) :
    w n < w (n + 1) := by
  have h1 := (webster_mul hd h hn).2
  have h2 := (webster_mul hd h (show 1 ≤ n + 1 by omega)).1
  rw [Lean.Grind.Semiring.natCast_succ] at h2
  apply Decidable.byContradiction
  intro hle
  have h3 : ((w (n + 1) : Nat) : R) ≤ ((w n : Nat) : R) :=
    Lean.Grind.OrderedRing.natCast_le_natCast_of_le _ _ (by omega)
  have h4 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right h3 (by grind : 0 ≤ d)
  grind

/-- The counting function of a Webster sequence is `m * d` rounded to the nearest integer. -/
theorem webster_count {d : R} {w : Nat → Nat} (hd : 0 < d) (hd1 : d ≤ 1) (h : IsWebster d w) (m : Nat) :
    2 * ((cnt (hit w) (m + 1) : Nat) : R) ≤ 2 * ((m : R) * d) + 1 ∧
    2 * ((m : R) * d) < 2 * ((cnt (hit w) (m + 1) : Nat) : R) + 1 := by
  have hinc : ∀ n, 1 ≤ n → w n < w (n + 1) := fun n hn => webster_inc hd hd1 h hn
  obtain ⟨h1, h2⟩ := cnt_hit hinc (m + 1)
  have hh := half_add (R := R)
  have hd0 : (0 : R) ≤ d := by grind
  constructor
  · rcases h1 with h1 | h1
    · rw [h1, Lean.Grind.Semiring.natCast_zero]
      have h3 := Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.natCast_nonneg (R := R) (a := m)) hd0
      have : (0 : R) < 1 := Lean.Grind.OrderedRing.zero_lt_one
      grind
    · by_cases h0 : cnt (hit w) (m + 1) = 0
      · rw [h0, Lean.Grind.Semiring.natCast_zero]
        have h3 := Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.natCast_nonneg (R := R) (a := m)) hd0
        have : (0 : R) < 1 := Lean.Grind.OrderedRing.zero_lt_one
        grind
      · have h3 := (webster_mul hd h (show 1 ≤ cnt (hit w) (m + 1) by omega)).1
        have h4 : ((w (cnt (hit w) (m + 1)) : Nat) : R) ≤ (m : R) :=
          Lean.Grind.OrderedRing.natCast_le_natCast_of_le _ _ (by omega)
        have h5 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right h4 hd0
        grind
  · have h3 := (webster_mul hd h (show 1 ≤ cnt (hit w) (m + 1) + 1 by omega)).2
    have h4 : (((m + 1 : Nat)) : R) ≤ ((w (cnt (hit w) (m + 1) + 1) : Nat) : R) :=
      Lean.Grind.OrderedRing.natCast_le_natCast_of_le _ _ h2
    have h5 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right h4 hd0
    rw [Lean.Grind.Semiring.natCast_succ] at h3 h5
    grind

/-! ### Sums of densities -/

theorem total_nonneg {d : Nat → R} : ∀ k, (∀ i, i < k → 0 < d i) → 0 ≤ total d k := by
  intro k
  induction k with
  | zero => intro _; simp only [total]; grind
  | succ k ih =>
    intro h
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    simp only [total]; grind

theorem le_total {d : Nat → R} : ∀ k, (∀ i, i < k → 0 < d i) → ∀ j, j < k → d j ≤ total d k := by
  intro k
  induction k with
  | zero => intro _ j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
    intro h j hj
    have h0 := total_nonneg k (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    simp only [total]
    by_cases hjk : j = k
    · subst hjk; grind
    · have h1 := ih (fun i hi => h i (by omega)) j (by omega)
      grind

/-- The two bounds for the sum of the counting functions, with the index `x` left out. -/
theorem S_bounds {d : Nat → R} {w : Nat → Nat → Nat} (x m : Nat) : ∀ k, (∀ i, i < k → 0 < d i) →
    (∀ i, i < k → d i ≤ 1) → (∀ i, i < k → IsWebster (d i) (w i)) →
    2 * ((S k x w (m + 1) : Nat) : R) ≤
      2 * ((m : R) * total (fun i => if i = x then 0 else d i) k) + ((nsum (fun i => if i = x then 0 else 1) k : Nat) : R) ∧
    2 * ((m : R) * total (fun i => if i = x then 0 else d i) k) ≤
      2 * ((S k x w (m + 1) : Nat) : R) + ((nsum (fun i => if i = x then 0 else 1) k : Nat) : R) := by
  intro k
  induction k with
  | zero =>
    intro _ _ _
    simp only [S, nsum, total, Lean.Grind.Semiring.natCast_zero]
    constructor <;> grind
  | succ k ih =>
    intro h h1 hw
    obtain ⟨a1, a2⟩ := ih (fun i hi => h i (by omega)) (fun i hi => h1 i (by omega)) (fun i hi => hw i (by omega))
    simp only [S, nsum, total] at a1 a2 ⊢
    by_cases hx : k = x
    · simp only [if_pos hx, Nat.add_zero]
      constructor <;> grind
    · simp only [if_neg hx, Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_one]
      obtain ⟨b1, b2⟩ := webster_count (h k (by omega)) (h1 k (by omega)) (hw k (by omega)) m
      constructor <;> grind

theorem total_without {d : Nat → R} (x : Nat) : ∀ k,
    (x < k → total (fun i => if i = x then 0 else d i) k + d x = total d k) ∧
    (k ≤ x → total (fun i => if i = x then 0 else d i) k = total d k) := by
  intro k
  induction k with
  | zero => exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | succ k ih =>
    simp only [total]
    constructor
    · intro hx
      by_cases hk : k = x
      · have := ih.2 (by omega)
        rw [if_pos hk, this, hk]; grind
      · have := ih.1 (by omega)
        rw [if_neg hk]; grind
    · intro hx
      have := ih.2 (by omega)
      rw [if_neg (by omega), this]

theorem ones_without (x : Nat) : ∀ k,
    (x < k → nsum (fun i => if i = x then 0 else 1) k + 1 = k) ∧
    (k ≤ x → nsum (fun i => if i = x then 0 else 1) k = k) := by
  intro k
  induction k with
  | zero => exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | succ k ih =>
    simp only [nsum]
    constructor
    · intro hx
      by_cases hk : k = x
      · have := ih.2 (by omega)
        rw [if_pos hk, this]
      · have := ih.1 (by omega)
        rw [if_neg hk]; omega
    · intro hx
      have := ih.2 (by omega)
      rw [if_neg (by omega), this]

theorem cnt_all (m : Nat) : cnt (fun t => 1 ≤ t) (m + 1) = m := by
  induction m with
  | zero => rw [cnt_neg (by omega)]; rfl
  | succ m ih => rw [cnt_pos (by omega), ih]

theorem cnt_compl {v : Nat → Nat} (hv : ∀ n, 1 ≤ n → 1 ≤ v n) (m : Nat) :
    cnt (fun t => 1 ≤ t ∧ ¬ hit v t) (m + 1) + cnt (hit v) (m + 1) = m := by
  induction m with
  | zero =>
    have h0 : ¬ hit v 0 := fun ⟨n, hn, h⟩ => by have := hv n hn; omega
    rw [cnt_neg (by omega), cnt_neg h0]; rfl
  | succ m ih =>
    by_cases h : hit v (m + 1)
    · rw [cnt_neg (fun h' => h'.2 h), cnt_pos h]; omega
    · rw [cnt_pos ⟨by omega, h⟩, cnt_neg h]; omega

theorem lt_of_two_mul_lt {a b : Nat} (h : 2 * (a : R) < 2 * (b : R)) : a < b := by
  apply Lean.Grind.OrderedRing.lt_of_natCast_lt_natCast (R := R)
  grind

theorem arith1 {s c m e k q o : R} (hE : k - 2 < 2 * e * (1 - q)) (ho : o + 1 = k)
    (c2 : 2 * s ≤ 2 * (m * (1 - q)) + o) (c3 : 2 * c ≤ 2 * ((m + e) * q) + 1) : 2 * (s + c) < 2 * (m + e + 1) := by
  grind

theorem arith2 {s c m e k q o : R} (hE : k - 2 < 2 * e * (1 - q)) (ho : o + 1 = k)
    (c2 : 2 * ((m + e) * (1 - q)) ≤ 2 * s + o) (c3 : 2 * (m * q) < 2 * c + 1) : 2 * m < 2 * (s + c + 1) := by
  grind

/-! ### Helpers for the final theorems -/

theorem partition_congr {k : Nat} {s s' : Nat → Nat → Nat} (h : ∀ i, i < k → s i = s' i) (hs : IsPartition k s) :
    IsPartition k s' := by
  refine ⟨fun i n hi hn => h i hi ▸ hs.positive i n hi hn, fun i n hi hn => h i hi ▸ hs.increasing i n hi hn, ?_⟩
  intro m hm
  obtain ⟨i, n, ⟨hi, hn, hsm⟩, hu⟩ := hs.covers m hm
  exact ⟨i, n, ⟨hi, hn, h i hi ▸ hsm⟩, fun i' n' hi' hn' h' => hu i' n' hi' hn' (by rw [h i' hi']; exact h')⟩

theorem partition_disjoint {k : Nat} {s : Nat → Nat → Nat} (hs : IsPartition k s) {i j n m : Nat} (hi : i < k)
    (hj : j < k) (hn : 1 ≤ n) (hm : 1 ≤ m) (h : s i n = s j m) : i = j ∧ n = m := by
  obtain ⟨p, q, _, hu⟩ := hs.covers (s i n) (hs.positive i n hi hn)
  have h1 := hu i n hi hn rfl
  have h2 := hu j m hj hm h.symm
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

theorem pigeonhole : ∀ (N k : Nat) (f : Nat → Nat), (∀ i, i < k → f i < N) →
    (∀ i j, i < k → j < k → f i = f j → i = j) → k ≤ N := by
  intro N
  induction N with
  | zero =>
    intro k f h _
    apply Decidable.byContradiction
    intro hk
    exact absurd (h 0 (by omega)) (Nat.not_lt_zero _)
  | succ N ih =>
    intro k f h hinj
    by_cases hN : ∃ i, i < k ∧ f i = N
    · obtain ⟨p, hp, hfp⟩ := hN
      have h1 : k - 1 ≤ N := by
        apply ih (k - 1) (fun i => if i = p then f (k - 1) else f i)
        · intro i hi
          by_cases hip : i = p
          · simp only [if_pos hip]
            have h2 := h (k - 1) (by omega)
            have h3 : f (k - 1) ≠ N := fun h4 => by
              have := hinj (k - 1) p (by omega) hp (h4.trans hfp.symm); omega
            omega
          · simp only [if_neg hip]
            have h2 := h i (by omega)
            have h3 : f i ≠ N := fun h4 => hip (hinj i p (by omega) hp (h4.trans hfp.symm))
            omega
        · intro i j hi hj hij
          by_cases hip : i = p <;> by_cases hjp : j = p
          · omega
          · simp only [if_pos hip, if_neg hjp] at hij
            have := hinj (k - 1) j (by omega) (by omega) hij; omega
          · simp only [if_neg hip, if_pos hjp] at hij
            have := hinj i (k - 1) (by omega) (by omega) hij; omega
          · simp only [if_neg hip, if_neg hjp] at hij
            exact hinj i j (by omega) (by omega) hij
      omega
    · have : k ≤ N := ih k f (fun i hi => by
        have h2 := h i hi
        have h3 : f i ≠ N := fun h4 => hN ⟨i, hi, h4⟩
        omega) hinj
      omega

theorem nat_ceil (x : R) (h0 : 0 < x + 1) : ∀ N : Nat, x ≤ (N : R) → ∃ m : Nat, x ≤ (m : R) ∧ (m : R) < x + 1 := by
  intro N
  induction N with
  | zero => intro h; exact ⟨0, h, by rw [Lean.Grind.Semiring.natCast_zero]; exact h0⟩
  | succ N ih =>
    intro h
    by_cases hN : x ≤ (N : R)
    · exact ih hN
    · exact ⟨N + 1, h, by rw [Lean.Grind.Semiring.natCast_succ]; grind⟩

theorem ceil_unique {x : R} {a b : Nat} (ha : x ≤ (a : R)) (ha' : (a : R) < x + 1) (hb : x ≤ (b : R))
    (hb' : (b : R) < x + 1) : a = b := by
  have h1 : a < b + 1 := by
    apply Lean.Grind.OrderedRing.lt_of_natCast_lt_natCast (R := R)
    rw [Lean.Grind.Semiring.natCast_succ]; grind
  have h2 : b < a + 1 := by
    apply Lean.Grind.OrderedRing.lt_of_natCast_lt_natCast (R := R)
    rw [Lean.Grind.Semiring.natCast_succ]; grind
  omega

theorem quarter_first {w : Nat → Nat} (h : IsWebster ((1 : R) / 4) w) : w 1 = 2 := by
  have h4 : (0 : R) < 1 / 4 := by grind
  obtain ⟨h1, h2⟩ := webster_mul h4 h (Nat.le_refl 1)
  rw [Lean.Grind.Semiring.natCast_one] at h1 h2
  have t : ((2 : Nat) : R) = 2 := (Lean.Grind.Semiring.ofNat_eq_natCast 2).symm
  exact ceil_unique (x := (2 : R)) (by grind) (by grind) (by rw [t]; grind) (by rw [t]; grind)

theorem half_terms {w : Nat → Nat} (h : IsWebster ((1 : R) / 2) w) : w 1 = 1 ∧ w 2 = 3 := by
  have h4 : (0 : R) < 1 / 2 := by grind
  obtain ⟨h1, h2⟩ := webster_mul h4 h (Nat.le_refl 1)
  obtain ⟨h3, h5⟩ := webster_mul h4 h (show 1 ≤ 2 by omega)
  have t : ((2 : Nat) : R) = 2 := (Lean.Grind.Semiring.ofNat_eq_natCast 2).symm
  have t3 : ((3 : Nat) : R) = 3 := (Lean.Grind.Semiring.ofNat_eq_natCast 3).symm
  rw [Lean.Grind.Semiring.natCast_one] at h1 h2
  rw [t] at h3 h5
  constructor
  · exact ceil_unique (x := (1 : R)) (by grind) (by grind) (by rw [Lean.Grind.Semiring.natCast_one]; grind)
      (by rw [Lean.Grind.Semiring.natCast_one]; grind)
  · exact ceil_unique (x := (3 : R)) (by grind) (by grind) (by rw [t3]; grind) (by rw [t3]; grind)

/-! ## Final theorems -/

/-- **k sequences, sequence `x` exact.** For all positive densities `d 0 + ... + d (k-1) = 1` and every `E` with
`k - 2 < 2 E (1 - d x)`, the positive integers have a partition into the exact Webster sequence of `d x` and `k - 1`
sequences whose n-th terms differ from the n-th terms of the other Webster sequences by at most `E`. -/
theorem webster_one_exact (k x E : Nat) (d : Nat → R) (w : Nat → Nat → Nat)
    (hpos : ∀ i, i < k → 0 < d i) (hsum : total d k = 1) (hw : ∀ i, i < k → IsWebster (d i) (w i))
    (hx : x < k) (hE : (k : R) - 2 < 2 * (E : R) * (1 - d x)) :
    ∃ s : Nat → Nat → Nat, IsPartition k s ∧ (∀ n, s x n = w x n) ∧ ∀ i, i < k → Within E (s i) (w i) := by
  have hle : ∀ i, i < k → d i ≤ 1 := fun i hi => hsum ▸ le_total k hpos i hi
  have hp : ∀ i n, i < k → 1 ≤ n → 1 ≤ w i n := fun i n hi hn => webster_pos (hpos i hi) (hw i hi) hn
  have hD := (total_without (d := d) x k).1 hx
  have hO := (ones_without x k).1 hx
  have hO' : ((nsum (fun i => if i = x then 0 else 1) k : Nat) : R) + 1 = (k : R) := by
    rw [← Lean.Grind.Semiring.natCast_succ, hO]
  rw [hsum] at hD
  have hT : total (fun i => if i = x then 0 else d i) k = 1 - d x := by grind
  obtain ⟨s, h1, h2, h3⟩ := partition_of_counts (k := k) (x := x) (E := E) (w := w)
    (Q := fun t => 1 ≤ t ∧ ¬ hit (w x) t) (by omega) hp
    (fun i hi n hn => webster_inc (hpos i hi) (hle i hi) (hw i hi) hn)
    (fun t => by
      constructor
      · exact fun h => ⟨h.1, fun h' => h.2 h'.2⟩
      · exact fun h => ⟨h.1, fun h' => h.2 ⟨hx, h'⟩⟩)
    (by
      intro m
      have c1 := cnt_compl (v := w x) (fun n hn => hp x n hx hn) (m + E)
      have c2 := (S_bounds (d := d) (w := w) x m k hpos hle hw).1
      have c3 := (webster_count (hpos x hx) (hle x hx) (hw x hx) (m + E)).1
      have c4 : S k x w (m + 1) + cnt (hit (w x)) (m + E + 1) < m + E + 1 := by
        apply lt_of_two_mul_lt (R := R)
        rw [hT] at c2
        simp only [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_one] at c3 ⊢
        exact arith1 hE hO' c2 c3
      have e : m + 1 + E = m + E + 1 := by omega
      rw [e]; omega)
    (by
      intro m
      have c1 := cnt_compl (v := w x) (fun n hn => hp x n hx hn) m
      have c2 := (S_bounds (d := d) (w := w) x (m + E) k hpos hle hw).2
      have c3 := (webster_count (hpos x hx) (hle x hx) (hw x hx) m).2
      have c4 : m < S k x w (m + E + 1) + cnt (hit (w x)) (m + 1) + 1 := by
        apply lt_of_two_mul_lt (R := R)
        rw [hT] at c2
        simp only [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_one] at c2 ⊢
        exact arith2 hE hO' c2 c3
      have e : m + 1 + E = m + E + 1 := by omega
      rw [e]; omega)
  exact ⟨s, h1, fun n => h2 n hx, h3⟩

/-- **k sequences, no exact sequence.** For all positive densities `d 0 + ... + d (k-1) = 1`, the positive integers have a
partition into `k` sequences whose n-th terms differ from the n-th terms of the Webster sequences by at most `⌊k/2⌋`. -/
theorem webster_all_perturbed (k : Nat) (d : Nat → R) (w : Nat → Nat → Nat) (hk : 1 ≤ k)
    (hpos : ∀ i, i < k → 0 < d i) (hsum : total d k = 1) (hw : ∀ i, i < k → IsWebster (d i) (w i)) :
    ∃ s : Nat → Nat → Nat, IsPartition k s ∧ ∀ i, i < k → Within (k / 2) (s i) (w i) := by
  have hle : ∀ i, i < k → d i ≤ 1 := fun i hi => hsum ▸ le_total k hpos i hi
  have hD := (total_without (d := d) k k).2 (Nat.le_refl k)
  have hO := (ones_without k k).2 (Nat.le_refl k)
  rw [hsum] at hD
  obtain ⟨s, h1, _, h3⟩ := partition_of_counts (k := k) (x := k) (E := k / 2) (w := w)
    (Q := fun t => 1 ≤ t) (by omega) (fun i n hi hn => webster_pos (hpos i hi) (hw i hi) hn)
    (fun i hi n hn => webster_inc (hpos i hi) (hle i hi) (hw i hi) hn)
    (fun t => ⟨fun h => ⟨h, fun h' => Nat.lt_irrefl _ h'.1⟩, fun h => h.1⟩)
    (by
      intro m
      have c2 := (S_bounds (d := d) (w := w) k m k hpos hle hw).1
      rw [hD, hO] at c2
      have e : m + 1 + k / 2 = m + k / 2 + 1 := by omega
      rw [e, cnt_all]
      have c4 : 2 * S k k w (m + 1) < 2 * m + k + 1 := by
        apply lt_of_two_mul_lt (R := R)
        simp only [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_one, Lean.Grind.Semiring.natCast_mul]
        have t : (((2 : Nat)) : R) = 2 := (Lean.Grind.Semiring.ofNat_eq_natCast 2).symm
        rw [t]
        have : (0 : R) < 1 := Lean.Grind.OrderedRing.zero_lt_one
        grind
      omega)
    (by
      intro m
      have c2 := (S_bounds (d := d) (w := w) k (m + k / 2) k hpos hle hw).2
      rw [hD, hO] at c2
      have e : m + 1 + k / 2 = m + k / 2 + 1 := by omega
      rw [e, cnt_all]
      have c4 : 2 * (m + k / 2) < 2 * S k k w (m + k / 2 + 1) + k + 1 := by
        apply lt_of_two_mul_lt (R := R)
        simp only [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_one, Lean.Grind.Semiring.natCast_mul] at c2 ⊢
        have t : (((2 : Nat)) : R) = 2 := (Lean.Grind.Semiring.ofNat_eq_natCast 2).symm
        rw [t]
        have : (0 : R) < 1 := Lean.Grind.OrderedRing.zero_lt_one
        grind
      omega)
  exact ⟨s, h1, h3⟩

/-- **Main theorem: the answer to the open question.** Let `α, β, γ` be positive, `α + β + γ = 1`, `α < 1/2`; they can be
rational or irrational, and there is no other condition on `β, γ`. Let `a, b, c` be the Webster sequences of `α, β, γ`.
Then the positive integers have a partition into the exact sequence `a` and two sequences `b'`, `c'` with
`|b' n - b n| ≤ 1` and `|c' n - c n| ≤ 1` for every `n ≥ 1`. -/
theorem webster_three {α β γ : R} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = 1) (hhalf : α < 1 / 2)
    {a b c : Nat → Nat} (ha : IsWebster α a) (hb : IsWebster β b) (hc : IsWebster γ c) :
    ∃ b' c' : Nat → Nat, IsPartition 3 (triple a b' c') ∧ Within 1 b' b ∧ Within 1 c' c := by
  have hh := half_add (R := R)
  have h3 : ((3 : Nat) : R) = 3 := (Lean.Grind.Semiring.ofNat_eq_natCast 3).symm
  obtain ⟨s, h1, h2, h4⟩ := webster_one_exact 3 0 1 (triple α β γ) (triple a b c)
    (fun i hi => by
      match i, hi with
      | 0, _ => exact hα
      | 1, _ => exact hβ
      | 2, _ => exact hγ)
    (by simp only [total, triple]; grind)
    (fun i hi => by
      match i, hi with
      | 0, _ => exact ha
      | 1, _ => exact hb
      | 2, _ => exact hc)
    (by omega)
    (by rw [h3, Lean.Grind.Semiring.natCast_one]; simp only [triple]; grind)
  refine ⟨s 1, s 2, partition_congr (fun i hi => ?_) h1, h4 1 (by omega), h4 2 (by omega)⟩
  match i, hi with
  | 0, _ => exact funext h2
  | 1, _ => rfl
  | 2, _ => rfl

/-- **The limit 1/2 is sharp.** For `(α, β, γ) = (1/2, 1/4, 1/4)` there is no such partition. -/
theorem half_is_sharp {a b c : Nat → Nat} (ha : IsWebster ((1 : R) / 2) a) (hb : IsWebster ((1 : R) / 4) b)
    (hc : IsWebster ((1 : R) / 4) c) :
    ¬ ∃ b' c' : Nat → Nat, IsPartition 3 (triple a b' c') ∧ Within 1 b' b ∧ Within 1 c' c := by
  intro ⟨b', c', hp, h1, h2⟩
  obtain ⟨a1, a2⟩ := half_terms ha
  have eb := quarter_first hb
  have ec := quarter_first hc
  have k1 := h1 1 (Nat.le_refl 1)
  have k2 := h2 1 (Nat.le_refl 1)
  have n1 : b' 1 ≠ a 1 := fun h => by
    have := (partition_disjoint hp (i := 1) (j := 0) (by omega) (by omega) (Nat.le_refl 1) (Nat.le_refl 1) h).1; omega
  have n2 : b' 1 ≠ a 2 := fun h => by
    have := (partition_disjoint hp (i := 1) (j := 0) (n := 1) (m := 2) (by omega) (by omega) (by omega) (by omega) h).1
    omega
  have n3 : c' 1 ≠ a 1 := fun h => by
    have := (partition_disjoint hp (i := 2) (j := 0) (by omega) (by omega) (Nat.le_refl 1) (Nat.le_refl 1) h).1; omega
  have n4 : c' 1 ≠ a 2 := fun h => by
    have := (partition_disjoint hp (i := 2) (j := 0) (n := 1) (m := 2) (by omega) (by omega) (by omega) (by omega) h).1
    omega
  have h : b' 1 = c' 1 := by omega
  have := (partition_disjoint hp (i := 1) (j := 2) (by omega) (by omega) (Nat.le_refl 1) (Nat.le_refl 1) h).1
  omega

/-- **The bound `⌊k/2⌋` is the best possible.** For `k` equal densities `1/k`, each partition into `k` sequences with error at
most `E` has `E ≥ ⌊k/2⌋`. -/
theorem floor_half_is_optimal (k E : Nat) (hk : 1 ≤ k) (w s : Nat → Nat → Nat)
    (hw : ∀ i, i < k → IsWebster ((1 : R) / (k : R)) (w i)) (hs : IsPartition k s)
    (hE : ∀ i, i < k → Within E (s i) (w i)) : k / 2 ≤ E := by
  have hsame : ∀ i, i < k → w i 1 = w 0 1 := fun i hi =>
    ceil_unique (hw i hi 1 (Nat.le_refl 1)).1 (hw i hi 1 (Nat.le_refl 1)).2 (hw 0 (by omega) 1 (Nat.le_refl 1)).1
      (hw 0 (by omega) 1 (Nat.le_refl 1)).2
  have h := pigeonhole (2 * E + 1) k (fun i => s i 1 + E - w 0 1)
    (fun i hi => by
      have h1 := hE i hi 1 (Nat.le_refl 1)
      rw [hsame i hi] at h1
      show s i 1 + E - w 0 1 < 2 * E + 1
      omega)
    (fun i j hi hj hij => by
      have h1 := hE i hi 1 (Nat.le_refl 1)
      have h2 := hE j hj 1 (Nat.le_refl 1)
      rw [hsame i hi] at h1
      rw [hsame j hj] at h2
      have h3 : s i 1 + E - w 0 1 = s j 1 + E - w 0 1 := hij
      exact (partition_disjoint hs hi hj (Nat.le_refl 1) (Nat.le_refl 1) (by omega)).1)
  omega

/-- Webster sequences exist in each Archimedean ordered field (the rational numbers, the real numbers), so the theorems above are
not empty. -/
theorem webster_exists (harch : ∀ x : R, ∃ N : Nat, x ≤ (N : R)) {d : R} (hd : 0 < d) : ∃ w : Nat → Nat, IsWebster d w := by
  have h : ∀ n : Nat, ∃ m : Nat, 1 ≤ n → ((n : R) - 1 / 2) / d ≤ (m : R) ∧ (m : R) < ((n : R) - 1 / 2) / d + 1 := by
    intro n
    by_cases hn : 1 ≤ n
    · obtain ⟨N, hN⟩ := harch (((n : R) - 1 / 2) / d)
      have h1 : ((1 : Nat) : R) ≤ (n : R) := Lean.Grind.OrderedRing.natCast_le_natCast_of_le 1 n hn
      rw [Lean.Grind.Semiring.natCast_one] at h1
      have h2 : (0 : R) < (n : R) - 1 / 2 := by grind
      have h3 := Lean.Grind.OrderedRing.mul_pos h2 (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr hd)
      rw [← Lean.Grind.Field.div_eq_mul_inv] at h3
      obtain ⟨m, hm⟩ := nat_ceil _ (by grind) N hN
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hn⟩
  exact ⟨fun n => Classical.choose (h n), fun n hn => Classical.choose_spec (h n) hn⟩

end Field

/-- **Rational densities.** The main theorem for the rational numbers, with the Webster sequences included in the statement. -/
theorem webster_three_rational (α β γ : Rat) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = 1)
    (hhalf : α < 1 / 2) : ∃ a b c b' c' : Nat → Nat, IsWebster α a ∧ IsWebster β b ∧ IsWebster γ c ∧
      IsPartition 3 (triple a b' c') ∧ Within 1 b' b ∧ Within 1 c' c := by
  have harch : ∀ x : Rat, ∃ N : Nat, x ≤ (N : Rat) := by
    intro x
    refine ⟨x.ceil.toNat, Rat.le_trans Rat.le_ceil ?_⟩
    have h : x.ceil ≤ (x.ceil.toNat : Int) := Int.self_le_toNat _
    have h' := Rat.intCast_le_intCast.mpr h
    exact h'
  obtain ⟨a, ha⟩ := webster_exists harch hα
  obtain ⟨b, hb⟩ := webster_exists harch hβ
  obtain ⟨c, hc⟩ := webster_exists harch hγ
  obtain ⟨b', c', h⟩ := webster_three hα hβ hγ hsum hhalf ha hb hc
  exact ⟨a, b, c, b', c', ha, hb, hc, h⟩

/-- The example of the paper, `(7/20, 3/20, 1/2)`, where the algorithm of the paper gives an error of 2 or more. -/
theorem paper_example : ∃ a b c b' c' : Nat → Nat, IsWebster (7 / 20 : Rat) a ∧ IsWebster (3 / 20 : Rat) b ∧
    IsWebster (1 / 2 : Rat) c ∧ IsPartition 3 (triple a b' c') ∧ Within 1 b' b ∧ Within 1 c' c :=
  webster_three_rational (7 / 20) (3 / 20) (1 / 2) (by grind) (by grind) (by grind) (by grind) (by grind)

end Webster

#print axioms Webster.webster_one_exact
#print axioms Webster.webster_all_perturbed
#print axioms Webster.webster_three
#print axioms Webster.half_is_sharp
#print axioms Webster.floor_half_is_optimal
#print axioms Webster.webster_exists
#print axioms Webster.webster_three_rational
#print axioms Webster.paper_example
