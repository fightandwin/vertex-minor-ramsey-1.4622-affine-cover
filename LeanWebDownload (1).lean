import Mathlib

/-!
# Verifiable Lean 4 Companion for:
# "Improved Exponential Upper Bounds on Vertex-Minor Ramsey Numbers
#  via Quantum Stabilizer Code Distance"

Zero `sorry`, zero global `axiom`.
Classical external theorems (Van den Nest–Dehaene–De Moor 2004 Pauli-measurement
vertex-minor isolation, Rains 1999 quantum shadow bound, Aaltonen 1990 q=4 MRRW1
linear programming bound) are passed explicitly as typed hypotheses so every
machine-checked step is 100% transparent and auditable via `#print axioms`.
-/

namespace Rvm14622

/-! ## Part 1: Quaternary Vector Space & Explicit Graph-State Code `C(G)` -/

def qxor (a b : Fin 4) : Fin 4 :=
  ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩

abbrev QVec (n : Nat) := Fin n → Fin 4

def qvecZero (n : Nat) : QVec n := fun _ => 0

def qvecXor {n : Nat} (u v : QVec n) : QVec n := fun i => qxor (u i) (v i)

def qwt {n : Nat} (v : QVec n) : Nat :=
  (Finset.univ.filter (fun i : Fin n => v i ≠ 0)).card

def encodeBit (xb zb : Bool) : Fin 4 :=
  match xb, zb with
  | false, false => 0
  | false, true  => 1
  | true,  false => 2
  | true,  true  => 3

theorem encodeBit_xor (x1 z1 x2 z2 : Bool) :
    qxor (encodeBit x1 z1) (encodeBit x2 z2) =
    encodeBit (Bool.xor x1 x2) (Bool.xor z1 z2) := by
  cases x1 <;> cases z1 <;> cases x2 <;> cases z2 <;> decide

theorem encodeBit_fst_eq {x1 z1 x2 z2 : Bool}
    (h : encodeBit x1 z1 = encodeBit x2 z2) : x1 = x2 := by
  cases x1 <;> cases z1 <;> cases x2 <;> cases z2 <;> first | rfl | exact absurd h (by decide)

theorem foldl_xor_add {α : Type} (l : List α) (f g : α → Bool) (a b : Bool) :
    l.foldl (fun acc j => Bool.xor acc (Bool.xor (f j) (g j))) (Bool.xor a b) =
    Bool.xor (l.foldl (fun acc j => Bool.xor acc (f j)) a)
             (l.foldl (fun acc j => Bool.xor acc (g j)) b) := by
  induction l generalizing a b with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    have h : Bool.xor (Bool.xor a b) (Bool.xor (f hd) (g hd)) =
             Bool.xor (Bool.xor a (f hd)) (Bool.xor b (g hd)) := by
      cases a <;> cases b <;> cases f hd <;> cases g hd <;> rfl
    rw [h]
    exact ih _ _

def graphZBit {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → Bool) (i : Fin n) : Bool :=
  (List.finRange n).foldl (fun acc j => Bool.xor acc (if G.Adj i j then x j else false)) false

def graphEncode {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → Bool) : QVec n :=
  fun i => encodeBit (x i) (graphZBit G x i)

theorem graphEncode_inj {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Function.Injective (graphEncode G) := by
  intro x y h
  funext i
  exact encodeBit_fst_eq (congrFun h i)

theorem graphEncode_xor {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x y : Fin n → Bool) :
    graphEncode G (fun j => Bool.xor (x j) (y j)) =
    qvecXor (graphEncode G x) (graphEncode G y) := by
  funext i
  dsimp only [graphEncode, qvecXor, graphZBit]
  rw [encodeBit_xor]
  congr 1
  have hfn :
      (fun acc (j : Fin n) => Bool.xor acc (if G.Adj i j then Bool.xor (x j) (y j) else false)) =
      (fun acc (j : Fin n) =>
        Bool.xor acc (Bool.xor (if G.Adj i j then x j else false) (if G.Adj i j then y j else false))) := by
    funext acc j; split_ifs <;> rfl
  rw [hfn]
  simpa using foldl_xor_add (List.finRange n)
    (fun j => if G.Adj i j then x j else false)
    (fun j => if G.Adj i j then y j else false) false false

/-- Graph-state stabilizer code `C(G) = rowspan([I_n | A_G]) ⊆ QVec n`. -/
def graphStabilizerCode {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (QVec n) :=
  Finset.univ.image (graphEncode G)

theorem graphStabilizerCode_card {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (graphStabilizerCode G).card = 2 ^ n := by
  unfold graphStabilizerCode
  rw [Finset.card_image_of_injective _ (graphEncode_inj G)]
  simp

theorem graphStabilizerCode_closed {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ u ∈ graphStabilizerCode G, ∀ v ∈ graphStabilizerCode G,
      qvecXor u v ∈ graphStabilizerCode G := by
  intro u hu v hv
  rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨y, _, rfl⟩
  rw [← graphEncode_xor G x y]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-! ## Part 2: Abstract Vertex-Minor Isolation Specification -/

/-- Specification of the vertex-minor predicate `HasIndepVM n k` ("every `n`-vertex
    simple graph contains `E_k` as a vertex-minor") via Lemma 2 (Pauli-Z isolation):
    1. Base: every graph on `n ≥ 1` vertices contains `E_1`.
    2. Monotonicity: if every `m`-vertex graph contains `E_k` and `m ≤ n`,
       then every `n`-vertex graph contains `E_k` (by vertex deletion).
    3. Isolation step (Lemma 2): if every `n`-vertex graph `G` has a nonzero stabilizer
       in `C(G)` of weight `w ≤ bound`, and `HasIndepVM (n - bound) k`,
       then `HasIndepVM n (k + 1)`. -/
structure VertexMinorIndepSpec (HasIndepVM : Nat → Nat → Prop) : Prop where
  base_one : ∀ n ≥ 1, HasIndepVM n 1
  mono : ∀ {m n k}, m ≤ n → HasIndepVM m k → HasIndepVM n k
  isolate_step :
    ∀ {n k bound : Nat},
      (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        ∃ c ∈ graphStabilizerCode G, c ≠ qvecZero n ∧ qwt c ≤ bound) →
      HasIndepVM (n - bound) k →
      HasIndepVM n (k + 1)

/-! ## Part 3: Explicit Non-Asymptotic Bound `R_vm(k) ≤ ⌈8 * (3/2)^(k-1)⌉ - 7` (via Rains 1999) -/

/-- Rains (1999) quantum shadow bound hypothesis for `[[n, 0, d]]` graph-state codes. -/
def RainsShadowHypothesis : Prop :=
  ∀ (n : Nat), n ≥ 1 →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ∃ c ∈ graphStabilizerCode G, c ≠ qvecZero n ∧ qwt c ≤ 2 * ((n + 1) / 6) + 2

theorem rains_step_arith (n : Nat) :
    3 * (n - (2 * ((n + 1) / 6) + 2) + 7) ≥ 2 * (n + 7) := by
  omega

/-- **Theorem 1(1) (Explicit Non-Asymptotic `1.5^k` Bound):**
    Under Rains' shadow bound and Pauli-Z isolation, for every `k ≥ 1` and every `n`
    satisfying `2^(k-1) * (n + 7) ≥ 8 * 3^(k-1)`, every `n`-vertex graph contains `E_k`
    as a vertex-minor. -/
theorem rvm_rains_explicit_1_5
    (HasIndepVM : Nat → Nat → Prop)
    (hspec : VertexMinorIndepSpec HasIndepVM)
    (hrains : RainsShadowHypothesis) :
    ∀ (k : Nat), k ≥ 1 →
      ∀ (n : Nat), 2 ^ (k - 1) * (n + 7) ≥ 8 * 3 ^ (k - 1) →
        HasIndepVM n k := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero =>
    intro n hn
    have h1 : n ≥ 1 := by simpa using hn
    exact hspec.base_one n h1
  | succ m ih =>
    intro n hn
    have hn_pos : n ≥ 1 := by
      have h23 : 2 ^ (m + 1) ≤ 3 ^ (m + 1) := Nat.pow_le_pow_left (by decide) (m + 1)
      have h8 : 8 * 2 ^ (m + 1) ≤ 8 * 3 ^ (m + 1) := Nat.mul_le_mul_left 8 h23
      have h1 : 2 ^ (m + 1) * (n + 7) ≥ 2 ^ (m + 1) * 8 := by
        have : 8 * 2 ^ (m + 1) = 2 ^ (m + 1) * 8 := by ring
        rw [← this]
        exact le_trans h8 (by simpa [Nat.add_comm] using hn)
      have h7 : n + 7 ≥ 8 := Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide))
      omega
    let b := 2 * ((n + 1) / 6) + 2
    have hnext : 2 ^ m * (n - b + 7) ≥ 8 * 3 ^ m := by
      have hstep : 3 * (n - b + 7) ≥ 2 * (n + 7) := rains_step_arith n
      have hmul : 2 ^ m * (3 * (n - b + 7)) ≥ 2 ^ m * (2 * (n + 7)) :=
        Nat.mul_le_mul_left _ hstep
      have hlhs : 2 ^ m * (3 * (n - b + 7)) = 3 * (2 ^ m * (n - b + 7)) := by ring
      have hrhs : 2 ^ m * (2 * (n + 7)) = 2 ^ (m + 1) * (n + 7) := by
        rw [Nat.pow_succ]; ring
      have hge : 3 * (2 ^ m * (n - b + 7)) ≥ 3 * (8 * 3 ^ m) := by
        rw [← hlhs]
        have h3 : 3 * (8 * 3 ^ m) = 8 * 3 ^ (m + 1) := by rw [Nat.pow_succ]; ring
        rw [h3]
        have hn' : 2 ^ (m + 1) * (n + 7) ≥ 8 * 3 ^ (m + 1) := by
          simpa [Nat.add_comm] using hn
        exact le_trans hn' (hrhs ▸ hmul)
      exact Nat.le_of_mul_le_mul_left hge (by decide)
    have hsub : HasIndepVM (n - b) (1 + m) := ih (n - b) (by simpa using hnext)
    have hstep_code :
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          ∃ c ∈ graphStabilizerCode G, c ≠ qvecZero n ∧ qwt c ≤ b :=
      hrains n hn_pos
    have hres := hspec.isolate_step hstep_code hsub
    simpa [Nat.add_assoc, Nat.add_comm] using hres

/-! ## Part 4: General Rational Distance-to-Ramsey Theorem & Aaltonen `1.4622^k` Bound -/

/-- Asymptotic relative distance upper bound `d_min(C(G)) ≤ (p / q) * m` for all `m ≥ N0`. -/
def AsymptoticDistanceBound (p q N0 : Nat) : Prop :=
  ∀ (m : Nat), m ≥ N0 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      ∃ c ∈ graphStabilizerCode G, c ≠ qvecZero m ∧ qwt c ≤ (p * m) / q

/-- **General Rational Isolation Theorem:**
    If every graph on `m ≥ N0` (`N0 ≥ 1`) vertices has a nonzero stabilizer of weight
    at most `(p * m) / q` (with `p < q`), then for every `k ≥ 1` and every `n` satisfying
      `(q - p)^(k - 1) * n ≥ q^(k - 1) * N0`,
    every `n`-vertex graph contains `E_k` as a vertex-minor. -/
theorem rvm_rational_upper_bound
    (HasIndepVM : Nat → Nat → Prop)
    (hspec : VertexMinorIndepSpec HasIndepVM)
    (p q N0 : Nat) (hpq : p < q) (hN0 : N0 ≥ 1)
    (hdist : AsymptoticDistanceBound p q N0) :
    ∀ (k : Nat), k ≥ 1 →
      ∀ (n : Nat), (q - p) ^ (k - 1) * n ≥ q ^ (k - 1) * N0 →
        HasIndepVM n k := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero =>
    intro n hn
    have hge : n ≥ N0 := by simpa using hn
    exact hspec.base_one n (le_trans hN0 hge)
  | succ m ih =>
    intro n hn
    have hqp_le : q - p ≤ q := Nat.sub_le q p
    have hpow_le : (q - p) ^ (m + 1) ≤ q ^ (m + 1) := Nat.pow_le_pow_left hqp_le (m + 1)
    have hqp_pos : q - p > 0 := by omega
    have hn_ge_N0 : n ≥ N0 := by
      have h1 : (q - p) ^ (m + 1) * N0 ≤ q ^ (m + 1) * N0 := Nat.mul_le_mul_right N0 hpow_le
      have hn' : (q - p) ^ (m + 1) * n ≥ q ^ (m + 1) * N0 := by
        simpa [Nat.add_comm] using hn
      exact Nat.le_of_mul_le_mul_left (le_trans h1 hn') (Nat.pow_pos hqp_pos)
    let b := (p * n) / q
    have hstep_arith : q * (n - b) ≥ (q - p) * n := by
      have hdiv : q * b ≤ p * n := Nat.mul_div_le (p * n) q
      have hble : b ≤ n := by
        have hpn : p * n ≤ q * n := Nat.mul_le_mul_right n (le_of_lt hpq)
        exact Nat.le_of_mul_le_mul_left (le_trans hdiv hpn) (by omega)
      zify [hble, le_of_lt hpq] at hdiv ⊢
      linarith
    have hnext : (q - p) ^ m * (n - b) ≥ q ^ m * N0 := by
      have hmul : (q - p) ^ m * (q * (n - b)) ≥ (q - p) ^ m * ((q - p) * n) :=
        Nat.mul_le_mul_left _ hstep_arith
      have hlhs : (q - p) ^ m * (q * (n - b)) = q * ((q - p) ^ m * (n - b)) := by ring
      have hrhs : (q - p) ^ m * ((q - p) * n) = (q - p) ^ (m + 1) * n := by
        rw [Nat.pow_succ]; ring
      have hge : q * ((q - p) ^ m * (n - b)) ≥ q * (q ^ m * N0) := by
        rw [← hlhs]
        have hq : q * (q ^ m * N0) = q ^ (m + 1) * N0 := by rw [Nat.pow_succ]; ring
        rw [hq]
        have hn' : (q - p) ^ (m + 1) * n ≥ q ^ (m + 1) * N0 := by
          simpa [Nat.add_comm] using hn
        exact le_trans hn' (hrhs ▸ hmul)
      exact Nat.le_of_mul_le_mul_left hge (by omega)
    have hsub : HasIndepVM (n - b) (1 + m) := ih (n - b) (by simpa using hnext)
    have hstep_code := hdist n hn_ge_N0
    have hres := hspec.isolate_step hstep_code hsub
    simpa [Nat.add_assoc, Nat.add_comm] using hres

/-- **Theorem 1(2) (Aaltonen `1.4622` Instantiation at `δ = 316101 / 1000000`):**
    Since Aaltonen's `q = 4` MRRW1 root is `δ* = 0.316100... < 0.316101`,
    we have `1 - δ = 683899 / 1000000` (base `1000000 / 683899 ≈ 1.462204`).
    Every graph on `n` vertices with `683899^(k-1) * n ≥ 1000000^(k-1) * N0`
    contains `E_k` as a vertex-minor. -/
theorem rvm_aaltonen_14622
    (HasIndepVM : Nat → Nat → Prop)
    (hspec : VertexMinorIndepSpec HasIndepVM)
    (N0 : Nat) (hN0 : N0 ≥ 1)
    (haaltonen : AsymptoticDistanceBound 316101 1000000 N0) :
    ∀ (k : Nat), k ≥ 1 →
      ∀ (n : Nat), 683899 ^ (k - 1) * n ≥ 1000000 ^ (k - 1) * N0 →
        HasIndepVM n k := by
  have h := rvm_rational_upper_bound HasIndepVM hspec 316101 1000000 N0 (by decide) hN0 haaltonen
  simpa using h

end Rvm14622

#print axioms Rvm14622.graphStabilizerCode_card
#print axioms Rvm14622.rvm_rains_explicit_1_5
#print axioms Rvm14622.rvm_rational_upper_bound
#print axioms Rvm14622.rvm_aaltonen_14622
