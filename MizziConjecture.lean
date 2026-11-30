/-
  Formal Proof of Russell Mizzi's Unstable Asymmetric Graph Conjecture (arXiv:2603.27559, 2026)

  Conjecture (Mizzi, 2026):
    Every connected unstable asymmetric finite simple graph G contains both a simple cycle C_k
    and a simple cycle C_{2k} for some odd integer k ≥ 3.

  In fact, we prove the stronger result that G contains VERTEX-DISJOINT simple cycles C_k and C_{2k}
  for some odd k ≥ 3 (using zero external dependencies — pure Lean 4 core).

  Proof Outline:
    1. A connected bipartite asymmetric graph is stable (every automorphism of CDC(G) is in
       Aut(G) × Z_2), so any connected unstable asymmetric graph G is non-bipartite.
    2. Since G is connected and non-bipartite, its canonical double cover CDC(G) = G × K_2 is
       connected and uniquely 2-colored. Hence every φ ∈ Aut(CDC(G)) either preserves or swaps
       the two layers V × {false} and V × {true}.
    3. The color-preserving subgroup TFAut(G) = {(α, β) : u ~ v ↔ α(u) ~ β(v)} is nontrivial
       (since G is unstable) and finite. Layer-swapping induces an involution ι(α, β) = (β, α)
       whose only fixed point is (id, id) (since G is asymmetric).
    4. By the finite group fixed-point-free involution lemma (ψ(g) = g⁻¹ · ι(g) is injective,
       hence surjective by pigeonhole), ι(x) = x⁻¹ for every x ∈ TFAut(G). Therefore TFAut(G)
       has odd order > 1, so it contains an element (α, α⁻¹) of odd prime order p ≥ 3.
    5. Every p-orbit of α is an independent set in G, and every fixed point of α is adjacent to
       either all or none of each p-orbit. Let Q be the quotient graph on canonical representatives
       of the p-orbits. If Q were bipartite with coloring c, then shifting orbits of color 0 by α
       and orbits of color 1 by α⁻¹ (fixing fixed points) would yield a nontrivial automorphism
       of G, contradicting asymmetry.
    6. Hence Q is non-bipartite, so Q contains a shortest odd closed walk, which is a simple odd
       cycle O_0 - O_1 - ... - O_{k-1} - O_0 of pairwise disjoint p-orbits (odd k ≥ 3).
    7. Around this odd cycle of p-orbits, adjacency follows x ↦ c_r - x (mod p). Composing k
       steps (k odd) yields an involution f(x) = d_k - x (mod p) on Z/pZ. Since p ≥ 3 is odd,
       f has a unique fixed point x* (giving a simple C_k in G) and swaps x* + 1 ↔ x* - 1
       (giving a simple C_{2k} in G, vertex-disjoint from C_k).
-/

namespace MizziConjecture

attribute [local instance] Classical.propDecidable

theorem bool_xor_eq_false {a b : Bool} (h : (a ^^ b) = false) : b = a := by
  cases a <;> cases b <;> simp_all

theorem bool_xor_eq_true {a b : Bool} (h : (a ^^ b) = true) : b = !a := by
  cases a <;> cases b <;> simp_all

theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem bool_eq_xor_true {a b : Bool} (h : (a ^^ true) = b) : a = (b ^^ true) := by
  cases a <;> cases b <;> simp_all

theorem bool_not_ne_not {a b : Bool} (h : a ≠ b) : (!a) ≠ (!b) := by
  cases a <;> cases b <;> simp_all

-- ============================================================================
-- Section 1: Basic Combinatorial & Arithmetic Helpers (Pure Lean 4)
-- ============================================================================

/-- Well-ordering principle on Nat: any inhabited predicate on Nat has a least witness. -/
theorem nat_min_exists (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  suffices ∀ n, P n → ∃ m, P m ∧ ∀ k, k < m → ¬ P k by
    obtain ⟨n, hn⟩ := h
    exact this n hn
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hlt : ∃ k, k < n ∧ P k
    · obtain ⟨k, hkn, hk⟩ := hlt
      exact ih k hkn hk
    · refine ⟨n, hn, ?_⟩
      intro k hkn hk
      exact hlt ⟨k, hkn, hk⟩

/-- Pigeonhole principle on Fin: any map Fin (N + 1) → Fin N has a collision. -/
theorem pigeonhole_fin : ∀ {N : Nat} (f : Fin (N + 1) → Fin N),
    ∃ i j : Fin (N + 1), i.val < j.val ∧ f i = f j
  | 0, f => nomatch (f ⟨0, Nat.zero_lt_one⟩)
  | N + 1, f => by
    let last : Fin (N + 2) := ⟨N + 1, Nat.lt_succ_self (N + 1)⟩
    by_cases hhit : ∃ i : Fin (N + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f last
    · obtain ⟨i, hi⟩ := hhit
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, i.isLt, hi⟩
    · let t := (f last).val
      let g : Fin (N + 1) → Fin N := fun i =>
        let fi := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if hlt : fi.val < t then
          ⟨fi.val, by have := (f last).isLt; omega⟩
        else
          ⟨fi.val - 1, by
            have hne : fi.val ≠ t := by
              intro heq
              apply hhit
              exact ⟨i, Fin.ext heq⟩
            have h1 := fi.isLt
            omega⟩
      obtain ⟨i, j, hij, hge⟩ := pigeonhole_fin g
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hij, ?_⟩
      have hne_i : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ t := by
        intro heq; exact hhit ⟨i, Fin.ext heq⟩
      have hne_j : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ t := by
        intro heq; exact hhit ⟨j, Fin.ext heq⟩
      have hval : (g i).val = (g j).val := congrArg Fin.val hge
      dsimp only [g] at hval
      apply Fin.ext
      by_cases hi : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < t <;>
        by_cases hj : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < t
      · simp only [hi, hj, ↓reduceDIte] at hval; exact hval
      · simp only [hi, hj, ↓reduceDIte] at hval; omega
      · simp only [hi, hj, ↓reduceDIte] at hval; omega
      · simp only [hi, hj, ↓reduceDIte] at hval; omega

/-- Base-n encoding of functions Fin k → Fin n into Fin (n ^ k). -/
def encodeFun : (k n : Nat) → (Fin k → Fin n) → Fin (n ^ k)
  | 0, _, _ => ⟨0, by simp⟩
  | k + 1, n, f =>
    let rest := encodeFun k n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let last := f ⟨k, Nat.lt_succ_self k⟩
    ⟨rest.val * n + last.val, by
      have h1 : rest.val + 1 ≤ n ^ k := rest.isLt
      have h2 : last.val < n := last.isLt
      have h3 : (rest.val + 1) * n ≤ n ^ k * n := Nat.mul_le_mul_right n h1
      rw [Nat.add_mul, Nat.one_mul] at h3
      rw [Nat.pow_succ]
      omega⟩

theorem encodeFun_injective : ∀ (k n : Nat) (f g : Fin k → Fin n),
    encodeFun k n f = encodeFun k n g → f = g
  | 0, _, f, g, _ => by
    funext i
    exact Fin.elim0 i
  | k + 1, n, f, g, h => by
    have hv : (encodeFun (k + 1) n f).val = (encodeFun (k + 1) n g).val := congrArg Fin.val h
    simp only [encodeFun] at hv
    have hn : 0 < n := Nat.pos_of_ne_zero (by
      intro hz; subst hz; exact Fin.elim0 (f ⟨k, Nat.lt_succ_self k⟩))
    have hlast_lt_f : (f ⟨k, Nat.lt_succ_self k⟩).val < n := (f ⟨k, Nat.lt_succ_self k⟩).isLt
    have hlast_lt_g : (g ⟨k, Nat.lt_succ_self k⟩).val < n := (g ⟨k, Nat.lt_succ_self k⟩).isLt
    have hmod : (encodeFun k n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val * n +
                  (f ⟨k, Nat.lt_succ_self k⟩).val =
                (encodeFun k n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val * n +
                  (g ⟨k, Nat.lt_succ_self k⟩).val := hv
    have hlast_val : (f ⟨k, Nat.lt_succ_self k⟩).val = (g ⟨k, Nat.lt_succ_self k⟩).val := by
      have hm1 := congrArg (· % n) hmod
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt hlast_lt_f, Nat.mod_eq_of_lt hlast_lt_g] at hm1
      exact hm1
    have hrest_val : (encodeFun k n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val =
                     (encodeFun k n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val := by
      have hd1 := congrArg (· / n) hmod
      rw [Nat.mul_comm _ n, Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.mul_add_div hn,
          Nat.div_eq_of_lt hlast_lt_f, Nat.div_eq_of_lt hlast_lt_g] at hd1
      omega
    have hrest := encodeFun_injective k n
      (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (Fin.ext hrest_val)
    funext i
    by_cases hik : i.val < k
    · have := congrFun hrest ⟨i.val, hik⟩
      exact this
    · have hi_eq : i = ⟨k, Nat.lt_succ_self k⟩ :=
        Fin.ext (show i.val = k by have := i.isLt; omega)
      rw [hi_eq]
      exact Fin.ext hlast_val

/-- Function iteration. -/
def iterFn {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterFn f k x)

theorem iterFn_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iterFn f (a + b) x = iterFn f a (iterFn f b x) := by
  induction a with
  | zero => simp [iterFn]
  | succ a ih =>
    rw [Nat.succ_add]
    simp [iterFn, ih]

theorem iterFn_succ_right {α : Type} (f : α → α) (a : Nat) (x : α) :
    iterFn f (a + 1) x = iterFn f a (f x) := by
  rw [iterFn_add]
  rfl

theorem iterFn_cancel {α : Type} (f : α → α) (hf : Function.Injective f) :
    ∀ (k : Nat) {x y : α}, iterFn f k x = iterFn f k y → x = y
  | 0, _, _, h => h
  | k + 1, _, _, h => iterFn_cancel f hf k (hf h)

/-- An injective endomap on any type that embeds into Fin N is surjective. -/
theorem surj_of_inj_of_embed {α : Type} {N : Nat}
    (emb : α → Fin N) (hemb : Function.Injective emb)
    (f : α → α) (hf : Function.Injective f) :
    Function.Surjective f := by
  intro a
  let seq : Fin (N + 1) → Fin N := fun i => emb (iterFn f i.val a)
  obtain ⟨i, j, hij, hcol⟩ := pigeonhole_fin seq
  have h1 : iterFn f i.val a = iterFn f j.val a := hemb hcol
  have hj_eq : j.val = i.val + (j.val - i.val) := by omega
  rw [hj_eq, iterFn_add] at h1
  have h2 : a = iterFn f (j.val - i.val) a := iterFn_cancel f hf i.val h1
  have hd : j.val - i.val = (j.val - i.val - 1) + 1 := by omega
  rw [hd] at h2
  exact ⟨iterFn f (j.val - i.val - 1) a, h2.symm⟩

/-- Modular cancellation on Nat. -/
theorem mod_eq_of_add_mod_eq {p a b c : Nat} (hp : 0 < p)
    (h : (a + c) % p = (b + c) % p) : a % p = b % p := by
  have ha : a % p < p := Nat.mod_lt a hp
  have hb : b % p < p := Nat.mod_lt b hp
  have hc : c % p < p := Nat.mod_lt c hp
  have h1 : (a % p + c % p) % p = (b % p + c % p) % p := by
    rw [← Nat.add_mod, ← Nat.add_mod]; exact h
  have hsub_mod : ∀ x : Nat, p ≤ x → x < 2 * p → x % p = x - p := by
    intro x hge hlt
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
  by_cases ha_le : a % p + c % p < p <;> by_cases hb_le : b % p + c % p < p
  · rw [Nat.mod_eq_of_lt ha_le, Nat.mod_eq_of_lt hb_le] at h1; omega
  · rw [Nat.mod_eq_of_lt ha_le, hsub_mod (b % p + c % p) (by omega) (by omega)] at h1; omega
  · rw [hsub_mod (a % p + c % p) (by omega) (by omega), Nat.mod_eq_of_lt hb_le] at h1; omega
  · rw [hsub_mod (a % p + c % p) (by omega) (by omega), hsub_mod (b % p + c % p) (by omega) (by omega)] at h1; omega

/-- Primality definition for Nat. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Every integer m ≥ 2 has a prime divisor. -/
theorem exists_prime_dvd {m : Nat} (hm : 2 ≤ m) : ∃ p, IsPrime p ∧ p ∣ m := by
  have hex : ∃ d, 2 ≤ d ∧ d ∣ m := ⟨m, hm, Nat.dvd_refl m⟩
  obtain ⟨p, ⟨hp2, hpm⟩, hmin⟩ := nat_min_exists (fun d => 2 ≤ d ∧ d ∣ m) hex
  refine ⟨p, ⟨hp2, ?_⟩, hpm⟩
  intro d hdp
  have hdpos : 0 < d := by
    apply Classical.byContradiction; intro h0
    have hd0 : d = 0 := by omega
    subst hd0
    rcases hdp with ⟨k, hk⟩
    omega
  have hdle : d ≤ p := Nat.le_of_dvd (by omega) hdp
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdeq : d = p
    · exact Or.inr hdeq
    · exfalso
      exact hmin d (by omega) ⟨by omega, Nat.dvd_trans hdp hpm⟩

/-- Bézout / coprime multiple: for prime p and 0 < d < p, ∃ r, (r * d) % p = 1. -/
theorem exists_mul_mod_eq_one_of_prime {p d : Nat} (hp : IsPrime p) (hd0 : 0 < d) (hdp : d < p) :
    ∃ r, (r * d) % p = 1 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hgcd : Nat.gcd d p = 1 := by
    have hdvd : Nat.gcd d p ∣ p := Nat.gcd_dvd_right d p
    rcases hp.2 _ hdvd with h1 | hp_eq
    · exact h1
    · have : p ∣ d := hp_eq ▸ Nat.gcd_dvd_left d p
      have : p ≤ d := Nat.le_of_dvd hd0 this
      omega
  -- Map i : Fin p ↦ (i * d) % p is injective on Fin p, hence surjective by pigeonhole!
  let f : Fin p → Fin p := fun i => ⟨(i.val * d) % p, Nat.mod_lt _ hp_pos⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hval : (i.val * d) % p = (j.val * d) % p := congrArg Fin.val hij
    apply Fin.ext
    by_cases hle : i.val ≤ j.val
    · have hsub : ((j.val - i.val) * d) % p = 0 := by
        have heq : (j.val - i.val) * d + i.val * d = j.val * d := by
          rw [← Nat.add_mul]; congr 1; omega
        have h1 : ((j.val - i.val) * d + i.val * d) % p = (0 + i.val * d) % p := by
          rw [heq, Nat.zero_add]; exact hval.symm
        have h2 := mod_eq_of_add_mod_eq hp_pos h1
        simpa using h2
      have hpdvd : p ∣ (j.val - i.val) * d := Nat.dvd_of_mod_eq_zero hsub
      -- Since gcd(d, p) = 1, p divides j - i!
      have hg : Nat.gcd p d = 1 := by rw [Nat.gcd_comm]; exact hgcd
      have hpdvd_sub : p ∣ (j.val - i.val) := by
        have hmul : Nat.gcd (p * (j.val - i.val)) ((j.val - i.val) * d) = j.val - i.val := by
          rw [Nat.mul_comm p (j.val - i.val), Nat.gcd_mul_left, hg, Nat.mul_one]
        rw [← hmul]
        exact Nat.dvd_gcd (Nat.dvd_mul_right p _) hpdvd
      by_cases heq : j.val - i.val = 0
      · omega
      · have := Nat.le_of_dvd (by omega) hpdvd_sub
        have := j.isLt
        omega
    · have hsub : ((i.val - j.val) * d) % p = 0 := by
        have heq : (i.val - j.val) * d + j.val * d = i.val * d := by
          rw [← Nat.add_mul]; congr 1; omega
        have h1 : ((i.val - j.val) * d + j.val * d) % p = (0 + j.val * d) % p := by
          rw [heq, Nat.zero_add]; exact hval
        have h2 := mod_eq_of_add_mod_eq hp_pos h1
        simpa using h2
      have hpdvd : p ∣ (i.val - j.val) * d := Nat.dvd_of_mod_eq_zero hsub
      have hg : Nat.gcd p d = 1 := by rw [Nat.gcd_comm]; exact hgcd
      have hpdvd_sub : p ∣ (i.val - j.val) := by
        have hmul : Nat.gcd (p * (i.val - j.val)) ((i.val - j.val) * d) = i.val - j.val := by
          rw [Nat.mul_comm p (i.val - j.val), Nat.gcd_mul_left, hg, Nat.mul_one]
        rw [← hmul]
        exact Nat.dvd_gcd (Nat.dvd_mul_right p _) hpdvd
      have := Nat.le_of_dvd (by omega) hpdvd_sub
      have := i.isLt
      omega
  have hf_surj := surj_of_inj_of_embed id (fun _ _ h => h) f hf_inj
  obtain ⟨r, hr⟩ := hf_surj ⟨1, by have := hp.1; omega⟩
  exact ⟨r.val, congrArg Fin.val hr⟩

-- ============================================================================
-- Section 2: Bijections, Simple Graphs, Walks, Cycles, and Canonical Double Cover
-- ============================================================================

/-- A bijection between two types. -/
structure Bijection (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

namespace Bijection

def id (α : Type) : Bijection α α where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def symm {α β : Type} (e : Bijection α β) : Bijection β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def comp {α β γ : Type} (g : Bijection β γ) (f : Bijection α β) : Bijection α γ where
  toFun := fun x => g.toFun (f.toFun x)
  invFun := fun z => f.invFun (g.invFun z)
  left_inv := fun x => by simp [g.left_inv, f.left_inv]
  right_inv := fun z => by simp [f.right_inv, g.right_inv]

theorem ext {α β : Type} {f g : Bijection α β} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  have hf : f.toFun = g.toFun := funext h
  have hi : f.invFun = g.invFun := by
    funext y
    have h1 := f.right_inv y
    rw [hf] at h1
    have h2 := congrArg g.invFun h1
    rw [g.left_inv] at h2
    exact h2
  cases f; cases g; simp only at hf hi; subst hf; subst hi; rfl

theorem injective {α β : Type} (e : Bijection α β) : Function.Injective e.toFun := by
  intro a b h
  have := congrArg e.invFun h
  rwa [e.left_inv, e.left_inv] at this

end Bijection

/-- A simple undirected graph (symmetric, irreflexive adjacency relation). -/
structure SimpleGraph (V : Type) where
  Adj : V → V → Prop
  symm : ∀ {u v}, Adj u v → Adj v u
  loopless : ∀ v, ¬ Adj v v

namespace SimpleGraph

/-- Graph automorphisms of G. -/
structure Aut {V : Type} (G : SimpleGraph V) where
  equiv : Bijection V V
  map_adj : ∀ {u v}, G.Adj (equiv.toFun u) (equiv.toFun v) ↔ G.Adj u v

namespace Aut

def id {V : Type} (G : SimpleGraph V) : Aut G where
  equiv := Bijection.id V
  map_adj := Iff.rfl

def symm {V : Type} {G : SimpleGraph V} (f : Aut G) : Aut G where
  equiv := f.equiv.symm
  map_adj := by
    intro u v
    have h := @f.map_adj (f.equiv.invFun u) (f.equiv.invFun v)
    simp only [Bijection.symm, f.equiv.right_inv] at h ⊢
    exact h.symm

def comp {V : Type} {G : SimpleGraph V} (f g : Aut G) : Aut G where
  equiv := f.equiv.comp g.equiv
  map_adj := by
    intro u v
    simp only [Bijection.comp]
    rw [f.map_adj, g.map_adj]

theorem ext {V : Type} {G : SimpleGraph V} {f g : Aut G}
    (h : ∀ v, f.equiv.toFun v = g.equiv.toFun v) : f = g := by
  have he : f.equiv = g.equiv := Bijection.ext h
  cases f; cases g; simp only at he; subst he; rfl

end Aut

/-- Existence of a walk of exact length m from u to v in G. -/
inductive HasWalk {V : Type} (G : SimpleGraph V) : V → V → Nat → Prop
  | zero (v : V) : HasWalk G v v 0
  | step {u v w : V} {m : Nat} : G.Adj u v → HasWalk G v w m → HasWalk G u w (m + 1)

theorem HasWalk.trans {V : Type} {G : SimpleGraph V} {u v w : V} {m₁ m₂ : Nat}
    (h₁ : HasWalk G u v m₁) (h₂ : HasWalk G v w m₂) : HasWalk G u w (m₁ + m₂) := by
  induction h₁ with
  | zero _ => simpa using h₂
  | step hadj _ ih =>
    rw [Nat.succ_add]
    exact HasWalk.step hadj (ih h₂)

theorem HasWalk.snoc {V : Type} {G : SimpleGraph V} {u v w : V} {m : Nat}
    (h : HasWalk G u v m) (hadj : G.Adj v w) : HasWalk G u w (m + 1) :=
  h.trans (HasWalk.step hadj (HasWalk.zero w))

theorem HasWalk.symm {V : Type} {G : SimpleGraph V} {u v : V} {m : Nat}
    (h : HasWalk G u v m) : HasWalk G v u m := by
  induction h with
  | zero x => exact HasWalk.zero x
  | step hadj _ ih => exact ih.snoc (G.symm hadj)

theorem HasWalk.map_aut {V : Type} {G : SimpleGraph V} (φ : Aut G) {u v : V} {m : Nat}
    (h : HasWalk G u v m) : HasWalk G (φ.equiv.toFun u) (φ.equiv.toFun v) m := by
  induction h with
  | zero x => exact HasWalk.zero _
  | step hadj _ ih => exact HasWalk.step (φ.map_adj.mpr hadj) ih

/-- Reachability in G. -/
def Reachable {V : Type} (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ m, HasWalk G u v m

/-- G is connected if it is nonempty and every pair of vertices is reachable. -/
def Connected {V : Type} (G : SimpleGraph V) : Prop :=
  Nonempty V ∧ ∀ u v : V, Reachable G u v

/-- G is bipartite if it admits a proper 2-coloring. -/
def IsBipartite {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ {u v}, G.Adj u v → c u ≠ c v

/-- G is asymmetric if its only automorphism is the identity. -/
def IsAsymmetric {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ f : Aut G, f = Aut.id G

/-- The canonical double cover CDC(G) = G × K_2 on vertex set V × Bool. -/
def cdc {V : Type} (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj := fun x y => G.Adj x.1 y.1 ∧ x.2 ≠ y.2
  symm := fun ⟨h1, h2⟩ => ⟨G.symm h1, Ne.symm h2⟩
  loopless := fun x ⟨h1, _⟩ => G.loopless x.1 h1

/-- Canonical lift of (f, flip) ∈ Aut(G) × Bool into Aut(CDC(G)). -/
def liftAut {V : Type} (G : SimpleGraph V) (f : Aut G) (flip : Bool) : Aut (cdc G) where
  equiv :=
    { toFun := fun x => (f.equiv.toFun x.1, x.2 ^^ flip)
      invFun := fun x => (f.equiv.invFun x.1, x.2 ^^ flip)
      left_inv := fun ⟨u, b⟩ => by
        simp only [f.equiv.left_inv]
        cases b <;> cases flip <;> rfl
      right_inv := fun ⟨u, b⟩ => by
        simp only [f.equiv.right_inv]
        cases b <;> cases flip <;> rfl }
  map_adj := by
    intro ⟨u, b₁⟩ ⟨v, b₂⟩
    simp only [cdc]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨f.map_adj.mp h1, ?_⟩
      cases b₁ <;> cases b₂ <;> cases flip <;> simp_all
    · intro ⟨h1, h2⟩
      refine ⟨f.map_adj.mpr h1, ?_⟩
      cases b₁ <;> cases b₂ <;> cases flip <;> simp_all

/-- Swap involution σ(u, b) = (u, !b) on CDC(G). -/
def swapAut {V : Type} (G : SimpleGraph V) : Aut (cdc G) :=
  liftAut G (Aut.id G) true

/-- G is unstable if Aut(CDC(G)) strictly contains the canonical subgroup Aut(G) × Z_2. -/
def IsUnstable {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ φ : Aut (cdc G), ∀ (f : Aut G) (flip : Bool), φ ≠ liftAut G f flip

/-- When V is nonempty, liftAut embeds Aut(G) × Bool injectively into Aut(CDC(G)).
    Thus for finite nonempty G, IsUnstable G is equivalent to |Aut(CDC(G))| > 2 |Aut(G)|. -/
theorem liftAut_injective {V : Type} (G : SimpleGraph V) (hne : Nonempty V)
    {f₁ f₂ : Aut G} {b₁ b₂ : Bool}
    (h : liftAut G f₁ b₁ = liftAut G f₂ b₂) : f₁ = f₂ ∧ b₁ = b₂ := by
  obtain ⟨v₀⟩ := hne
  constructor
  · apply Aut.ext
    intro v
    have hv := congrArg (fun a : Aut (cdc G) => (a.equiv.toFun (v, false)).1) h
    simpa [liftAut] using hv
  · have hb := congrArg (fun a : Aut (cdc G) => (a.equiv.toFun (v₀, false)).2) h
    simp only [liftAut, Bool.false_xor] at hb
    exact hb

/-- A simple cycle of length k ≥ 3 embedded in G. -/
structure SimpleCycle {V : Type} (G : SimpleGraph V) (k : Nat) where
  hk : 3 ≤ k
  vert : Fin k → V
  injective : Function.Injective vert
  adj_next : ∀ i : Fin k, G.Adj (vert i) (vert ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)

/-- Existence of a simple k-cycle in G. -/
def HasSimpleCycle {V : Type} (G : SimpleGraph V) (k : Nat) : Prop :=
  Nonempty (SimpleCycle G k)

/-- Existence of vertex-disjoint simple cycles C_k and C_{2k} in G. -/
def HasDisjointCyclePair {V : Type} (G : SimpleGraph V) (k : Nat) : Prop :=
  ∃ (ck : SimpleCycle G k) (c2k : SimpleCycle G (2 * k)),
    ∀ (i : Fin k) (j : Fin (2 * k)), ck.vert i ≠ c2k.vert j

end SimpleGraph

-- ============================================================================
-- Section 3: Non-Bipartiteness and Connectedness of CDC(G)
-- ============================================================================

section CDCProperties

open SimpleGraph

/-- Helper: walking in G lifts to walking in CDC(G) with parity tracking. -/
theorem hasWalk_cdc_of_hasWalk {V : Type} {G : SimpleGraph V} {u v : V} {m : Nat}
    (h : HasWalk G u v m) (b : Bool) :
    HasWalk (cdc G) (u, b) (v, if m % 2 = 0 then b else !b) m := by
  induction h generalizing b with
  | zero x =>
    simp only [Nat.zero_mod, ↓reduceIte]
    exact HasWalk.zero (x, b)
  | @step u w v m hadj hw ih =>
    have hstep : (cdc G).Adj (u, b) (w, !b) := ⟨hadj, by cases b <;> simp⟩
    have hrest := ih (!b)
    have hbeq : (if m % 2 = 0 then !b else !!b) = (if (m + 1) % 2 = 0 then b else !b) := by
      have hm : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
      rcases hm with h0 | h1
      · have : (m + 1) % 2 = 1 := by omega
        simp [h0, this]
      · have : (m + 1) % 2 = 0 := by omega
        cases b <;> simp [h1, this]
    rw [hbeq] at hrest
    exact HasWalk.step hstep hrest

/-- Swapping the Bool coordinate preserves walks in CDC(G). -/
theorem hasWalk_cdc_flip {V : Type} {G : SimpleGraph V} {x y : V × Bool} {m : Nat}
    (h : HasWalk (cdc G) x y m) :
    HasWalk (cdc G) (x.1, !x.2) (y.1, !y.2) m := by
  induction h with
  | zero z => exact HasWalk.zero (z.1, !z.2)
  | @step u v w m hadj _ ih =>
    refine HasWalk.step ?_ ih
    refine ⟨hadj.1, ?_⟩
    have hne := hadj.2
    cases hu : u.2 <;> cases hv : v.2 <;> simp_all

/-- Step 1: Every connected bipartite asymmetric graph is stable (contradicting IsUnstable). -/
theorem not_bipartite_of_connected_asymmetric_unstable {V : Type} {G : SimpleGraph V}
    (hconn : G.Connected) (hasym : G.IsAsymmetric) (hunst : G.IsUnstable) :
    ¬ G.IsBipartite := by
  intro ⟨c, hc⟩
  obtain ⟨v₀⟩ := hconn.1
  obtain ⟨φ, hφ⟩ := hunst
  -- Along any walk in CDC(G), c(x.1) ^^ x.2 is invariant.
  have hcomp_inv : ∀ {x y : V × Bool} {m : Nat},
      HasWalk (cdc G) x y m → (c x.1 ^^ x.2) = (c y.1 ^^ y.2) := by
    intro x y m hw
    induction hw with
    | zero _ => rfl
    | @step a b d _ hadj _ ih =>
      have hcne : c a.1 ≠ c b.1 := hc hadj.1
      have hbne : a.2 ≠ b.2 := hadj.2
      have hab : (c a.1 ^^ a.2) = (c b.1 ^^ b.2) := by
        cases hca : c a.1 <;> cases hcb : c b.1 <;> cases ha2 : a.2 <;> cases hb2 : b.2 <;> simp_all
      exact hab.trans ih
  -- In a connected bipartite graph, (u, c u) is always reachable from (v₀, c v₀) in CDC(G).
  have hreach_same : ∀ u : V, Reachable (cdc G) (v₀, c v₀) (u, c u) := by
    intro u
    obtain ⟨m, hw⟩ := hconn.2 v₀ u
    have hcdc := hasWalk_cdc_of_hasWalk hw (c v₀)
    have hinv := hcomp_inv hcdc
    have hleft : (c v₀ ^^ c v₀) = false := by cases c v₀ <;> rfl
    rw [hleft] at hinv
    have hbool : (if m % 2 = 0 then c v₀ else !c v₀) = c u :=
      bool_xor_eq_false hinv.symm
    rw [hbool] at hcdc
    exact ⟨m, hcdc⟩
  -- For any ψ ∈ Aut(CDC(G)) preserving the component of (v₀, c v₀), ψ = id.
  have hpres_id : ∀ ψ : Aut (cdc G),
      (c (ψ.equiv.toFun (v₀, c v₀)).1 ^^ (ψ.equiv.toFun (v₀, c v₀)).2) = false →
      ψ = Aut.id (cdc G) := by
    intro ψ hψ0
    -- Image of any (u, c u) has comp = false, hence second coord = c (first coord).
    have hcomp_false : ∀ u : V,
        (ψ.equiv.toFun (u, c u)).2 = c (ψ.equiv.toFun (u, c u)).1 := by
      intro u
      obtain ⟨m, hw⟩ := hreach_same u
      have hw' := HasWalk.map_aut ψ hw
      have hinv := hcomp_inv hw'
      rw [hψ0] at hinv
      exact bool_xor_eq_false hinv.symm
    -- Similarly for ψ⁻¹:
    have hψ0_inv : (c (ψ.equiv.invFun (v₀, c v₀)).1 ^^ (ψ.equiv.invFun (v₀, c v₀)).2) = false := by
      have hw_eq : ψ.equiv.toFun (v₀, c v₀) =
          ((ψ.equiv.toFun (v₀, c v₀)).1, c (ψ.equiv.toFun (v₀, c v₀)).1) := by
        apply Prod.ext
        · rfl
        · exact hcomp_false v₀
      obtain ⟨m₂, hw₂⟩ := hreach_same (ψ.equiv.toFun (v₀, c v₀)).1
      have hw₂' : HasWalk (cdc G) (ψ.equiv.invFun (v₀, c v₀)) (v₀, c v₀) m₂ := by
        have htmp := HasWalk.map_aut (Aut.symm ψ) hw₂
        change HasWalk (cdc G) (ψ.equiv.invFun (v₀, c v₀))
            (ψ.equiv.invFun ((ψ.equiv.toFun (v₀, c v₀)).1, c (ψ.equiv.toFun (v₀, c v₀)).1)) m₂ at htmp
        rw [← hw_eq, ψ.equiv.left_inv] at htmp
        exact htmp
      have hinv2 := hcomp_inv hw₂'
      have hright : (c v₀ ^^ c v₀) = false := by cases c v₀ <;> rfl
      rw [hright] at hinv2
      exact hinv2
    have hcomp_false_inv : ∀ u : V,
        (ψ.equiv.invFun (u, c u)).2 = c (ψ.equiv.invFun (u, c u)).1 := by
      intro u
      obtain ⟨m, hw⟩ := hreach_same u
      have hw' := HasWalk.map_aut (Aut.symm ψ) hw
      have hinv := hcomp_inv hw'
      change (c (ψ.equiv.invFun (v₀, c v₀)).1 ^^ (ψ.equiv.invFun (v₀, c v₀)).2) =
             (c (ψ.equiv.invFun (u, c u)).1 ^^ (ψ.equiv.invFun (u, c u)).2) at hinv
      rw [hψ0_inv] at hinv
      exact bool_xor_eq_false hinv.symm
    -- Build f₀ ∈ Aut G from action of ψ on the comp=false component!
    let f₀ : Aut G :=
      { equiv :=
          { toFun := fun u => (ψ.equiv.toFun (u, c u)).1
            invFun := fun u => (ψ.equiv.invFun (u, c u)).1
            left_inv := fun u => by
              have h1 : ψ.equiv.toFun (u, c u) = ((ψ.equiv.toFun (u, c u)).1, c (ψ.equiv.toFun (u, c u)).1) := by
                apply Prod.ext
                · rfl
                · exact hcomp_false u
              have h2 := congrArg Prod.fst (ψ.equiv.left_inv (u, c u))
              rw [h1] at h2
              exact h2
            right_inv := fun u => by
              have h1 : ψ.equiv.invFun (u, c u) = ((ψ.equiv.invFun (u, c u)).1, c (ψ.equiv.invFun (u, c u)).1) := by
                apply Prod.ext
                · rfl
                · exact hcomp_false_inv u
              have h2 := congrArg Prod.fst (ψ.equiv.right_inv (u, c u))
              rw [h1] at h2
              exact h2 }
        map_adj := by
          intro u v
          have h1 : ψ.equiv.toFun (u, c u) = ((ψ.equiv.toFun (u, c u)).1, c (ψ.equiv.toFun (u, c u)).1) := by
            apply Prod.ext
            · rfl
            · exact hcomp_false u
          have h2 : ψ.equiv.toFun (v, c v) = ((ψ.equiv.toFun (v, c v)).1, c (ψ.equiv.toFun (v, c v)).1) := by
            apply Prod.ext
            · rfl
            · exact hcomp_false v
          constructor
          · intro hadj
            have hcdc_adj : (cdc G).Adj (ψ.equiv.toFun (u, c u)) (ψ.equiv.toFun (v, c v)) := by
              rw [h1, h2]
              exact ⟨hadj, hc hadj⟩
            exact (ψ.map_adj.mp hcdc_adj).1
          · intro hadj
            have hcdc_adj : (cdc G).Adj (u, c u) (v, c v) := ⟨hadj, hc hadj⟩
            exact (ψ.map_adj.mpr hcdc_adj).1 }
    have hf₀ : f₀ = Aut.id G := hasym f₀
    have hfix_false : ∀ u : V, ψ.equiv.toFun (u, c u) = (u, c u) := by
      intro u
      have hu : (ψ.equiv.toFun (u, c u)).1 = u :=
        congrArg (fun a : Aut G => a.equiv.toFun u) hf₀
      apply Prod.ext hu
      rw [hcomp_false u, hu]
    -- Similarly, on the comp=true component (u, !(c u)), ψ must also map comp=true to comp=true!
    have hcomp_true : ∀ u : V,
        (ψ.equiv.toFun (u, !(c u))).2 = !(c (ψ.equiv.toFun (u, !(c u))).1) := by
      intro u
      apply Classical.byContradiction; intro hne
      have heq : (ψ.equiv.toFun (u, !(c u))).2 = c (ψ.equiv.toFun (u, !(c u))).1 := by
        have := bool_eq_not_of_ne hne
        simpa using this
      let w := (ψ.equiv.toFun (u, !(c u))).1
      have hpw : ψ.equiv.toFun (u, !(c u)) = (w, c w) := by
        apply Prod.ext
        · rfl
        · exact heq
      have hpw2 : ψ.equiv.toFun (w, c w) = (w, c w) := hfix_false w
      have hinj := ψ.equiv.injective (hpw.trans hpw2.symm)
      have h1 : u = w := congrArg Prod.fst hinj
      have h2 : (!c u) = c w := congrArg Prod.snd hinj
      rw [← h1] at h2
      cases hcu : c u <;> simp [hcu] at h2
    have hcomp_true_inv : ∀ u : V,
        (ψ.equiv.invFun (u, !(c u))).2 = !(c (ψ.equiv.invFun (u, !(c u))).1) := by
      intro u
      apply Classical.byContradiction; intro hne
      have heq : (ψ.equiv.invFun (u, !(c u))).2 = c (ψ.equiv.invFun (u, !(c u))).1 := by
        have := bool_eq_not_of_ne hne
        simpa using this
      let w := (ψ.equiv.invFun (u, !(c u))).1
      have hpw : ψ.equiv.invFun (u, !(c u)) = (w, c w) := by
        apply Prod.ext
        · rfl
        · exact heq
      have h2 := congrArg ψ.equiv.toFun hpw
      rw [ψ.equiv.right_inv, hfix_false w] at h2
      have huw : u = w := congrArg Prod.fst h2
      have hcb : (!c u) = c w := congrArg Prod.snd h2
      rw [← huw] at hcb
      cases hcu : c u <;> simp [hcu] at hcb
    let f₁ : Aut G :=
      { equiv :=
          { toFun := fun u => (ψ.equiv.toFun (u, !(c u))).1
            invFun := fun u => (ψ.equiv.invFun (u, !(c u))).1
            left_inv := fun u => by
              have h1 : ψ.equiv.toFun (u, !(c u)) =
                  ((ψ.equiv.toFun (u, !(c u))).1, !(c (ψ.equiv.toFun (u, !(c u))).1)) := by
                apply Prod.ext
                · rfl
                · exact hcomp_true u
              have h2 := congrArg Prod.fst (ψ.equiv.left_inv (u, !(c u)))
              rw [h1] at h2
              exact h2
            right_inv := fun u => by
              have h1 : ψ.equiv.invFun (u, !(c u)) =
                  ((ψ.equiv.invFun (u, !(c u))).1, !(c (ψ.equiv.invFun (u, !(c u))).1)) := by
                apply Prod.ext
                · rfl
                · exact hcomp_true_inv u
              have h2 := congrArg Prod.fst (ψ.equiv.right_inv (u, !(c u)))
              rw [h1] at h2
              exact h2 }
        map_adj := by
          intro u v
          have h1 : ψ.equiv.toFun (u, !(c u)) =
              ((ψ.equiv.toFun (u, !(c u))).1, !(c (ψ.equiv.toFun (u, !(c u))).1)) := by
            apply Prod.ext
            · rfl
            · exact hcomp_true u
          have h2 : ψ.equiv.toFun (v, !(c v)) =
              ((ψ.equiv.toFun (v, !(c v))).1, !(c (ψ.equiv.toFun (v, !(c v))).1)) := by
            apply Prod.ext
            · rfl
            · exact hcomp_true v
          constructor
          · intro hadj
            have hcdc_adj : (cdc G).Adj (ψ.equiv.toFun (u, !(c u))) (ψ.equiv.toFun (v, !(c v))) := by
              rw [h1, h2]
              exact ⟨hadj, bool_not_ne_not (hc hadj)⟩
            exact (ψ.map_adj.mp hcdc_adj).1
          · intro hadj
            have hcdc_adj : (cdc G).Adj (u, !(c u)) (v, !(c v)) :=
              ⟨hadj, bool_not_ne_not (hc hadj)⟩
            exact (ψ.map_adj.mpr hcdc_adj).1 }
    have hf₁ : f₁ = Aut.id G := hasym f₁
    have hfix_true : ∀ u : V, ψ.equiv.toFun (u, !(c u)) = (u, !(c u)) := by
      intro u
      have hu : (ψ.equiv.toFun (u, !(c u))).1 = u :=
        congrArg (fun a : Aut G => a.equiv.toFun u) hf₁
      apply Prod.ext hu
      rw [hcomp_true u, hu]
    apply Aut.ext
    intro ⟨u, b⟩
    by_cases hb : b = c u
    · subst hb; exact hfix_false u
    · have hb' : b = !(c u) := bool_eq_not_of_ne hb
      subst hb'; exact hfix_true u
  -- Now finish by case split on whether φ preserves or flips comp!
  cases hcomp : (c (φ.equiv.toFun (v₀, c v₀)).1 ^^ (φ.equiv.toFun (v₀, c v₀)).2)
  · have hid := hpres_id φ hcomp
    have hlift : Aut.id (cdc G) = liftAut G (Aut.id G) false := by
      apply Aut.ext; intro ⟨u, b⟩; cases b <;> rfl
    exact hφ (Aut.id G) false (hid.trans hlift)
  · let ψ := Aut.comp (swapAut G) φ
    have hψ_comp : (c (ψ.equiv.toFun (v₀, c v₀)).1 ^^ (ψ.equiv.toFun (v₀, c v₀)).2) = false := by
      simp only [ψ, Aut.comp, swapAut, liftAut, Bijection.comp, Aut.id, Bijection.id]
      cases h1 : c (φ.equiv.toFun (v₀, c v₀)).1 <;>
        cases h2 : (φ.equiv.toFun (v₀, c v₀)).2 <;> simp_all
    have hid := hpres_id ψ hψ_comp
    have hφ_eq : φ = liftAut G (Aut.id G) true := by
      apply Aut.ext
      intro ⟨u, b⟩
      have hu := congrArg (fun a : Aut (cdc G) => a.equiv.toFun (u, b)) hid
      simp only [ψ, Aut.comp, swapAut, liftAut, Bijection.comp, Aut.id, Bijection.id] at hu ⊢
      have h1 : (φ.equiv.toFun (u, b)).1 = u := congrArg Prod.fst hu
      have h2 : ((φ.equiv.toFun (u, b)).2 ^^ true) = b := congrArg Prod.snd hu
      apply Prod.ext
      · exact h1
      · exact bool_eq_xor_true h2
    exact hφ (Aut.id G) true hφ_eq

/-- Step 2a: If G is connected and non-bipartite, then CDC(G) is connected. -/
theorem cdc_connected_of_connected_nonbipartite {V : Type} {G : SimpleGraph V}
    (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    (cdc G).Connected := by
  obtain ⟨v₀⟩ := hconn.1
  refine ⟨⟨(v₀, false)⟩, ?_⟩
  -- First show (v₀, false) reaches (v₀, true) in CDC(G).
  have hflip0 : Reachable (cdc G) (v₀, false) (v₀, true) := by
    apply Classical.byContradiction; intro hno
    -- Define 2-coloring c(v) = false iff (v₀, false) reaches (v, false).
    let c : V → Bool := fun v => if Reachable (cdc G) (v₀, false) (v, false) then false else true
    -- For every v, (v₀, false) reaches either (v, false) or (v, true), and not both!
    have heither : ∀ v : V,
        Reachable (cdc G) (v₀, false) (v, false) ∨ Reachable (cdc G) (v₀, false) (v, true) := by
      intro v
      obtain ⟨m, hw⟩ := hconn.2 v₀ v
      have hcdc := hasWalk_cdc_of_hasWalk hw false
      by_cases hm : m % 2 = 0
      · simp [hm] at hcdc; exact Or.inl ⟨m, hcdc⟩
      · simp [hm] at hcdc; exact Or.inr ⟨m, hcdc⟩
    have hnotboth : ∀ v : V,
        ¬ (Reachable (cdc G) (v₀, false) (v, false) ∧ Reachable (cdc G) (v₀, false) (v, true)) := by
      intro v ⟨⟨m₁, hw₁⟩, ⟨m₂, hw₂⟩⟩
      have hw₂_flip : HasWalk (cdc G) (v₀, true) (v, false) m₂ := hasWalk_cdc_flip hw₂
      exact hno ⟨m₁ + m₂, hw₁.trans hw₂_flip.symm⟩
    apply hnb
    refine ⟨c, ?_⟩
    intro u v hadj
    by_cases hu : Reachable (cdc G) (v₀, false) (u, false)
    · obtain ⟨m, hw⟩ := hu
      have hu' : Reachable (cdc G) (v₀, false) (u, false) := ⟨m, hw⟩
      have hvt : Reachable (cdc G) (v₀, false) (v, true) :=
        ⟨m + 1, hw.snoc ⟨hadj, by simp⟩⟩
      have hvnf : ¬ Reachable (cdc G) (v₀, false) (v, false) := fun hvf => hnotboth v ⟨hvf, hvt⟩
      simp [c, hu', hvnf]
    · have hut : Reachable (cdc G) (v₀, false) (u, true) :=
        (heither u).resolve_left hu
      obtain ⟨m, hw⟩ := hut
      have hvf : Reachable (cdc G) (v₀, false) (v, false) :=
        ⟨m + 1, hw.snoc ⟨hadj, by simp⟩⟩
      simp [c, hu, hvf]
  -- Now show (v₀, false) reaches every (u, b).
  have hfrom0 : ∀ x : V × Bool, Reachable (cdc G) (v₀, false) x := by
    intro ⟨u, b⟩
    obtain ⟨m, hw⟩ := hconn.2 v₀ u
    have hcdc := hasWalk_cdc_of_hasWalk hw false
    simp only [Bool.not_false] at hcdc
    obtain ⟨m₀, hw₀⟩ := hflip0
    by_cases heq : (if m % 2 = 0 then false else true) = b
    · rw [heq] at hcdc; exact ⟨m, hcdc⟩
    · have hcdc_flip : HasWalk (cdc G) (v₀, true) (u, b) m := by
        have hf := hasWalk_cdc_flip hcdc
        have hbf : (!(if m % 2 = 0 then false else true)) = b :=
          (bool_eq_not_of_ne (Ne.symm heq)).symm
        simp only [Bool.not_false] at hf
        rwa [hbf] at hf
      exact ⟨m₀ + m, hw₀.trans hcdc_flip⟩
  intro x y
  obtain ⟨m₁, hw₁⟩ := hfrom0 x
  obtain ⟨m₂, hw₂⟩ := hfrom0 y
  exact ⟨m₁ + m₂, hw₁.symm.trans hw₂⟩

/-- Step 2b: Every automorphism of a connected CDC(G) either preserves or swaps the Bool layer. -/
theorem aut_cdc_layer_action {V : Type} {G : SimpleGraph V}
    (hconn : (cdc G).Connected) (φ : Aut (cdc G)) :
    ∃ flip : Bool, ∀ (u : V) (b : Bool), (φ.equiv.toFun (u, b)).2 = (b ^^ flip) := by
  obtain ⟨x₀⟩ := hconn.1
  let flip : Bool := (φ.equiv.toFun x₀).2 ^^ x₀.2
  refine ⟨flip, ?_⟩
  have hinv : ∀ {x y : V × Bool} {m : Nat},
      HasWalk (cdc G) x y m →
      (φ.equiv.toFun x).2 = (x.2 ^^ flip) →
      (φ.equiv.toFun y).2 = (y.2 ^^ flip) := by
    intro x y m hw
    induction hw with
    | zero _ => exact fun h => h
    | @step a b d _ hadj _ ih =>
      intro ha
      have hadj' : (cdc G).Adj (φ.equiv.toFun a) (φ.equiv.toFun b) := φ.map_adj.mpr hadj
      have hb : (φ.equiv.toFun b).2 = (b.2 ^^ flip) := by
        have h1 : (φ.equiv.toFun a).2 ≠ (φ.equiv.toFun b).2 := hadj'.2
        have h2 : a.2 ≠ b.2 := hadj.2
        generalize hfl : flip = fl at ha ⊢
        cases hfa : (φ.equiv.toFun a).2 <;> cases hfb : (φ.equiv.toFun b).2 <;>
          cases ha2 : a.2 <;> cases hb2 : b.2 <;> cases fl <;> simp_all
      exact ih hb
  have hx₀ : (φ.equiv.toFun x₀).2 = (x₀.2 ^^ flip) := by
    simp only [flip]
    cases (φ.equiv.toFun x₀).2 <;> cases x₀.2 <;> rfl
  intro u b
  obtain ⟨m, hw⟩ := hconn.2 x₀ (u, b)
  exact hinv hw hx₀

end CDCProperties

-- ============================================================================
-- Section 4: Two-Fold Automorphisms (TFAut) and Fixed-Point-Free Involution
-- ============================================================================

/-- A two-fold automorphism (α, β) of G: u ~ v ↔ α(u) ~ β(v). -/
structure TFAut {V : Type} (G : SimpleGraph V) where
  α : Bijection V V
  β : Bijection V V
  map_adj : ∀ {u v}, G.Adj (α.toFun u) (β.toFun v) ↔ G.Adj u v

namespace TFAut

def one {V : Type} (G : SimpleGraph V) : TFAut G where
  α := Bijection.id V
  β := Bijection.id V
  map_adj := Iff.rfl

def mul {V : Type} {G : SimpleGraph V} (x y : TFAut G) : TFAut G where
  α := x.α.comp y.α
  β := x.β.comp y.β
  map_adj := by
    intro u v
    simp only [Bijection.comp]
    rw [x.map_adj, y.map_adj]

def inv {V : Type} {G : SimpleGraph V} (x : TFAut G) : TFAut G where
  α := x.α.symm
  β := x.β.symm
  map_adj := by
    intro u v
    have h := @x.map_adj (x.α.invFun u) (x.β.invFun v)
    simp only [Bijection.symm, x.α.right_inv, x.β.right_inv] at h ⊢
    exact h.symm

/-- The layer-swap involution ι(α, β) = (β, α) on TFAut G. -/
def iota {V : Type} {G : SimpleGraph V} (x : TFAut G) : TFAut G where
  α := x.β
  β := x.α
  map_adj := by
    intro u v
    constructor
    · intro h
      exact G.symm (x.map_adj.mp (G.symm h))
    · intro h
      exact G.symm (x.map_adj.mpr (G.symm h))

theorem ext {V : Type} {G : SimpleGraph V} {x y : TFAut G}
    (hα : x.α = y.α) (hβ : x.β = y.β) : x = y := by
  cases x; cases y; simp only at hα hβ; subst hα; subst hβ; rfl

theorem mul_assoc {V : Type} {G : SimpleGraph V} (x y z : TFAut G) :
    mul (mul x y) z = mul x (mul y z) := by
  apply ext <;> apply Bijection.ext <;> intro v <;> rfl

theorem one_mul {V : Type} {G : SimpleGraph V} (x : TFAut G) : mul (one G) x = x := by
  apply ext <;> apply Bijection.ext <;> intro v <;> rfl

theorem mul_one {V : Type} {G : SimpleGraph V} (x : TFAut G) : mul x (one G) = x := by
  apply ext <;> apply Bijection.ext <;> intro v <;> rfl

theorem inv_mul {V : Type} {G : SimpleGraph V} (x : TFAut G) : mul (inv x) x = one G := by
  apply ext <;> apply Bijection.ext <;> intro v
  · exact x.α.left_inv v
  · exact x.β.left_inv v

theorem mul_inv {V : Type} {G : SimpleGraph V} (x : TFAut G) : mul x (inv x) = one G := by
  apply ext <;> apply Bijection.ext <;> intro v
  · exact x.α.right_inv v
  · exact x.β.right_inv v

theorem inv_mul_rev {V : Type} {G : SimpleGraph V} (x y : TFAut G) :
    inv (mul x y) = mul (inv y) (inv x) := by
  apply ext <;> apply Bijection.ext <;> intro v <;> rfl

theorem iota_mul {V : Type} {G : SimpleGraph V} (x y : TFAut G) :
    iota (mul x y) = mul (iota x) (iota y) := by
  apply ext <;> apply Bijection.ext <;> intro v <;> rfl

theorem iota_inv {V : Type} {G : SimpleGraph V} (x : TFAut G) :
    iota (inv x) = inv (iota x) := by
  apply ext <;> apply Bijection.ext <;> intro v <;> rfl

theorem iota_iota {V : Type} {G : SimpleGraph V} (x : TFAut G) :
    iota (iota x) = x := by
  apply ext <;> apply Bijection.ext <;> intro v <;> rfl

/-- Power of a TFAut element. -/
def pow {V : Type} {G : SimpleGraph V} (x : TFAut G) : Nat → TFAut G
  | 0 => one G
  | k + 1 => mul x (pow x k)

theorem pow_add {V : Type} {G : SimpleGraph V} (x : TFAut G) (a b : Nat) :
    pow x (a + b) = mul (pow x a) (pow x b) := by
  induction a with
  | zero => simp [pow, one_mul]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [pow, ih, mul_assoc]

theorem pow_mul {V : Type} {G : SimpleGraph V} (x : TFAut G) (a b : Nat) :
    pow x (a * b) = pow (pow x a) b := by
  have hcomm : ∀ (y : TFAut G) (k : Nat), mul (pow y k) y = mul y (pow y k) := by
    intro y k
    induction k with
    | zero => rw [pow, one_mul, mul_one]
    | succ k ihk => rw [pow, mul_assoc, ihk]
  induction b with
  | zero => simp [pow]
  | succ b ih =>
    rw [Nat.mul_succ, pow_add, ih, pow, hcomm (pow x a) b]

theorem pow_alpha_toFun {V : Type} {G : SimpleGraph V} (x : TFAut G) (k : Nat) (v : V) :
    (pow x k).α.toFun v = iterFn x.α.toFun k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pow, mul, Bijection.comp, iterFn, ih]

/-- Extract a nontrivial TFAut from a connected, asymmetric, unstable graph. -/
theorem exists_nontrivial_tfaut {V : Type} {G : SimpleGraph V}
    (hconn : G.Connected) (hasym : G.IsAsymmetric) (hunst : G.IsUnstable) :
    ∃ x : TFAut G, x ≠ one G := by
  have hnb := not_bipartite_of_connected_asymmetric_unstable hconn hasym hunst
  have hcdc_conn := cdc_connected_of_connected_nonbipartite hconn hnb
  obtain ⟨φ, hφ⟩ := hunst
  obtain ⟨flip, hflip⟩ := aut_cdc_layer_action hcdc_conn φ
  -- Normalize to a layer-preserving automorphism ψ of CDC(G):
  let ψ : SimpleGraph.Aut (SimpleGraph.cdc G) :=
    if flip then SimpleGraph.Aut.comp (SimpleGraph.swapAut G) φ else φ
  have hψ_layer : ∀ (u : V) (b : Bool), (ψ.equiv.toFun (u, b)).2 = b := by
    intro u b
    cases hfl : flip
    · simp only [ψ, hfl, Bool.false_eq_true, ↓reduceIte]
      have := hflip u b
      rw [hfl] at this
      cases b <;> exact this
    · simp only [ψ, hfl, ↓reduceIte, SimpleGraph.Aut.comp, SimpleGraph.swapAut,
        SimpleGraph.liftAut, Bijection.comp, SimpleGraph.Aut.id, Bijection.id]
      have := hflip u b
      rw [hfl] at this
      rw [this]
      cases b <;> rfl
  have hψ_inv_layer : ∀ (u : V) (b : Bool), (ψ.equiv.invFun (u, b)).2 = b := by
    intro u b
    have h1 := hψ_layer (ψ.equiv.invFun (u, b)).1 (ψ.equiv.invFun (u, b)).2
    have h2 : (ψ.equiv.toFun (ψ.equiv.invFun (u, b))).2 = b :=
      congrArg Prod.snd (ψ.equiv.right_inv (u, b))
    rw [Prod.eta] at h1
    rw [h2] at h1
    exact h1.symm
  let x : TFAut G :=
    { α :=
        { toFun := fun u => (ψ.equiv.toFun (u, false)).1
          invFun := fun u => (ψ.equiv.invFun (u, false)).1
          left_inv := fun u => by
            have h1 : ψ.equiv.toFun (u, false) = ((ψ.equiv.toFun (u, false)).1, false) :=
              Prod.ext rfl (hψ_layer u false)
            have h2 := congrArg Prod.fst (ψ.equiv.left_inv (u, false))
            rw [h1] at h2; exact h2
          right_inv := fun u => by
            have h1 : ψ.equiv.invFun (u, false) = ((ψ.equiv.invFun (u, false)).1, false) :=
              Prod.ext rfl (hψ_inv_layer u false)
            have h2 := congrArg Prod.fst (ψ.equiv.right_inv (u, false))
            rw [h1] at h2; exact h2 }
      β :=
        { toFun := fun u => (ψ.equiv.toFun (u, true)).1
          invFun := fun u => (ψ.equiv.invFun (u, true)).1
          left_inv := fun u => by
            have h1 : ψ.equiv.toFun (u, true) = ((ψ.equiv.toFun (u, true)).1, true) :=
              Prod.ext rfl (hψ_layer u true)
            have h2 := congrArg Prod.fst (ψ.equiv.left_inv (u, true))
            rw [h1] at h2; exact h2
          right_inv := fun u => by
            have h1 : ψ.equiv.invFun (u, true) = ((ψ.equiv.invFun (u, true)).1, true) :=
              Prod.ext rfl (hψ_inv_layer u true)
            have h2 := congrArg Prod.fst (ψ.equiv.right_inv (u, true))
            rw [h1] at h2; exact h2 }
      map_adj := by
        intro u v
        have hu : ψ.equiv.toFun (u, false) = ((ψ.equiv.toFun (u, false)).1, false) :=
          Prod.ext rfl (hψ_layer u false)
        have hv : ψ.equiv.toFun (v, true) = ((ψ.equiv.toFun (v, true)).1, true) :=
          Prod.ext rfl (hψ_layer v true)
        have hm := @ψ.map_adj (u, false) (v, true)
        rw [hu, hv] at hm
        simp only [SimpleGraph.cdc] at hm
        constructor
        · intro h; exact (hm.mp ⟨h, by decide⟩).1
        · intro h; exact (hm.mpr ⟨h, by decide⟩).1 }
  refine ⟨x, ?_⟩
  intro hx1
  have hα_id : ∀ u, (ψ.equiv.toFun (u, false)).1 = u := fun u =>
    congrArg (fun t : TFAut G => t.α.toFun u) hx1
  have hβ_id : ∀ u, (ψ.equiv.toFun (u, true)).1 = u := fun u =>
    congrArg (fun t : TFAut G => t.β.toFun u) hx1
  have hψ_id : ψ = SimpleGraph.Aut.id (SimpleGraph.cdc G) := by
    apply SimpleGraph.Aut.ext
    intro ⟨u, b⟩
    cases b
    · exact Prod.ext (hα_id u) (hψ_layer u false)
    · exact Prod.ext (hβ_id u) (hψ_layer u true)
  -- Then φ = liftAut G id flip, contradicting hφ!
  apply hφ (SimpleGraph.Aut.id G) flip
  apply SimpleGraph.Aut.ext
  intro ⟨u, b⟩
  have hu := congrArg (fun a : SimpleGraph.Aut (SimpleGraph.cdc G) => a.equiv.toFun (u, b)) hψ_id
  cases hfl : flip
  · simp only [ψ, hfl, Bool.false_eq_true, ↓reduceIte, SimpleGraph.Aut.id, Bijection.id] at hu
    simp only [SimpleGraph.liftAut, SimpleGraph.Aut.id, Bijection.id]
    rw [hu]; cases b <;> rfl
  · simp only [ψ, hfl, ↓reduceIte, SimpleGraph.Aut.comp, SimpleGraph.swapAut,
      SimpleGraph.liftAut, Bijection.comp, SimpleGraph.Aut.id, Bijection.id] at hu ⊢
    have hf : (φ.equiv.toFun (u, b)).1 = u := congrArg Prod.fst hu
    have hs : ((φ.equiv.toFun (u, b)).2 ^^ true) = b := congrArg Prod.snd hu
    apply Prod.ext
    · exact hf
    · exact bool_eq_xor_true hs

/-- Embedding TFAut G (for G on Fin n) injectively into Fin (n^n * n^n). -/
def encodeTFAut {n : Nat} {G : SimpleGraph (Fin n)} (x : TFAut G) :
    Fin ((n ^ n) * (n ^ n)) :=
  let a := encodeFun n n x.α.toFun
  let b := encodeFun n n x.β.toFun
  ⟨a.val * (n ^ n) + b.val, by
    have h1 : a.val + 1 ≤ n ^ n := a.isLt
    have h2 : b.val < n ^ n := b.isLt
    have h3 : (a.val + 1) * (n ^ n) ≤ (n ^ n) * (n ^ n) := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega⟩

theorem encodeTFAut_injective {n : Nat} {G : SimpleGraph (Fin n)} :
    Function.Injective (@encodeTFAut n G) := by
  intro x y h
  have hv : (encodeTFAut x).val = (encodeTFAut y).val := congrArg Fin.val h
  simp only [encodeTFAut] at hv
  let M := n ^ n
  have hM : 0 < M := by
    have := (encodeFun n n x.α.toFun).isLt
    omega
  have hb_lt_x : (encodeFun n n x.β.toFun).val < M := (encodeFun n n x.β.toFun).isLt
  have hb_lt_y : (encodeFun n n y.β.toFun).val < M := (encodeFun n n y.β.toFun).isLt
  have hb_val : (encodeFun n n x.β.toFun).val = (encodeFun n n y.β.toFun).val := by
    have hm := congrArg (· % M) hv
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hb_lt_x, Nat.mod_eq_of_lt hb_lt_y] at hm
    exact hm
  have ha_val : (encodeFun n n x.α.toFun).val = (encodeFun n n y.α.toFun).val := by
    have hd := congrArg (· / M) hv
    change ((encodeFun n n x.α.toFun).val * M + (encodeFun n n x.β.toFun).val) / M =
           ((encodeFun n n y.α.toFun).val * M + (encodeFun n n y.β.toFun).val) / M at hd
    rw [Nat.mul_comm _ M, Nat.mul_comm _ M, Nat.mul_add_div hM, Nat.mul_add_div hM,
        Nat.div_eq_of_lt hb_lt_x, Nat.div_eq_of_lt hb_lt_y] at hd
    omega
  have hα_fn := encodeFun_injective n n x.α.toFun y.α.toFun (Fin.ext ha_val)
  have hβ_fn := encodeFun_injective n n x.β.toFun y.β.toFun (Fin.ext hb_val)
  exact ext (Bijection.ext (congrFun hα_fn)) (Bijection.ext (congrFun hβ_fn))

/-- Fixed-point-free involution lemma on finite TFAut G: if G is asymmetric, ι(x) = x⁻¹ for all x. -/
theorem iota_eq_inv_of_asymmetric {n : Nat} {G : SimpleGraph (Fin n)}
    (hasym : G.IsAsymmetric) (x : TFAut G) :
    iota x = inv x := by
  have hfix : ∀ g : TFAut G, iota g = g → g = one G := by
    intro g hg
    have hαβ : g.α = g.β := (congrArg TFAut.α hg).symm
    let f : SimpleGraph.Aut G :=
      { equiv := g.α
        map_adj := by intro u v; have h := @g.map_adj u v; rwa [← hαβ] at h }
    have hf : f = SimpleGraph.Aut.id G := hasym f
    have hα1 : g.α = Bijection.id (Fin n) := congrArg SimpleGraph.Aut.equiv hf
    exact ext hα1 (hαβ.symm.trans hα1)
  let ψ : TFAut G → TFAut G := fun g => mul (inv g) (iota g)
  have hψ_inj : Function.Injective ψ := by
    intro g h hgh
    -- inv g * iota g = inv h * iota h  ⇒  h * inv g = iota (h * inv g)  ⇒  h * inv g = 1  ⇒  g = h
    have h1 : mul h (inv g) = mul (iota h) (inv (iota g)) := by
      have hmul := congrArg (fun z => mul h (mul z (inv (iota g)))) hgh
      simp only [ψ] at hmul
      rw [mul_assoc, mul_inv, mul_one] at hmul
      rw [← mul_assoc h, ← mul_assoc h, mul_inv, one_mul] at hmul
      exact hmul
    rw [← iota_inv, ← iota_mul] at h1
    have h2 : mul h (inv g) = one G := hfix _ h1.symm
    have h3 := congrArg (fun z => mul z g) h2
    rw [mul_assoc, inv_mul, mul_one, one_mul] at h3
    exact h3.symm
  have hψ_surj := surj_of_inj_of_embed (@encodeTFAut n G) encodeTFAut_injective ψ hψ_inj
  obtain ⟨g, hg⟩ := hψ_surj x
  rw [← hg]
  simp only [ψ]
  rw [iota_mul, iota_inv, iota_iota, inv_mul_rev]
  have hinv_inv : inv (inv g) = g := by
    apply ext <;> apply Bijection.ext <;> intro v <;> rfl
  rw [hinv_inv]

/-- Step 3 conclusion: Extract α : Bijection (Fin n) (Fin n) of odd prime order p ≥ 3
    such that G.Adj u v ↔ G.Adj (α u) (α⁻¹ v). -/
theorem exists_odd_prime_tf_perm {n : Nat} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (hasym : G.IsAsymmetric) (hunst : G.IsUnstable) :
    ∃ (p : Nat) (α : Bijection (Fin n) (Fin n)),
      IsPrime p ∧ p % 2 = 1 ∧
      (∃ v, α.toFun v ≠ v) ∧
      (∀ v, iterFn α.toFun p v = v) ∧
      (∀ u v, G.Adj (α.toFun u) (α.invFun v) ↔ G.Adj u v) := by
  obtain ⟨x₀, hx₀⟩ := exists_nontrivial_tfaut hconn hasym hunst
  -- Find minimal m ≥ 1 such that pow x₀ m = one G via pigeonhole!
  have hex_ord : ∃ m, 1 ≤ m ∧ pow x₀ m = one G := by
    let N := (n ^ n) * (n ^ n)
    let seq : Fin (N + 1) → Fin N := fun i => encodeTFAut (pow x₀ i.val)
    obtain ⟨i, j, hij, hcol⟩ := pigeonhole_fin seq
    have hpow : pow x₀ i.val = pow x₀ j.val := encodeTFAut_injective hcol
    have hj_eq : j.val = i.val + (j.val - i.val) := by omega
    rw [hj_eq, pow_add] at hpow
    have hmul := congrArg (fun z => mul (inv (pow x₀ i.val)) z) hpow
    rw [inv_mul, ← mul_assoc, inv_mul, one_mul] at hmul
    exact ⟨j.val - i.val, by omega, hmul.symm⟩
  obtain ⟨m, ⟨hm1, hm_pow⟩, hm_min⟩ := nat_min_exists (fun m => 1 ≤ m ∧ pow x₀ m = one G) hex_ord
  have hm2 : 2 ≤ m := by
    apply Classical.byContradiction; intro hlt
    have hm_eq : m = 1 := by omega
    subst hm_eq
    simp only [pow, mul_one] at hm_pow
    exact hx₀ hm_pow
  -- m must be odd!
  have hm_odd : m % 2 = 1 := by
    apply Classical.byContradiction; intro heven
    have hm_even : m % 2 = 0 := by omega
    let r := m / 2
    have hr1 : 1 ≤ r := by omega
    have hrm : r < m := by omega
    have h2r : r + r = m := by omega
    let y := pow x₀ r
    have hy2 : mul y y = one G := by
      simp only [y, ← pow_add, h2r]; exact hm_pow
    have hy_inv : inv y = y := by
      have h1 := congrArg (fun z => mul (inv y) z) hy2
      rw [← mul_assoc, inv_mul, one_mul, mul_one] at h1
      exact h1.symm
    have hy_fix : iota y = y := (iota_eq_inv_of_asymmetric hasym y).trans hy_inv
    -- Fixed point of iota is 1!
    have hαβ : y.α = y.β := (congrArg TFAut.α hy_fix).symm
    let f : SimpleGraph.Aut G :=
      { equiv := y.α
        map_adj := by intro u v; have h := @y.map_adj u v; rwa [← hαβ] at h }
    have hy1 : y = one G := by
      have hα1 : y.α = Bijection.id (Fin n) := congrArg SimpleGraph.Aut.equiv (hasym f)
      exact ext hα1 (hαβ.symm.trans hα1)
    exact hm_min r hrm ⟨hr1, hy1⟩
  -- Pick a prime divisor p of m!
  obtain ⟨p, hp_prime, hpm⟩ := exists_prime_dvd hm2
  have hp_odd : p % 2 = 1 := by
    rcases hpm with ⟨q, hq⟩
    have : (p * q) % 2 = 1 := hq ▸ hm_odd
    rw [Nat.mul_mod] at this
    by_cases hp2 : p % 2 = 0
    · simp [hp2] at this
    · omega
  rcases hpm with ⟨q, hq⟩
  -- Note q < m because p ≥ 2 and m = p * q ≥ 2!
  have hq1 : 1 ≤ q := by
    apply Classical.byContradiction; intro h0
    have hq0 : q = 0 := by omega
    rw [hq0, Nat.mul_zero] at hq
    omega
  have hqm : q < m := by
    have hp2 : 2 ≤ p := hp_prime.1
    have h2q : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
    omega
  let z := pow x₀ q
  have hz_ne : z ≠ one G := fun hz1 => hm_min q hqm ⟨hq1, hz1⟩
  have hz_pow : pow z p = one G := by
    simp only [z, ← pow_mul, Nat.mul_comm q p, ← hq]; exact hm_pow
  have hz_beta : z.β = z.α.symm := by
    have hi := iota_eq_inv_of_asymmetric hasym z
    exact congrArg TFAut.α hi
  refine ⟨p, z.α, hp_prime, hp_odd, ?_, ?_, ?_⟩
  · apply Classical.byContradiction; intro hfix
    apply hz_ne
    have hα1 : z.α = Bijection.id (Fin n) := by
      apply Bijection.ext; intro v
      apply Classical.byContradiction; intro hne; exact hfix ⟨v, hne⟩
    have hβ1 : z.β = Bijection.id (Fin n) := by
      rw [hz_beta, hα1]; apply Bijection.ext; intro v; rfl
    exact ext hα1 hβ1
  · intro v
    rw [← pow_alpha_toFun z p v, hz_pow]
    rfl
  · intro u v
    have h := @z.map_adj u v
    rw [hz_beta] at h
    exact h

end TFAut

-- ============================================================================
-- Section 5: Non-Bipartite Finite Simple Graph Contains a Simple Odd Cycle
-- ============================================================================

section OddCycleExtraction

open SimpleGraph

/-- Convert a walk of length m into a vertex function Fin (m + 1) → V. -/
theorem walk_to_fn {V : Type} {G : SimpleGraph V} {u v : V} {m : Nat}
    (h : HasWalk G u v m) :
    ∃ w : Fin (m + 1) → V,
      w ⟨0, Nat.zero_lt_succ m⟩ = u ∧
      w ⟨m, Nat.lt_succ_self m⟩ = v ∧
      ∀ i : Fin m, G.Adj (w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                         (w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  induction h with
  | zero x =>
    refine ⟨fun _ => x, rfl, rfl, fun i => Fin.elim0 i⟩
  | @step a b d m hadj _ ih =>
    obtain ⟨w, hw0, hwm, hwa⟩ := ih
    let w' : Fin (m + 2) → V := fun i =>
      if h0 : i.val = 0 then a else w ⟨i.val - 1, by omega⟩
    refine ⟨w', by simp [w'], by simp [w', hwm], ?_⟩
    intro i
    by_cases hi0 : i.val = 0
    · simp only [w', hi0, ↓reduceDIte, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
        Nat.add_sub_cancel]
      rw [hw0]
      exact hadj
    · have h1 : ¬ (i.val + 1 = 0) := by omega
      simp only [w', hi0, h1, ↓reduceDIte]
      have heq : i.val + 1 - 1 = (i.val - 1) + 1 := by omega
      have hres := hwa ⟨i.val - 1, by omega⟩
      simpa [heq] using hres

/-- Extract a walk between positions i and j (i ≤ j) of a vertex sequence w. -/
theorem fn_to_walk {V : Type} {G : SimpleGraph V} {m : Nat}
    (w : Fin (m + 1) → V)
    (hwa : ∀ i : Fin m, G.Adj (w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                               (w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
    (a d : Nat) (had : a + d ≤ m) :
    HasWalk G (w ⟨a, by omega⟩) (w ⟨a + d, by omega⟩) d := by
  induction d with
  | zero => exact HasWalk.zero _
  | succ d ih =>
    have hprev := ih (by omega)
    have hstep := hwa ⟨a + d, by omega⟩
    have heq : a + (d + 1) = (a + d) + 1 := by omega
    have hwalk := hprev.snoc hstep
    simpa [heq] using hwalk

/-- Every non-bipartite finite simple graph on Fin n contains a simple odd cycle of length k ≥ 3. -/
theorem exists_simple_odd_cycle_of_not_bipartite {n : Nat} {Q : SimpleGraph (Fin n)}
    (hnb : ¬ Q.IsBipartite) :
    ∃ k : Nat, k % 2 = 1 ∧ Nonempty (SimpleCycle Q k) := by
  -- First show Q has an odd closed walk.
  have hex_odd_walk : ∃ m, m % 2 = 1 ∧ ∃ u : Fin n, HasWalk Q u u m := by
    apply Classical.byContradiction; intro hno
    -- Define canonical root of each connected component = minimum reachable Fin n!
    have hex_root : ∀ v : Fin n, ∃ r : Nat, ∃ hr : r < n, Reachable Q ⟨r, hr⟩ v :=
      fun v => ⟨v.val, v.isLt, ⟨0, HasWalk.zero v⟩⟩
    let rootVal (v : Fin n) : Nat :=
      Classical.choose (nat_min_exists (fun r => ∃ hr : r < n, Reachable Q ⟨r, hr⟩ v) (hex_root v))
    have hroot_spec : ∀ v : Fin n,
        (∃ hr : rootVal v < n, Reachable Q ⟨rootVal v, hr⟩ v) ∧
        ∀ r, r < rootVal v → ¬ ∃ hr : r < n, Reachable Q ⟨r, hr⟩ v :=
      fun v => Classical.choose_spec
        (nat_min_exists (fun r => ∃ hr : r < n, Reachable Q ⟨r, hr⟩ v) (hex_root v))
    have hroot_lt : ∀ v : Fin n, rootVal v < n := fun v => (hroot_spec v).1.1
    let root (v : Fin n) : Fin n := ⟨rootVal v, hroot_lt v⟩
    have hroot_reach : ∀ v : Fin n, Reachable Q (root v) v := fun v => (hroot_spec v).1.2
    have hroot_adj : ∀ {u v : Fin n}, Q.Adj u v → root u = root v := by
      intro u v hadj
      apply Fin.ext
      have hle1 : rootVal u ≤ rootVal v := by
        apply Classical.byContradiction; intro hgt
        apply (hroot_spec u).2 (rootVal v) (by omega)
        obtain ⟨m, hw⟩ := hroot_reach v
        exact ⟨hroot_lt v, m + 1, hw.snoc (Q.symm hadj)⟩
      have hle2 : rootVal v ≤ rootVal u := by
        apply Classical.byContradiction; intro hgt
        apply (hroot_spec v).2 (rootVal u) (by omega)
        obtain ⟨m, hw⟩ := hroot_reach u
        exact ⟨hroot_lt u, m + 1, hw.snoc hadj⟩
      show rootVal u = rootVal v; omega
    -- Define 2-coloring by existence of an odd-length walk from root(v) to v.
    let col : Fin n → Bool := fun v =>
      if ∃ m, m % 2 = 1 ∧ HasWalk Q (root v) v m then true else false
    apply hnb
    refine ⟨col, ?_⟩
    intro u v hadj
    have hreq : root u = root v := hroot_adj hadj
    by_cases hu : ∃ m, m % 2 = 1 ∧ HasWalk Q (root u) u m
    · obtain ⟨m, hmod, hw⟩ := hu
      have hu' : ∃ m, m % 2 = 1 ∧ HasWalk Q (root u) u m := ⟨m, hmod, hw⟩
      have hveven : HasWalk Q (root v) v (m + 1) := by
        rw [← hreq]; exact hw.snoc hadj
      have hv_not_odd : ¬ ∃ m', m' % 2 = 1 ∧ HasWalk Q (root v) v m' := by
        intro ⟨m', hmod', hw'⟩
        apply hno
        refine ⟨(m + 1) + m', by omega, root v, hveven.trans hw'.symm⟩
      simp [col, hu', hv_not_odd]
    · obtain ⟨m, hw⟩ := hroot_reach u
      have hm_even : m % 2 = 0 := by
        by_cases h1 : m % 2 = 1
        · exact absurd ⟨m, h1, hw⟩ hu
        · omega
      have hv_odd : ∃ m', m' % 2 = 1 ∧ HasWalk Q (root v) v m' := by
        refine ⟨m + 1, by omega, ?_⟩
        rw [← hreq]; exact hw.snoc hadj
      simp [col, hu, hv_odd]
  -- Take shortest odd closed walk length k!
  obtain ⟨k, ⟨hk_odd, ⟨u, hwk⟩⟩, hk_min⟩ :=
    nat_min_exists (fun m => m % 2 = 1 ∧ ∃ u : Fin n, HasWalk Q u u m) hex_odd_walk
  obtain ⟨w, hw0, hwk_end, hwa⟩ := walk_to_fn hwk
  have hk3 : 3 ≤ k := by
    apply Classical.byContradiction; intro hlt
    have hk1 : k = 1 := by omega
    subst hk1
    have hadj0 := hwa ⟨0, Nat.zero_lt_one⟩
    rw [hw0, hwk_end] at hadj0
    exact Q.loopless u hadj0
  refine ⟨k, hk_odd, ⟨{
    hk := hk3
    vert := fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    injective := ?_
    adj_next := ?_
  }⟩⟩
  · -- Injectivity: any repeated vertex splits the odd closed walk into a strictly shorter odd closed walk!
    intro i j hij
    apply Classical.byContradiction; intro hne
    have hcases : i.val < j.val ∨ j.val < i.val := by
      have : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    suffices ∀ a b : Fin k, a.val < b.val →
        w ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ = w ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ → False by
      rcases hcases with h1 | h2
      · exact this i j h1 hij
      · exact this j i h2 hij.symm
    intro a b hab heq
    let d := b.val - a.val
    have hd_pos : 0 < d := by omega
    have hd_lt : d < k := by have := b.isLt; omega
    -- Walk 1: from w(a) to w(b) = w(a) of length d.
    have hw1 : HasWalk Q (w ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)
                         (w ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩) d := by
      have htmp := fn_to_walk w hwa a.val d (by have := b.isLt; omega)
      have hab_eq : (⟨a.val + d, by omega⟩ : Fin (k + 1)) = ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ :=
        Fin.ext (show a.val + d = b.val by omega)
      rw [hab_eq, ← heq] at htmp
      exact htmp
    -- Walk 2: from w(b) to w(k) = u = w(0) to w(a) = w(b) of length (k - b) + a = k - d.
    have hw2a : HasWalk Q (w ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩) u (k - b.val) := by
      have htmp := fn_to_walk w hwa b.val (k - b.val) (by have := b.isLt; omega)
      have hbk : (⟨b.val + (k - b.val), by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ :=
        Fin.ext (show b.val + (k - b.val) = k by have := b.isLt; omega)
      rw [hbk, hwk_end] at htmp
      exact htmp
    have hw2b : HasWalk Q u (w ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩) a.val := by
      have htmp := fn_to_walk w hwa 0 a.val (by have := a.isLt; omega)
      have h0a : (⟨0 + a.val, by omega⟩ : Fin (k + 1)) = ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ :=
        Fin.ext (show 0 + a.val = a.val by omega)
      rw [hw0, h0a] at htmp
      exact htmp
    have hw2 : HasWalk Q (w ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)
                         (w ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩) ((k - b.val) + a.val) := by
      rw [heq]
      exact hw2a.trans (by rw [← heq]; exact hw2b)
    by_cases hd_odd : d % 2 = 1
    · exact hk_min d hd_lt ⟨hd_odd, _, hw1⟩
    · have h2_lt : (k - b.val) + a.val < k := by omega
      have h2_odd : ((k - b.val) + a.val) % 2 = 1 := by omega
      exact hk_min ((k - b.val) + a.val) h2_lt ⟨h2_odd, _, hw2⟩
  · -- Adjacency around the cycle
    intro i
    by_cases hlast : i.val + 1 < k
    · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt hlast
      have := hwa i
      simpa [hmod] using this
    · have hi_eq : i.val + 1 = k := by have := i.isLt; omega
      have hmod : (i.val + 1) % k = 0 := by rw [hi_eq, Nat.mod_self]
      have hstep := hwa i
      have hfin : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ :=
        Fin.ext hi_eq
      rw [hfin, hwk_end, ← hw0] at hstep
      simpa [hmod] using hstep

end OddCycleExtraction

-- ============================================================================
-- Section 6: Orbit Quotient Graph & Lifting C_k and C_{2k} (Main Theorem)
-- ============================================================================

section MainProof

open SimpleGraph

/-- Helper cumulative offset sequence mod p along an odd cycle of orbits. -/
def orbitOffset (cNat : Nat → Nat) (p : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => (cNat r + (p - orbitOffset cNat p r % p)) % p

/-- Lift an odd cycle of orbits to two vertex-disjoint cycles.
    At position r, vertexAt r x is the vertex with coordinate x modulo p.
    Consecutive orbits have a matching given by x + y = edgeSum r modulo p. -/
private theorem lift_odd_orbit_cycle {V : Type} {G : SimpleGraph V} {k p : Nat}
    (hk3 : 3 ≤ k) (hk_odd : k % 2 = 1) (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1)
    (vertexAt : Fin k → Nat → V) (edgeSum : Fin k → Nat)
    (hcoords : ∀ {r s : Fin k} {a b : Nat}, vertexAt r a = vertexAt s b →
      r = s ∧ a % p = b % p)
    (hedge : ∀ (r : Fin k) (a b : Nat), (a + b) % p = edgeSum r % p →
      G.Adj (vertexAt r a) (vertexAt ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ b)) :
    G.HasDisjointCyclePair k := by
  have hk_pos : 0 < k := by omega
  have hp_pos : 0 < p := by omega
  let sumAt (r : Nat) := if h : r < k then edgeSum ⟨r, h⟩ else 0
  -- offset r is the coordinate reached after r steps starting at zero.
  let offset := orbitOffset sumAt p
  have hd_step : ∀ r : Nat, (offset r + offset (r + 1)) % p = sumAt r % p := by
    intro r
    change (orbitOffset sumAt p r + orbitOffset sumAt p (r + 1)) % p = sumAt r % p
    simp only [orbitOffset]
    have hdlt : orbitOffset sumAt p r % p < p := Nat.mod_lt _ hp_pos
    have h0 : (orbitOffset sumAt p r + (sumAt r + (p - orbitOffset sumAt p r % p)) % p) % p =
              (orbitOffset sumAt p r % p + (sumAt r + (p - orbitOffset sumAt p r % p))) % p := by
      simp only [Nat.add_mod, Nat.mod_mod]
    have heq : orbitOffset sumAt p r % p + (sumAt r + (p - orbitOffset sumAt p r % p)) = sumAt r + p := by omega
    rw [h0, heq, Nat.add_mod_right]
  -- Starting at x adds x on even steps and subtracts x on odd steps.
  let phase (x r : Nat) : Nat :=
    if r % 2 = 0 then (x + offset r) % p else (offset r + (p - x % p)) % p
  have phase_step : ∀ (x r : Nat), (phase x r + phase x (r + 1)) % p = sumAt r % p := by
    intro x r
    have hxlt : x % p < p := Nat.mod_lt x hp_pos
    simp only [phase]
    rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
    · have hr1' : (r + 1) % 2 = 1 := by omega
      simp only [hr0, hr1', ↓reduceIte, Nat.one_ne_zero]
      have h1 : ((x + offset r) % p + (offset (r + 1) + (p - x % p)) % p) % p =
                ((x % p + offset r) + (offset (r + 1) + (p - x % p))) % p := by
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [h1]
      have heq : (x % p + offset r) + (offset (r + 1) + (p - x % p)) = (offset r + offset (r + 1)) + p := by omega
      rw [heq, Nat.add_mod_right]
      exact hd_step r
    · have hr0' : (r + 1) % 2 = 0 := by omega
      simp only [hr1, hr0', ↓reduceIte, Nat.one_ne_zero]
      have h1 : ((offset r + (p - x % p)) % p + (x + offset (r + 1)) % p) % p =
                ((offset r + (p - x % p)) + (x % p + offset (r + 1))) % p := by
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [h1]
      have heq : (offset r + (p - x % p)) + (x % p + offset (r + 1)) = (offset r + offset (r + 1)) + p := by omega
      rw [heq, Nat.add_mod_right]
      exact hd_step r
  have he_zero : ∀ x : Nat, phase x 0 = x % p := by
    intro x
    change (if 0 % 2 = 0 then (x + orbitOffset sumAt p 0) % p else _) = x % p
    simp [orbitOffset]
  have he_k : ∀ x : Nat, phase x k = (offset k + (p - x % p)) % p := by
    intro x; simp [phase, hk_odd]
  have phase_injective : ∀ {x y r : Nat}, phase x r = phase y r → x % p = y % p := by
    intro x y r h
    have hxlt : x % p < p := Nat.mod_lt x hp_pos
    have hylt : y % p < p := Nat.mod_lt y hp_pos
    simp only [phase] at h
    by_cases hr : r % 2 = 0
    · simp only [hr, ↓reduceIte] at h
      exact mod_eq_of_add_mod_eq hp_pos h
    · simp only [hr, ↓reduceIte] at h
      rw [Nat.add_comm (offset r), Nat.add_comm (offset r)] at h
      have hsub := mod_eq_of_add_mod_eq hp_pos h
      by_cases hx0 : x % p = 0 <;> by_cases hy0 : y % p = 0
      · omega
      · have hpy : p - y % p < p := by omega
        rw [hx0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt hpy] at hsub; omega
      · have hpx : p - x % p < p := by omega
        rw [hy0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt hpx] at hsub; omega
      · have hpx : p - x % p < p := by omega
        have hpy : p - y % p < p := by omega
        rw [Nat.mod_eq_of_lt hpx, Nat.mod_eq_of_lt hpy] at hsub; omega
  -- Fixed point x* of x ↦ phase x k (mod p):
  let xStar := ((p + 1) / 2 * offset k) % p
  have hxStar_lt : xStar < p := Nat.mod_lt _ hp_pos
  have h2xStar : (xStar + xStar) % p = offset k % p := by
    have h2p : 2 * ((p + 1) / 2) = p + 1 := by omega
    have h1 : (xStar + xStar) % p = (2 * ((p + 1) / 2 * offset k)) % p := by
      simp only [xStar]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.two_mul, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [h1, ← Nat.mul_assoc, h2p, Nat.add_mul, Nat.one_mul, Nat.mul_add_mod_self_left]
  have he_xStar_k : phase xStar k = phase xStar 0 := by
    rw [he_k, he_zero, Nat.mod_eq_of_lt hxStar_lt]
    have h1 : (offset k + (p - xStar)) % p = ((xStar + xStar) + (p - xStar)) % p := by
      rw [Nat.add_mod (offset k), ← h2xStar, ← Nat.add_mod]
    rw [h1]
    have heq : (xStar + xStar) + (p - xStar) = xStar + p := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hxStar_lt]
  -- Swapped pair y₁ = (xStar + 1) % p and y₂ = (xStar + (p - 1)) % p:
  let y₁ := (xStar + 1) % p
  let y₂ := (xStar + (p - 1)) % p
  have hy₁_lt : y₁ < p := Nat.mod_lt _ hp_pos
  have hy₂_lt : y₂ < p := Nat.mod_lt _ hp_pos
  have hy12_sum : (y₁ + y₂) % p = offset k % p := by
    simp only [y₁, y₂]
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq : (xStar + 1) + (xStar + (p - 1)) = (xStar + xStar) + p := by omega
    rw [heq, Nat.add_mod_right]
    exact h2xStar
  have he_y1_k : phase y₁ k = y₂ := by
    rw [he_k, Nat.mod_eq_of_lt hy₁_lt]
    have h1 : (offset k + (p - y₁)) % p = ((y₁ + y₂) + (p - y₁)) % p := by
      rw [Nat.add_mod (offset k), ← hy12_sum, ← Nat.add_mod]
    rw [h1]
    have heq : (y₁ + y₂) + (p - y₁) = y₂ + p := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hy₂_lt]
  have he_y2_k : phase y₂ k = y₁ := by
    rw [he_k, Nat.mod_eq_of_lt hy₂_lt]
    have h1 : (offset k + (p - y₂)) % p = ((y₁ + y₂) + (p - y₂)) % p := by
      rw [Nat.add_mod (offset k), ← hy12_sum, ← Nat.add_mod]
    rw [h1]
    have heq : (y₁ + y₂) + (p - y₂) = y₁ + p := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hy₁_lt]
  -- Pairwise distinctness of xStar, y₁, y₂ (since p ≥ 3):
  have hne_x_y1 : xStar ≠ y₁ := by
    simp only [y₁]
    by_cases h : xStar + 1 < p
    · rw [Nat.mod_eq_of_lt h]; omega
    · have : xStar + 1 = p := by omega
      rw [this, Nat.mod_self]; omega
  have hne_x_y2 : xStar ≠ y₂ := by
    simp only [y₂]
    by_cases h : xStar = 0
    · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have heq : xStar + (p - 1) = (xStar - 1) + p := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have hne_y1_y2 : y₁ ≠ y₂ := by
    simp only [y₁, y₂]
    by_cases h0 : xStar = 0
    · rw [h0, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · by_cases htop : xStar + 1 = p
      · rw [htop, Nat.mod_self]
        have heq : xStar + (p - 1) = (xStar - 1) + p := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        have heq : xStar + (p - 1) = (xStar - 1) + p := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

  -- Knowing a lifted vertex determines its position and its initial coordinate.
  have phase_lt (x r : Nat) : phase x r < p := by
    unfold phase
    split <;> exact Nat.mod_lt _ hp_pos
  have lift_injective {r s : Fin k} {x y : Nat}
      (h : vertexAt r (phase x r.val) = vertexAt s (phase y s.val)) :
      r = s ∧ x % p = y % p := by
    obtain ⟨hrs, hphase⟩ := hcoords h
    subst s
    rw [Nat.mod_eq_of_lt (phase_lt _ _), Nat.mod_eq_of_lt (phase_lt _ _)] at hphase
    exact ⟨rfl, phase_injective hphase⟩
  have next_edge (x : Nat) (r : Fin k) :
      G.Adj (vertexAt r (phase x r.val))
        (vertexAt ⟨(r.val + 1) % k, Nat.mod_lt _ hk_pos⟩ (phase x (r.val + 1))) := by
    apply hedge
    simpa only [sumAt, r.isLt, ↓reduceDIte] using phase_step x r.val
  -- Construct simple cycle C_k:
  let ck : SimpleCycle G k :=
    { hk := hk3
      vert := fun r => vertexAt r (phase xStar r.val)
      injective := fun r₁ r₂ h => (lift_injective h).1
      adj_next := fun r => by
        by_cases hlast : r.val + 1 < k
        · have hmod : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt hlast
          simpa [hmod] using next_edge xStar r
        · have hr_eq : r.val + 1 = k := by have := r.isLt; omega
          have hmod : (r.val + 1) % k = 0 := by rw [hr_eq, Nat.mod_self]
          have h1 := next_edge xStar r
          rw [hr_eq, he_xStar_k] at h1
          simpa [hmod] using h1 }
  -- Construct simple cycle C_{2k}:
  let c2k : SimpleCycle G (2 * k) :=
    { hk := by omega
      vert := fun i =>
        if h : i.val < k then
          vertexAt ⟨i.val, h⟩ (phase y₁ i.val)
        else
          vertexAt ⟨i.val - k, by omega⟩ (phase y₂ (i.val - k))
      injective := by
        intro i j hij
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · simp only [hi, hj, ↓reduceDIte] at hij
          have hr : (⟨i.val, hi⟩ : Fin k) = ⟨j.val, hj⟩ := (lift_injective hij).1
          have hval : i.val = j.val := congrArg (fun x : Fin k => x.val) hr
          exact Fin.ext hval
        · simp only [hi, hj, ↓reduceDIte] at hij
          have heq := (lift_injective hij).2
          rw [Nat.mod_eq_of_lt hy₁_lt, Nat.mod_eq_of_lt hy₂_lt] at heq
          exact absurd heq hne_y1_y2
        · simp only [hi, hj, ↓reduceDIte] at hij
          have heq := (lift_injective hij.symm).2
          rw [Nat.mod_eq_of_lt hy₁_lt, Nat.mod_eq_of_lt hy₂_lt] at heq
          exact absurd heq hne_y1_y2
        · simp only [hi, hj, ↓reduceDIte] at hij
          have hr := (lift_injective hij).1
          have hval : i.val - k = j.val - k := congrArg Fin.val hr
          exact Fin.ext (by omega)
      adj_next := by
        intro i
        by_cases h1 : i.val + 1 < k
        · have hi : i.val < k := by omega
          have hmod2 : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hmod1 : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt h1
          have hstep := next_edge y₁ ⟨i.val, hi⟩
          simp only [hi, hmod2, h1, ↓reduceDIte]
          simpa [hmod1] using hstep
        · by_cases h2 : i.val < k
          · -- Boundary i = k - 1 -> next is k (lap 2, index 0)!
            have hi_eq : i.val + 1 = k := by omega
            have hmod2 : (i.val + 1) % (2 * k) = k := by rw [hi_eq, Nat.mod_eq_of_lt (by omega)]
            have hmod1 : (i.val + 1) % k = 0 := by rw [hi_eq, Nat.mod_self]
            have hstep := next_edge y₁ ⟨i.val, h2⟩
            rw [hi_eq, he_y1_k, ← Nat.mod_eq_of_lt hy₂_lt, ← he_zero y₂] at hstep
            simp only [h2, hmod2, Nat.lt_irrefl, ↓reduceDIte, Nat.sub_self]
            simpa [hmod1] using hstep
          · by_cases h3 : i.val + 1 < 2 * k
            · -- Inside lap 2: k ≤ i < 2k - 1
              have hmod2 : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt h3
              have hnk : ¬ (i.val + 1 < k) := by omega
              let r := i.val - k
              have hr_lt : r < k := by omega
              have hr1_lt : r + 1 < k := by omega
              have hmod1 : (r + 1) % k = r + 1 := Nat.mod_eq_of_lt hr1_lt
              have hstep := next_edge y₂ ⟨r, hr_lt⟩
              have hsub : i.val + 1 - k = r + 1 := by omega
              simp only [h2, hmod2, hnk, ↓reduceDIte, hsub]
              simpa [r, hmod1] using hstep
            · -- Final wrap-around i = 2k - 1 -> next is 0 (lap 1, index 0)!
              have hi_eq : i.val + 1 = 2 * k := by have := i.isLt; omega
              have hmod2 : (i.val + 1) % (2 * k) = 0 := by rw [hi_eq, Nat.mod_self]
              let r := i.val - k
              have hr_eq : r + 1 = k := by omega
              have hr_lt : r < k := by omega
              have hmod1 : (r + 1) % k = 0 := by rw [hr_eq, Nat.mod_self]
              have hstep := next_edge y₂ ⟨r, hr_lt⟩
              rw [hr_eq, he_y2_k, ← Nat.mod_eq_of_lt hy₁_lt, ← he_zero y₁] at hstep
              simp only [h2, hmod2, hk_pos, ↓reduceDIte]
              simpa [r, hmod1] using hstep }
  -- Prove vertex-disjointness of C_k and C_{2k}:
  refine ⟨ck, c2k, ?_⟩
  intro i j hij
  simp only [ck, c2k] at hij
  by_cases hj : j.val < k
  · simp only [hj, ↓reduceDIte] at hij
    have heq := (lift_injective hij).2
    rw [Nat.mod_eq_of_lt hxStar_lt, Nat.mod_eq_of_lt hy₁_lt] at heq
    exact hne_x_y1 heq
  · simp only [hj, ↓reduceDIte] at hij
    have heq := (lift_injective hij).2
    rw [Nat.mod_eq_of_lt hxStar_lt, Nat.mod_eq_of_lt hy₂_lt] at heq
    exact hne_x_y2 heq

/-- Main Theorem for graphs on Fin n:
    Every connected unstable asymmetric simple graph on Fin n contains vertex-disjoint
    simple cycles C_k and C_{2k} for some odd k ≥ 3. -/
theorem mizzi_unstable_asymmetric_fin {n : Nat} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (hasym : G.IsAsymmetric) (hunst : G.IsUnstable) :
    ∃ k : Nat, k % 2 = 1 ∧ 3 ≤ k ∧ G.HasDisjointCyclePair k := by
  obtain ⟨p, α, hp_prime, hp_odd, ⟨v_moved, hv_moved⟩, hα_pow, hα_adj⟩ :=
    TFAut.exists_odd_prime_tf_perm hconn hasym hunst
  have hp3 : 3 ≤ p := by have := hp_prime.1; omega
  have hp_pos : 0 < p := by omega
  -- Basic properties of iterFn α.toFun modulo p:
  have hiter_mul_p : ∀ (q : Nat) (v : Fin n), iterFn α.toFun (q * p) v = v := by
    intro q v
    induction q with
    | zero => simp [iterFn]
    | succ q ih =>
      rw [Nat.succ_mul, iterFn_add, hα_pow, ih]
  have hiter_mod : ∀ (t : Nat) (v : Fin n), iterFn α.toFun (t % p) v = iterFn α.toFun t v := by
    intro t v
    have hdiv : t = t % p + (t / p) * p := by
      have := Nat.div_add_mod t p
      rw [Nat.mul_comm] at this
      omega
    have h1 : iterFn α.toFun t v = iterFn α.toFun (t % p + (t / p) * p) v := by
      rw [← hdiv]
    rw [h1, iterFn_add, hiter_mul_p]
  -- α.invFun = iterFn α.toFun (p - 1)
  have hinv_eq : ∀ v : Fin n, α.invFun v = iterFn α.toFun (p - 1) v := by
    intro v
    have h1 : α.toFun (iterFn α.toFun (p - 1) v) = v := by
      have hp1 : (p - 1) + 1 = p := by omega
      change iterFn α.toFun ((p - 1) + 1) v = v
      rw [hp1]; exact hα_pow v
    have h2 := congrArg α.invFun h1
    rw [α.left_inv] at h2
    exact h2.symm
  -- Adjacency invariance under (α, α⁻¹):
  have hadj_shift_step : ∀ {a b : Nat} {u v : Fin n},
      G.Adj (iterFn α.toFun a u) (iterFn α.toFun b v) →
      G.Adj (iterFn α.toFun (a + 1) u) (iterFn α.toFun (b + (p - 1)) v) := by
    intro a b u v h
    have h1 : G.Adj (α.toFun (iterFn α.toFun a u)) (α.invFun (iterFn α.toFun b v)) :=
      hα_adj _ _ |>.mpr h
    rw [hinv_eq, ← iterFn_add, Nat.add_comm (p - 1) b] at h1
    exact h1
  have hadj_shift_t : ∀ (t : Nat) {a b : Nat} {u v : Fin n},
      G.Adj (iterFn α.toFun a u) (iterFn α.toFun b v) →
      G.Adj (iterFn α.toFun (a + t) u) (iterFn α.toFun (b + t * (p - 1)) v) := by
    intro t
    induction t with
    | zero => intro a b u v h; simpa using h
    | succ t ih =>
      intro a b u v h
      have h1 := hadj_shift_step (ih h)
      have h2 : a + (t + 1) = (a + t) + 1 := by omega
      have h3 : b + (t + 1) * (p - 1) = (b + t * (p - 1)) + (p - 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [h2, h3]; exact h1
  -- Full modular adjacency lemma: if (x + y) % p = (a + b) % p then adj is preserved!
  have hadj_sum_mod : ∀ {a b x y : Nat} {u v : Fin n},
      G.Adj (iterFn α.toFun a u) (iterFn α.toFun b v) →
      (x + y) % p = (a + b) % p →
      G.Adj (iterFn α.toFun x u) (iterFn α.toFun y v) := by
    intro a b x y u v h hsum
    let t := (x % p + (p - a % p)) % p
    have hat : (a + t) % p = x % p := by
      have ha : a % p < p := Nat.mod_lt a hp_pos
      have hx : x % p < p := Nat.mod_lt x hp_pos
      simp only [t]
      have h0 : (a + (x % p + (p - a % p)) % p) % p = (a % p + (x % p + (p - a % p))) % p := by
        simp only [Nat.add_mod, Nat.mod_mod]
      have h1 : a % p + (x % p + (p - a % p)) = x % p + p := by omega
      rw [h0, h1, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    have hbt : (b + t * (p - 1)) % p = y % p := by
      have htp : t * (p - 1) + t = t * p := by
        have h1 : t * (p - 1) + t * 1 = t * ((p - 1) + 1) := (Nat.mul_add t (p - 1) 1).symm
        have hp1 : (p - 1) + 1 = p := by omega
        rw [Nat.mul_one, hp1] at h1
        exact h1
      have hcomb : ((b + t * (p - 1)) + (a + t)) % p = (y + x) % p := by
        have heq : (b + t * (p - 1)) + (a + t) = (a + b) + t * p := by omega
        rw [heq, Nat.add_mul_mod_self_right, Nat.add_comm y x]
        exact hsum.symm
      have hcomb2 : ((b + t * (p - 1)) + x) % p = (y + x) % p := by
        rw [Nat.add_mod, ← hat, ← Nat.add_mod]; exact hcomb
      exact mod_eq_of_add_mod_eq hp_pos hcomb2
    have hshifted := hadj_shift_t t h
    rw [← hiter_mod (a + t), hat, hiter_mod, ← hiter_mod (b + t * (p - 1)), hbt, hiter_mod] at hshifted
    exact hshifted
  -- Orbit relation and non-fixed points:
  let SameOrbit (u v : Fin n) : Prop := ∃ t : Nat, iterFn α.toFun t u = v
  let Moved (u : Fin n) : Prop := α.toFun u ≠ u
  have hsame_refl : ∀ u, SameOrbit u u := fun u => ⟨0, rfl⟩
  have hsame_trans : ∀ {u v w}, SameOrbit u v → SameOrbit v w → SameOrbit u w := by
    intro u v w ⟨t₁, h1⟩ ⟨t₂, h2⟩
    exact ⟨t₂ + t₁, by rw [iterFn_add, h1, h2]⟩
  have hsame_symm : ∀ {u v}, SameOrbit u v → SameOrbit v u := by
    intro u v ⟨t, ht⟩
    refine ⟨p - t % p, ?_⟩
    rw [← ht, ← iterFn_add]
    have hsum : (p - t % p) + t = p + (t - t % p) := by
      have := Nat.mod_lt t hp_pos
      have := Nat.mod_le t p
      omega
    have hdiv : (t - t % p) = p * (t / p) := by
      have := Nat.div_add_mod t p; omega
    rw [hsum, hdiv, iterFn_add, Nat.mul_comm, hiter_mul_p, hα_pow]
  -- If Moved u, then t ↦ iterFn α.toFun t u is injective mod p!
  have horbit_inj : ∀ {u : Fin n}, Moved u → ∀ {a b : Nat},
      iterFn α.toFun a u = iterFn α.toFun b u → a % p = b % p := by
    intro u hmov a b hab
    rw [← hiter_mod a, ← hiter_mod b] at hab
    have ha : a % p < p := Nat.mod_lt a hp_pos
    have hb : b % p < p := Nat.mod_lt b hp_pos
    apply Classical.byContradiction; intro hne
    -- Extract 0 < d < p with iterFn α.toFun d u = u!
    have hex_d : ∃ d, 0 < d ∧ d < p ∧ iterFn α.toFun d u = u := by
      by_cases hlt : a % p < b % p
      · refine ⟨b % p - a % p, by omega, by omega, ?_⟩
        have heq : b % p = a % p + (b % p - a % p) := by omega
        rw [heq, iterFn_add] at hab
        exact (iterFn_cancel α.toFun α.injective (a % p) hab).symm
      · refine ⟨a % p - b % p, by omega, by omega, ?_⟩
        have heq : a % p = b % p + (a % p - b % p) := by omega
        rw [heq, iterFn_add] at hab
        exact iterFn_cancel α.toFun α.injective (b % p) hab
    obtain ⟨d, hd0, hdp, hdu⟩ := hex_d
    obtain ⟨r, hr⟩ := exists_mul_mod_eq_one_of_prime hp_prime hd0 hdp
    have hiter_mul_d : ∀ k, iterFn α.toFun (k * d) u = u := by
      intro k
      induction k with
      | zero => simp [iterFn]
      | succ k ih => rw [Nat.succ_mul, iterFn_add, hdu, ih]
    have h1 : α.toFun u = u := by
      change iterFn α.toFun 1 u = u
      rw [← hr, hiter_mod, hiter_mul_d r]
    exact hmov h1
  have hmoved_orbit : ∀ {u v : Fin n}, SameOrbit u v → (Moved u ↔ Moved v) := by
    intro u v hso
    suffices ∀ {x y : Fin n}, SameOrbit x y → Moved x → Moved y by
      exact ⟨this hso, this (hsame_symm hso)⟩
    intro x y ⟨t, ht⟩ hmx hfixy
    apply hmx
    have h1 : iterFn α.toFun (t + 1) x = iterFn α.toFun t x := by
      change α.toFun (iterFn α.toFun t x) = iterFn α.toFun t x
      rw [ht]
      exact hfixy
    rw [iterFn_succ_right] at h1
    exact iterFn_cancel α.toFun α.injective t h1
  -- Step 4a: Every p-orbit is an independent set!
  have horbit_indep : ∀ {u v : Fin n}, Moved u → SameOrbit u v → ¬ G.Adj u v := by
    intro u v hmov ⟨d, hd⟩ hadj
    -- Apply hadj_sum_mod with a = 0, b = d, x = y = ((p + 1) / 2 * d) % p!
    let m := ((p + 1) / 2 * d) % p
    have h2m : (m + m) % p = (0 + d) % p := by
      have h2p : 2 * ((p + 1) / 2) = p + 1 := by omega
      have h1 : (m + m) % p = (2 * ((p + 1) / 2 * d)) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.two_mul, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [h1, ← Nat.mul_assoc, h2p, Nat.add_mul, Nat.one_mul, Nat.zero_add,
          Nat.mul_add_mod_self_left]
    have h0 : G.Adj (iterFn α.toFun 0 u) (iterFn α.toFun d u) := by simpa [iterFn, hd] using hadj
    have hloop := hadj_sum_mod h0 h2m
    exact G.loopless (iterFn α.toFun m u) hloop
  -- Step 4b: Every fixed point is adjacent to either all or none of a p-orbit!
  have hfixed_orbit_adj : ∀ {z u v : Fin n}, α.toFun z = z → SameOrbit u v →
      (G.Adj z u ↔ G.Adj z v) := by
    intro z u v hz hso
    have hiter_z : ∀ t, iterFn α.toFun t z = z := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => simp [iterFn, ih, hz]
    suffices ∀ {x y : Fin n}, SameOrbit x y → G.Adj z x → G.Adj z y by
      exact ⟨this hso, this (hsame_symm hso)⟩
    intro x y ⟨t, ht⟩ hzx
    have h0 : G.Adj (iterFn α.toFun 0 z) (iterFn α.toFun 0 x) := hzx
    have h1 := hadj_sum_mod (x := p - t % p) (y := t) h0 (by
      have htlt : t % p < p := Nat.mod_lt t hp_pos
      have h0' : ((p - t % p) + t) % p = ((p - t % p) + t % p) % p := by
        simp only [Nat.add_mod, Nat.mod_mod]
      have heq : (p - t % p) + t % p = p := by omega
      rw [Nat.zero_add, Nat.zero_mod, h0', heq, Nat.mod_self])
    rw [hiter_z, ht] at h1
    exact h1
  -- Canonical orbit representative rep(u) = minimum Fin n in the orbit of u!
  have hex_rep : ∀ u : Fin n, ∃ r : Nat, ∃ hr : r < n, SameOrbit u ⟨r, hr⟩ :=
    fun u => ⟨u.val, u.isLt, hsame_refl u⟩
  let repVal (u : Fin n) : Nat :=
    Classical.choose (nat_min_exists (fun r => ∃ hr : r < n, SameOrbit u ⟨r, hr⟩) (hex_rep u))
  have hrep_spec : ∀ u : Fin n,
      (∃ hr : repVal u < n, SameOrbit u ⟨repVal u, hr⟩) ∧
      ∀ r, r < repVal u → ¬ ∃ hr : r < n, SameOrbit u ⟨r, hr⟩ :=
    fun u => Classical.choose_spec
      (nat_min_exists (fun r => ∃ hr : r < n, SameOrbit u ⟨r, hr⟩) (hex_rep u))
  let rep (u : Fin n) : Fin n := ⟨repVal u, (hrep_spec u).1.1⟩
  have hrep_same : ∀ u : Fin n, SameOrbit u (rep u) := fun u => (hrep_spec u).1.2
  have hrep_eq_of_same : ∀ {u v : Fin n}, SameOrbit u v → rep u = rep v := by
    intro u v hso
    apply Fin.ext
    have hle1 : repVal u ≤ repVal v := by
      apply Classical.byContradiction; intro hgt
      apply (hrep_spec u).2 (repVal v) (by omega)
      exact ⟨(hrep_spec v).1.1, hsame_trans hso (hrep_same v)⟩
    have hle2 : repVal v ≤ repVal u := by
      apply Classical.byContradiction; intro hgt
      apply (hrep_spec v).2 (repVal u) (by omega)
      exact ⟨(hrep_spec u).1.1, hsame_trans (hsame_symm hso) (hrep_same u)⟩
    show repVal u = repVal v; omega
  have hrep_idem : ∀ u : Fin n, rep (rep u) = rep u := fun u =>
    (hrep_eq_of_same (hrep_same u)).symm
  -- Step 4c: Define the quotient graph Q on canonical representatives of p-orbits!
  let Q : SimpleGraph (Fin n) :=
    { Adj := fun a b =>
        Moved a ∧ Moved b ∧ rep a = a ∧ rep b = b ∧
        ∃ u v : Fin n, rep u = a ∧ rep v = b ∧ G.Adj u v
      symm := fun ⟨ha, hb, hra, hrb, u, v, hu, hv, hadj⟩ =>
        ⟨hb, ha, hrb, hra, v, u, hv, hu, G.symm hadj⟩
      loopless := fun a ⟨ha, _, hra, _, u, v, hu, hv, hadj⟩ => by
        have hso_ua : SameOrbit u a := hu ▸ hrep_same u
        have hso_va : SameOrbit v a := hv ▸ hrep_same v
        have hso_uv : SameOrbit u v := hsame_trans hso_ua (hsame_symm hso_va)
        have hmu : Moved u := (hmoved_orbit hso_ua).mpr ha
        exact horbit_indep hmu hso_uv hadj }
  -- A coloring would rotate each moved orbit, with opposite directions across every edge.
  have hQ_not_bip : ¬ Q.IsBipartite := by
    intro ⟨col, hcol⟩
    let shift (color : Fin n → Bool) (v : Fin n) :=
      if color (rep v) then α.toFun v else α.invFun v
    have shift_orbit (color : Fin n → Bool) (v : Fin n) : SameOrbit v (shift color v) := by
      cases hc : color (rep v)
      · exact ⟨p - 1, by simpa [shift, hc] using (hinv_eq v).symm⟩
      · exact ⟨1, by simp [shift, hc, iterFn]⟩
    have shift_fixed (color : Fin n → Bool) {v : Fin n} (hv : α.toFun v = v) :
        shift color v = v := by
      have hinv : α.invFun v = v := by rw [← hv, α.left_inv, hv]
      simp [shift, hv, hinv]

    -- The representative stays the same, so reversing the colors undoes each shift.
    have undo (color : Fin n → Bool) (v : Fin n) :
        shift (fun a => !(color a)) (shift color v) = v := by
      have hrep := (hrep_eq_of_same (shift_orbit color v)).symm
      change (if !(color (rep (shift color v))) then α.toFun (shift color v)
              else α.invFun (shift color v)) = v
      rw [hrep]
      cases hc : color (rep v) <;> simp [shift, hc, α.left_inv, α.right_inv]

    have preserves_edges (color : Fin n → Bool)
        (proper : ∀ {a b}, Q.Adj a b → color a ≠ color b)
        {u v : Fin n} (h : G.Adj u v) : G.Adj (shift color u) (shift color v) := by
      by_cases hu : α.toFun u = u
      · rw [shift_fixed color hu]
        exact (hfixed_orbit_adj hu (shift_orbit color v)).mp h
      by_cases hv : α.toFun v = v
      · rw [shift_fixed color hv]
        exact G.symm ((hfixed_orbit_adj hv (shift_orbit color u)).mp (G.symm h))
      have hQedge : Q.Adj (rep u) (rep v) :=
        ⟨(hmoved_orbit (hrep_same u)).mp hu, (hmoved_orbit (hrep_same v)).mp hv,
         hrep_idem u, hrep_idem v, u, v, rfl, rfl, h⟩
      have hopposite := bool_eq_not_of_ne (proper hQedge)
      cases hc : color (rep v)
      · simp [shift, hopposite, hc, (hα_adj u v).mpr h]
      · simp [shift, hopposite, hc, G.symm ((hα_adj v u).mpr (G.symm h))]

    let opposite := fun a => !(col a)
    let e : Bijection (Fin n) (Fin n) :=
      { toFun := shift col
        invFun := shift opposite
        left_inv := undo col
        right_inv := fun v => by simpa [opposite] using undo opposite v }
    let γ : Aut G :=
      { equiv := e
        map_adj := by
          intro u v
          constructor
          · intro h
            have hback : G.Adj (e.invFun (e.toFun u)) (e.invFun (e.toFun v)) :=
              preserves_edges opposite (fun hab => bool_not_ne_not (hcol hab)) h
            simpa only [e.left_inv] using hback
          · exact preserves_edges col hcol }
    have hfixed : shift col v_moved = v_moved :=
      congrArg (fun a : Aut G => a.equiv.toFun v_moved) (hasym γ)
    cases hc : col (rep v_moved)
    · have hinv : α.invFun v_moved = v_moved := by simpa [shift, hc] using hfixed
      exact hv_moved (by simpa only [hinv] using α.right_inv v_moved)
    · exact hv_moved (by simpa [shift, hc] using hfixed)
  -- Step 5: Extract a simple odd cycle O_0, ..., O_{k-1} in Q and lift to disjoint C_k and C_{2k} in G!
  obtain ⟨k, hk_odd, ⟨cycQ⟩⟩ := exists_simple_odd_cycle_of_not_bipartite hQ_not_bip
  have hk3 : 3 ≤ k := cycQ.hk
  have hk_pos : 0 < k := by omega
  -- Each vertex w(r) = cycQ.vert r is a canonical representative of a moved p-orbit!
  have hw_props : ∀ r : Fin k, Moved (cycQ.vert r) ∧ rep (cycQ.vert r) = cycQ.vert r := by
    intro r
    have hadj := cycQ.adj_next r
    exact ⟨hadj.1, hadj.2.2.1⟩
  -- For each r : Fin k, extract a residue c(r) < p such that
  -- ∀ x y, (x + y) % p = c(r) → G.Adj (α^x (w r)) (α^y (w ((r+1)%k)))!
  have hex_c : ∀ r : Fin k, ∃ c : Nat,
      ∀ x y : Nat, (x + y) % p = c % p →
        G.Adj (iterFn α.toFun x (cycQ.vert r))
              (iterFn α.toFun y (cycQ.vert ⟨(r.val + 1) % k, Nat.mod_lt _ hk_pos⟩)) := by
    intro r
    obtain ⟨_, _, _, _, u, v, hu, hv, hadj⟩ := cycQ.adj_next r
    have hso_u : SameOrbit (cycQ.vert r) u := by
      rw [← hu]; exact hsame_symm (hrep_same u)
    have hso_v : SameOrbit (cycQ.vert ⟨(r.val + 1) % k, Nat.mod_lt _ hk_pos⟩) v := by
      rw [← hv]; exact hsame_symm (hrep_same v)
    obtain ⟨a, ha⟩ := hso_u
    obtain ⟨b, hb⟩ := hso_v
    refine ⟨a + b, ?_⟩
    intro x y hxy
    rw [← ha, ← hb] at hadj
    exact hadj_sum_mod hadj hxy
  -- Helper: comparing lifted vertices across orbits and exponents!
  have hlift_eq : ∀ {r₁ r₂ : Fin k} {a b : Nat},
      iterFn α.toFun a (cycQ.vert r₁) = iterFn α.toFun b (cycQ.vert r₂) →
      r₁ = r₂ ∧ a % p = b % p := by
    intro r₁ r₂ a b h
    have hrep1 : rep (iterFn α.toFun a (cycQ.vert r₁)) = cycQ.vert r₁ := by
      have hso : SameOrbit (cycQ.vert r₁) (iterFn α.toFun a (cycQ.vert r₁)) := ⟨a, rfl⟩
      rw [(hrep_eq_of_same hso).symm, (hw_props r₁).2]
    have hrep2 : rep (iterFn α.toFun b (cycQ.vert r₂)) = cycQ.vert r₂ := by
      have hso : SameOrbit (cycQ.vert r₂) (iterFn α.toFun b (cycQ.vert r₂)) := ⟨b, rfl⟩
      rw [(hrep_eq_of_same hso).symm, (hw_props r₂).2]
    have hr : r₁ = r₂ := cycQ.injective (hrep1.symm.trans ((congrArg rep h).trans hrep2))
    subst hr
    exact ⟨rfl, horbit_inj (hw_props r₁).1 h⟩
  refine ⟨k, hk_odd, hk3, ?_⟩
  exact lift_odd_orbit_cycle hk3 hk_odd hp3 hp_odd
    (fun r x => iterFn α.toFun x (cycQ.vert r))
    (fun r => Classical.choose (hex_c r)) hlift_eq (fun r => Classical.choose_spec (hex_c r))

-- ============================================================================
-- Section 7: Transport to Arbitrary Finite Types V
-- ============================================================================

/-- Transport a SimpleGraph along a bijection. -/
def SimpleGraph.transport {V W : Type} (e : Bijection V W) (G : SimpleGraph V) : SimpleGraph W where
  Adj := fun x y => G.Adj (e.invFun x) (e.invFun y)
  symm := fun h => G.symm h
  loopless := fun x h => G.loopless (e.invFun x) h

/-- General Theorem (Russell Mizzi's Unstable Asymmetric Graph Conjecture, arXiv:2603.27559):
    For ANY finite type V (witnessed by a bijection V ≃ Fin n) and ANY connected,
    asymmetric, unstable simple graph G on V, there exists an odd integer k ≥ 3 such that
    G contains BOTH a simple cycle C_k and a simple cycle C_{2k} (and in fact, they are
    vertex-disjoint!). -/
theorem mizzi_unstable_asymmetric_conjecture
    {V : Type} {n : Nat} (e : Bijection V (Fin n)) (G : SimpleGraph V)
    (hconn : G.Connected) (hasym : G.IsAsymmetric) (hunst : G.IsUnstable) :
    ∃ k : Nat, k % 2 = 1 ∧ 3 ≤ k ∧
      G.HasSimpleCycle k ∧ G.HasSimpleCycle (2 * k) ∧ G.HasDisjointCyclePair k := by
  let G' : SimpleGraph (Fin n) := G.transport e
  -- Transport Connected:
  have hconn' : G'.Connected := by
    obtain ⟨⟨v₀⟩, hreach⟩ := hconn
    refine ⟨⟨e.toFun v₀⟩, ?_⟩
    intro x y
    obtain ⟨m, hw⟩ := hreach (e.invFun x) (e.invFun y)
    refine ⟨m, ?_⟩
    have hlift : ∀ {a b : V} {m : Nat},
        HasWalk G a b m → HasWalk G' (e.toFun a) (e.toFun b) m := by
      intro a b m h
      induction h with
      | zero z => exact HasWalk.zero _
      | step hadj _ ih =>
        refine HasWalk.step ?_ ih
        show G.Adj (e.invFun (e.toFun _)) (e.invFun (e.toFun _))
        rwa [e.left_inv, e.left_inv]
    have h1 := hlift hw
    rwa [e.right_inv, e.right_inv] at h1
  -- Transport IsAsymmetric:
  have hasym' : G'.IsAsymmetric := by
    intro f'
    let f : Aut G :=
      { equiv := e.symm.comp (f'.equiv.comp e)
        map_adj := by
          intro u v
          simp only [Bijection.comp, Bijection.symm]
          have h := @f'.map_adj (e.toFun u) (e.toFun v)
          simp only [G', SimpleGraph.transport, e.left_inv] at h
          exact h }
    have hf := hasym f
    apply Aut.ext
    intro x
    have h1 := congrArg (fun a : Aut G => a.equiv.toFun (e.invFun x)) hf
    simp only [f, Bijection.comp, Bijection.symm, Aut.id, Bijection.id, e.right_inv] at h1
    have h2 := congrArg e.toFun h1
    rw [e.right_inv, e.right_inv] at h2
    exact h2
  -- Transport IsUnstable:
  have hunst' : G'.IsUnstable := by
    obtain ⟨φ, hφ⟩ := hunst
    let e2 : Bijection (V × Bool) (Fin n × Bool) :=
      { toFun := fun p => (e.toFun p.1, p.2)
        invFun := fun p => (e.invFun p.1, p.2)
        left_inv := fun ⟨u, b⟩ => Prod.ext (e.left_inv u) rfl
        right_inv := fun ⟨x, b⟩ => Prod.ext (e.right_inv x) rfl }
    let φ' : Aut (cdc G') :=
      { equiv := e2.comp (φ.equiv.comp e2.symm)
        map_adj := by
          intro ⟨x, b₁⟩ ⟨y, b₂⟩
          simp only [e2, Bijection.comp, Bijection.symm, cdc, G', SimpleGraph.transport, e.left_inv]
          exact @φ.map_adj (e.invFun x, b₁) (e.invFun y, b₂) }
    refine ⟨φ', ?_⟩
    intro f' flip hEq
    -- Since G' is asymmetric, f' = id, so φ' = liftAut G' id flip, hence φ = liftAut G id flip!
    have hf' : f' = Aut.id G' := hasym' f'
    rw [hf'] at hEq
    apply hφ (Aut.id G) flip
    apply Aut.ext
    intro ⟨u, b⟩
    have h1 := congrArg (fun a : Aut (cdc G') => a.equiv.toFun (e.toFun u, b)) hEq
    simp only [φ', e2, Bijection.comp, Bijection.symm, liftAut, Aut.id, Bijection.id,
      e.left_inv] at h1 ⊢
    have hf1 : e.toFun (φ.equiv.toFun (u, b)).1 = e.toFun u := congrArg Prod.fst h1
    have hs1 : (φ.equiv.toFun (u, b)).2 = (b ^^ flip) := congrArg Prod.snd h1
    apply Prod.ext
    · have hf2 := congrArg e.invFun hf1
      rwa [e.left_inv, e.left_inv] at hf2
    · exact hs1
  -- Apply the Fin n theorem and pull back the disjoint cycles!
  obtain ⟨k, hk_odd, hk3, ck', c2k', hdisj'⟩ := mizzi_unstable_asymmetric_fin hconn' hasym' hunst'
  let ck : SimpleCycle G k :=
    { hk := ck'.hk
      vert := fun i => e.invFun (ck'.vert i)
      injective := fun i j h => ck'.injective (e.symm.injective h)
      adj_next := fun i => ck'.adj_next i }
  let c2k : SimpleCycle G (2 * k) :=
    { hk := c2k'.hk
      vert := fun i => e.invFun (c2k'.vert i)
      injective := fun i j h => c2k'.injective (e.symm.injective h)
      adj_next := fun i => c2k'.adj_next i }
  refine ⟨k, hk_odd, hk3, ⟨ck⟩, ⟨c2k⟩, ck, c2k, ?_⟩
  intro i j h
  exact hdisj' i j (e.symm.injective h)

end MainProof

-- ============================================================================
-- Section 8: Non-Vacuity Witness (12-Vertex Connected Asymmetric Unstable Graph)
-- ============================================================================

section NonVacuity

open SimpleGraph

/-- Boolean adjacency function for an explicit 12-vertex, 21-edge connected
    asymmetric unstable simple graph partitioned into four 3-orbits:
    O₀ = {0,1,2} (deg 2), O₁ = {3,4,5} (deg 5), O₂ = {6,7,8} (deg 4), O₃ = {9,10,11} (deg 3). -/
def adj12 (u v : Fin 12) : Bool :=
  let a := u.val / 3
  let b := v.val / 3
  let s := (u.val % 3 + v.val % 3) % 3
  if a == b then false
  else
    let lo := if a < b then a else b
    let hi := if a < b then b else a
    if lo == 0 && hi == 1 then s == 0
    else if lo == 0 && hi == 2 then s == 0
    else if lo == 1 && hi == 2 then s != 1
    else if lo == 1 && hi == 3 then s != 1
    else if lo == 2 && hi == 3 then s == 0
    else false

theorem adj12_symm : ∀ u v : Fin 12, adj12 u v = adj12 v u := by decide
theorem adj12_irrefl : ∀ v : Fin 12, adj12 v v = false := by decide

theorem fin12_cases (P : Fin 12 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5)
    (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) :
    ∀ u : Fin 12, P u := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | 7, _ => exact h7
  | 8, _ => exact h8
  | 9, _ => exact h9
  | 10, _ => exact h10
  | 11, _ => exact h11

def witnessG12 : SimpleGraph (Fin 12) where
  Adj := fun u v => adj12 u v = true
  symm := fun {u v} h => by rw [adj12_symm v u]; exact h
  loopless := fun v h => by rw [adj12_irrefl v] at h; exact Bool.false_ne_true h

/-- Every vertex of witnessG12 reaches vertex 0, hence witnessG12 is connected. -/
theorem witnessG12_connected : witnessG12.Connected := by
  have hstep : ∀ a b : Fin 12, adj12 a b = true → witnessG12.Adj a b := fun _ _ h => h
  have h0 : ∀ v : Fin 12, Reachable witnessG12 v 0 := by
    apply fin12_cases (fun v => Reachable witnessG12 v 0)
    · exact ⟨0, HasWalk.zero _⟩
    · exact ⟨3, HasWalk.step (hstep 1 5 rfl) (HasWalk.step (hstep 5 6 rfl) (HasWalk.step (hstep 6 0 rfl) (HasWalk.zero _)))⟩
    · exact ⟨4, HasWalk.step (hstep 2 4 rfl) (HasWalk.step (hstep 4 8 rfl) (HasWalk.step (hstep 8 3 rfl) (HasWalk.step (hstep 3 0 rfl) (HasWalk.zero _))))⟩
    · exact ⟨1, HasWalk.step (hstep 3 0 rfl) (HasWalk.zero _)⟩
    · exact ⟨3, HasWalk.step (hstep 4 8 rfl) (HasWalk.step (hstep 8 3 rfl) (HasWalk.step (hstep 3 0 rfl) (HasWalk.zero _)))⟩
    · exact ⟨2, HasWalk.step (hstep 5 6 rfl) (HasWalk.step (hstep 6 0 rfl) (HasWalk.zero _))⟩
    · exact ⟨1, HasWalk.step (hstep 6 0 rfl) (HasWalk.zero _)⟩
    · exact ⟨3, HasWalk.step (hstep 7 5 rfl) (HasWalk.step (hstep 5 6 rfl) (HasWalk.step (hstep 6 0 rfl) (HasWalk.zero _)))⟩
    · exact ⟨2, HasWalk.step (hstep 8 3 rfl) (HasWalk.step (hstep 3 0 rfl) (HasWalk.zero _))⟩
    · exact ⟨2, HasWalk.step (hstep 9 3 rfl) (HasWalk.step (hstep 3 0 rfl) (HasWalk.zero _))⟩
    · exact ⟨3, HasWalk.step (hstep 10 5 rfl) (HasWalk.step (hstep 5 6 rfl) (HasWalk.step (hstep 6 0 rfl) (HasWalk.zero _)))⟩
    · exact ⟨2, HasWalk.step (hstep 11 3 rfl) (HasWalk.step (hstep 3 0 rfl) (HasWalk.zero _))⟩
  refine ⟨⟨0⟩, fun u v => ?_⟩
  obtain ⟨m₁, h₁⟩ := h0 u
  obtain ⟨m₂, h₂⟩ := h0 v
  exact ⟨m₁ + m₂, h₁.trans h₂.symm⟩

/-- Order-3 shift α(3a + i) = 3a + (i + 1) mod 3 and its inverse β = α⁻¹ on Fin 12. -/
def alpha12 (u : Fin 12) : Fin 12 :=
  ⟨3 * (u.val / 3) + (u.val % 3 + 1) % 3, by omega⟩

def beta12 (u : Fin 12) : Fin 12 :=
  ⟨3 * (u.val / 3) + (u.val % 3 + 2) % 3, by omega⟩

theorem alpha12_beta12 : ∀ u : Fin 12, beta12 (alpha12 u) = u := by decide
theorem beta12_alpha12 : ∀ u : Fin 12, alpha12 (beta12 u) = u := by decide
theorem adj12_tf : ∀ u v : Fin 12, adj12 (alpha12 u) (beta12 v) = adj12 u v := by decide
theorem adj12_tf_inv : ∀ u v : Fin 12, adj12 (beta12 u) (alpha12 v) = adj12 u v := by decide

/-- witnessG12 is unstable: (u, false) ↦ (α(u), false), (u, true) ↦ (β(u), true) is in
    Aut(CDC(witnessG12)) \ (Aut(witnessG12) × Z_2). -/
theorem witnessG12_unstable : witnessG12.IsUnstable := by
  let φ : Aut (cdc witnessG12) :=
    { equiv :=
        { toFun := fun p => (if p.2 then beta12 p.1 else alpha12 p.1, p.2)
          invFun := fun p => (if p.2 then alpha12 p.1 else beta12 p.1, p.2)
          left_inv := fun ⟨u, b⟩ => by
            cases b
            · simp [alpha12_beta12]
            · simp [beta12_alpha12]
          right_inv := fun ⟨u, b⟩ => by
            cases b
            · simp [beta12_alpha12]
            · simp [alpha12_beta12] }
      map_adj := by
        intro ⟨u, b₁⟩ ⟨v, b₂⟩
        cases b₁ <;> cases b₂
        · simp [cdc]
        · simp only [cdc, witnessG12, Bool.false_eq_true, ↓reduceIte, ne_eq, not_false_eq_true,
            and_true, adj12_tf]
        · simp only [cdc, witnessG12, Bool.false_eq_true, ↓reduceIte, ne_eq, adj12_tf_inv]
        · simp [cdc] }
  refine ⟨φ, ?_⟩
  intro f flip hEq
  have h1 := congrArg (fun a : Aut (cdc witnessG12) => (a.equiv.toFun (0, false)).1) hEq
  have h2 := congrArg (fun a : Aut (cdc witnessG12) => (a.equiv.toFun (0, true)).1) hEq
  simp only [φ, liftAut, Bool.false_eq_true, ↓reduceIte] at h1 h2
  have h12 : alpha12 0 = beta12 0 := h1.trans h2.symm
  exact absurd h12 (by decide)

/-- witnessG12 is asymmetric: its unique automorphism is the identity. -/
theorem witnessG12_asymmetric : witnessG12.IsAsymmetric := by
  intro f
  let has3 (u : Fin 12) : Prop :=
    ∃ a b c : Fin 12, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      witnessG12.Adj u a ∧ witnessG12.Adj u b ∧ witnessG12.Adj u c
  have hhas3_map : ∀ u, has3 u → has3 (f.equiv.toFun u) := by
    intro u ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩
    refine ⟨f.equiv.toFun a, f.equiv.toFun b, f.equiv.toFun c,
      fun h => hab (f.equiv.injective h),
      fun h => hac (f.equiv.injective h),
      fun h => hbc (f.equiv.injective h),
      f.map_adj.mpr ha, f.map_adj.mpr hb, f.map_adj.mpr hc⟩
  have hhas3_ge3 : ∀ u : Fin 12, 3 ≤ u.val → has3 u := by
    apply fin12_cases (fun u => 3 ≤ u.val → has3 u)
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro _; exact ⟨0, 6, 8, by decide, by decide, by decide, rfl, rfl, rfl⟩
    · intro _; exact ⟨2, 7, 8, by decide, by decide, by decide, rfl, rfl, rfl⟩
    · intro _; exact ⟨1, 6, 7, by decide, by decide, by decide, rfl, rfl, rfl⟩
    · intro _; exact ⟨0, 3, 5, by decide, by decide, by decide, rfl, rfl, rfl⟩
    · intro _; exact ⟨2, 4, 5, by decide, by decide, by decide, rfl, rfl, rfl⟩
    · intro _; exact ⟨1, 3, 4, by decide, by decide, by decide, rfl, rfl, rfl⟩
    · intro _; exact ⟨3, 5, 6, by decide, by decide, by decide, rfl, rfl, rfl⟩
    · intro _; exact ⟨4, 5, 8, by decide, by decide, by decide, rfl, rfl, rfl⟩
    · intro _; exact ⟨3, 4, 7, by decide, by decide, by decide, rfl, rfl, rfl⟩
  have hnb0 : ∀ v : Fin 12, adj12 0 v = true → v = 3 ∨ v = 6 := by decide
  have hnb1 : ∀ v : Fin 12, adj12 1 v = true → v = 5 ∨ v = 8 := by decide
  have hnb2 : ∀ v : Fin 12, adj12 2 v = true → v = 4 ∨ v = 7 := by decide
  have hnot3_lt3 : ∀ u : Fin 12, u.val < 3 → ¬ has3 u := by
    apply fin12_cases (fun u => u.val < 3 → ¬ has3 u)
    · intro _ ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩
      rcases hnb0 a ha with rfl | rfl <;> rcases hnb0 b hb with rfl | rfl <;>
        rcases hnb0 c hc with rfl | rfl <;> contradiction
    · intro _ ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩
      rcases hnb1 a ha with rfl | rfl <;> rcases hnb1 b hb with rfl | rfl <;>
        rcases hnb1 c hc with rfl | rfl <;> contradiction
    · intro _ ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩
      rcases hnb2 a ha with rfl | rfl <;> rcases hnb2 b hb with rfl | rfl <;>
        rcases hnb2 c hc with rfl | rfl <;> contradiction
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
  -- Step 1: f preserves O₀ = {0, 1, 2} (the unique vertices of degree < 3).
  have hO0_iff : ∀ u : Fin 12, (f.equiv.toFun u).val < 3 ↔ u.val < 3 := by
    intro u
    constructor
    · intro hfu
      apply Classical.byContradiction; intro hnu
      exact hnot3_lt3 _ hfu (hhas3_map u (hhas3_ge3 u (by omega)))
    · intro hu
      apply Classical.byContradiction; intro hnfu
      have h3 := hhas3_ge3 (f.equiv.toFun u) (by omega)
      obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ := h3
      have hback : has3 u := by
        refine ⟨f.equiv.invFun a, f.equiv.invFun b, f.equiv.invFun c,
          fun h => hab (by have := congrArg f.equiv.toFun h; rwa [f.equiv.right_inv, f.equiv.right_inv] at this),
          fun h => hac (by have := congrArg f.equiv.toFun h; rwa [f.equiv.right_inv, f.equiv.right_inv] at this),
          fun h => hbc (by have := congrArg f.equiv.toFun h; rwa [f.equiv.right_inv, f.equiv.right_inv] at this),
          ?_, ?_, ?_⟩
        · exact f.map_adj.mp (by rwa [f.equiv.right_inv])
        · exact f.map_adj.mp (by rwa [f.equiv.right_inv])
        · exact f.map_adj.mp (by rwa [f.equiv.right_inv])
      exact hnot3_lt3 u hu hback
  -- Step 2: f preserves O₃ = {9, 10, 11} (the unique vertices outside O₀ with no neighbor in O₀).
  have hO3_char : ∀ u : Fin 12, 9 ≤ u.val ↔
      (3 ≤ u.val ∧ ∀ w : Fin 12, w.val < 3 → adj12 u w = false) := by decide
  have hO3_iff : ∀ u : Fin 12, 9 ≤ (f.equiv.toFun u).val ↔ 9 ≤ u.val := by
    intro u
    rw [hO3_char (f.equiv.toFun u), hO3_char u]
    constructor
    · intro ⟨hge, hno⟩
      refine ⟨?_, ?_⟩
      · by_cases hlt : u.val < 3
        · have := (hO0_iff u).mpr hlt; omega
        · omega
      · intro w hw
        have hfw : (f.equiv.toFun w).val < 3 := (hO0_iff w).mpr hw
        have hfalse := hno (f.equiv.toFun w) hfw
        cases h : adj12 u w
        · rfl
        · have h1 : adj12 (f.equiv.toFun u) (f.equiv.toFun w) = true := f.map_adj.mpr h
          rw [hfalse] at h1
          exact absurd h1 Bool.false_ne_true
    · intro ⟨hge, hno⟩
      refine ⟨?_, ?_⟩
      · by_cases hlt : (f.equiv.toFun u).val < 3
        · have := (hO0_iff u).mp hlt; omega
        · omega
      · intro w hw
        have hinv_lt : (f.equiv.invFun w).val < 3 := by
          have := (hO0_iff (f.equiv.invFun w)).mp (by rwa [f.equiv.right_inv])
          exact this
        have hfalse := hno (f.equiv.invFun w) hinv_lt
        cases h : adj12 (f.equiv.toFun u) w
        · rfl
        · have h1 : adj12 u (f.equiv.invFun w) = true :=
            f.map_adj.mp (by rwa [f.equiv.right_inv])
          rw [hfalse] at h1
          exact absurd h1 Bool.false_ne_true
  -- Step 3: f preserves O₁ = {3, 4, 5} (the unique vertices in O₁ ∪ O₂ with ≥ 2 neighbors in O₃).
  have hO1_ge2 : ∀ u : Fin 12, 3 ≤ u.val → u.val < 6 →
      ∃ a b : Fin 12, 9 ≤ a.val ∧ 9 ≤ b.val ∧ a ≠ b ∧
        witnessG12.Adj u a ∧ witnessG12.Adj u b := by
    apply fin12_cases (fun u => 3 ≤ u.val → u.val < 6 →
      ∃ a b : Fin 12, 9 ≤ a.val ∧ 9 ≤ b.val ∧ a ≠ b ∧
        witnessG12.Adj u a ∧ witnessG12.Adj u b)
    · intro h1 h2; omega
    · intro h1 h2; omega
    · intro h1 h2; omega
    · intro _ _; exact ⟨9, 11, by decide, by decide, by decide, rfl, rfl⟩
    · intro _ _; exact ⟨10, 11, by decide, by decide, by decide, rfl, rfl⟩
    · intro _ _; exact ⟨9, 10, by decide, by decide, by decide, rfl, rfl⟩
    · intro h1 h2; omega
    · intro h1 h2; omega
    · intro h1 h2; omega
    · intro h1 h2; omega
    · intro h1 h2; omega
    · intro h1 h2; omega
  have hO2_uniq3 : ∀ u a b : Fin 12, 6 ≤ u.val → u.val < 9 → 9 ≤ a.val → 9 ≤ b.val →
      adj12 u a = true → adj12 u b = true → a = b := by decide
  have hO1_imp : ∀ u : Fin 12, 3 ≤ u.val → u.val < 6 →
      3 ≤ (f.equiv.toFun u).val ∧ (f.equiv.toFun u).val < 6 := by
    intro u h1 h2
    have hge3 : 3 ≤ (f.equiv.toFun u).val := by
      by_cases hlt : (f.equiv.toFun u).val < 3
      · have := (hO0_iff u).mp hlt; omega
      · omega
    have hlt9 : (f.equiv.toFun u).val < 9 := by
      by_cases hge : 9 ≤ (f.equiv.toFun u).val
      · have := (hO3_iff u).mp hge; omega
      · omega
    refine ⟨hge3, ?_⟩
    apply Classical.byContradiction; intro hge6
    obtain ⟨a, b, ha9, hb9, hab, hadja, hadjb⟩ := hO1_ge2 u h1 h2
    have heq := hO2_uniq3 (f.equiv.toFun u) (f.equiv.toFun a) (f.equiv.toFun b)
      (by omega) hlt9 ((hO3_iff a).mpr ha9) ((hO3_iff b).mpr hb9)
      (f.map_adj.mpr hadja) (f.map_adj.mpr hadjb)
    exact hab (f.equiv.injective heq)
  have hO2_imp : ∀ u : Fin 12, 6 ≤ u.val → u.val < 9 →
      6 ≤ (f.equiv.toFun u).val ∧ (f.equiv.toFun u).val < 9 := by
    intro u h1 h2
    have hge3 : 3 ≤ (f.equiv.toFun u).val := by
      by_cases hlt : (f.equiv.toFun u).val < 3
      · have := (hO0_iff u).mp hlt; omega
      · omega
    have hlt9 : (f.equiv.toFun u).val < 9 := by
      by_cases hge : 9 ≤ (f.equiv.toFun u).val
      · have := (hO3_iff u).mp hge; omega
      · omega
    refine ⟨?_, hlt9⟩
    apply Classical.byContradiction; intro hlt6
    obtain ⟨a, b, ha9, hb9, hab, hadja, hadjb⟩ := hO1_ge2 (f.equiv.toFun u) hge3 (by omega)
    have hinv_a9 : 9 ≤ (f.equiv.invFun a).val :=
      (hO3_iff (f.equiv.invFun a)).mp (by rwa [f.equiv.right_inv])
    have hinv_b9 : 9 ≤ (f.equiv.invFun b).val :=
      (hO3_iff (f.equiv.invFun b)).mp (by rwa [f.equiv.right_inv])
    have heq := hO2_uniq3 u (f.equiv.invFun a) (f.equiv.invFun b) h1 h2 hinv_a9 hinv_b9
      (f.map_adj.mp (by rwa [f.equiv.right_inv]))
      (f.map_adj.mp (by rwa [f.equiv.right_inv]))
    have : a = b := by
      have := congrArg f.equiv.toFun heq
      rwa [f.equiv.right_inv, f.equiv.right_inv] at this
    exact hab this
  -- Step 4: Unique matching edges pin down f on O₁, O₂, O₃ from f(0), f(1), f(2)!
  have hpin01 : ∀ u v : Fin 12, u.val < 3 → 3 ≤ v.val → v.val < 6 → adj12 u v = true →
      v = if u = 0 then 3 else if u = 1 then 5 else 4 := by decide
  have hpin02 : ∀ u v : Fin 12, u.val < 3 → 6 ≤ v.val → v.val < 9 → adj12 u v = true →
      v = if u = 0 then 6 else if u = 1 then 8 else 7 := by decide
  have hpin23 : ∀ u v : Fin 12, 6 ≤ u.val → u.val < 9 → 9 ≤ v.val → adj12 u v = true →
      v = if u = 6 then 9 else if u = 7 then 11 else 10 := by decide
  have hf3 : f.equiv.toFun 3 = if f.equiv.toFun 0 = 0 then 3 else if f.equiv.toFun 0 = 1 then 5 else 4 :=
    hpin01 _ _ ((hO0_iff 0).mpr (by decide)) (hO1_imp 3 (by decide) (by decide)).1
      (hO1_imp 3 (by decide) (by decide)).2 (f.map_adj.mpr rfl)
  have hf4 : f.equiv.toFun 4 = if f.equiv.toFun 2 = 0 then 3 else if f.equiv.toFun 2 = 1 then 5 else 4 :=
    hpin01 _ _ ((hO0_iff 2).mpr (by decide)) (hO1_imp 4 (by decide) (by decide)).1
      (hO1_imp 4 (by decide) (by decide)).2 (f.map_adj.mpr rfl)
  have hf5 : f.equiv.toFun 5 = if f.equiv.toFun 1 = 0 then 3 else if f.equiv.toFun 1 = 1 then 5 else 4 :=
    hpin01 _ _ ((hO0_iff 1).mpr (by decide)) (hO1_imp 5 (by decide) (by decide)).1
      (hO1_imp 5 (by decide) (by decide)).2 (f.map_adj.mpr rfl)
  have hf6 : f.equiv.toFun 6 = if f.equiv.toFun 0 = 0 then 6 else if f.equiv.toFun 0 = 1 then 8 else 7 :=
    hpin02 _ _ ((hO0_iff 0).mpr (by decide)) (hO2_imp 6 (by decide) (by decide)).1
      (hO2_imp 6 (by decide) (by decide)).2 (f.map_adj.mpr rfl)
  have hf7 : f.equiv.toFun 7 = if f.equiv.toFun 2 = 0 then 6 else if f.equiv.toFun 2 = 1 then 8 else 7 :=
    hpin02 _ _ ((hO0_iff 2).mpr (by decide)) (hO2_imp 7 (by decide) (by decide)).1
      (hO2_imp 7 (by decide) (by decide)).2 (f.map_adj.mpr rfl)
  have hf8 : f.equiv.toFun 8 = if f.equiv.toFun 1 = 0 then 6 else if f.equiv.toFun 1 = 1 then 8 else 7 :=
    hpin02 _ _ ((hO0_iff 1).mpr (by decide)) (hO2_imp 8 (by decide) (by decide)).1
      (hO2_imp 8 (by decide) (by decide)).2 (f.map_adj.mpr rfl)
  have hf9 : f.equiv.toFun 9 = if f.equiv.toFun 6 = 6 then 9 else if f.equiv.toFun 6 = 7 then 11 else 10 :=
    hpin23 _ _ (hO2_imp 6 (by decide) (by decide)).1 (hO2_imp 6 (by decide) (by decide)).2
      ((hO3_iff 9).mpr (by decide)) (f.map_adj.mpr rfl)
  have hf10 : f.equiv.toFun 10 = if f.equiv.toFun 8 = 6 then 9 else if f.equiv.toFun 8 = 7 then 11 else 10 :=
    hpin23 _ _ (hO2_imp 8 (by decide) (by decide)).1 (hO2_imp 8 (by decide) (by decide)).2
      ((hO3_iff 10).mpr (by decide)) (f.map_adj.mpr rfl)
  have hf11 : f.equiv.toFun 11 = if f.equiv.toFun 7 = 6 then 9 else if f.equiv.toFun 7 = 7 then 11 else 10 :=
    hpin23 _ _ (hO2_imp 7 (by decide) (by decide)).1 (hO2_imp 7 (by decide) (by decide)).2
      ((hO3_iff 11).mpr (by decide)) (f.map_adj.mpr rfl)
  -- Step 5: Exhaust the 6 permutations of {0, 1, 2}; the 5 non-identity ones contradict f.map_adj!
  have hlt3_cases : ∀ x : Fin 12, x.val < 3 → x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have h01 : f.equiv.toFun 0 ≠ f.equiv.toFun 1 := fun h => absurd (f.equiv.injective h) (by decide)
  have h02 : f.equiv.toFun 0 ≠ f.equiv.toFun 2 := fun h => absurd (f.equiv.injective h) (by decide)
  have h12 : f.equiv.toFun 1 ≠ f.equiv.toFun 2 := fun h => absurd (f.equiv.injective h) (by decide)
  have hno37 : ¬ witnessG12.Adj (f.equiv.toFun 3) (f.equiv.toFun 7) := fun h =>
    Bool.false_ne_true (f.map_adj.mp h)
  have hno310 : ¬ witnessG12.Adj (f.equiv.toFun 3) (f.equiv.toFun 10) := fun h =>
    Bool.false_ne_true (f.map_adj.mp h)
  have hid012 : f.equiv.toFun 0 = 0 ∧ f.equiv.toFun 1 = 1 ∧ f.equiv.toFun 2 = 2 := by
    rcases hlt3_cases _ ((hO0_iff 0).mpr (by decide)) with hp0 | hp0 | hp0 <;>
    rcases hlt3_cases _ ((hO0_iff 1).mpr (by decide)) with hp1 | hp1 | hp1 <;>
    rcases hlt3_cases _ ((hO0_iff 2).mpr (by decide)) with hp2 | hp2 | hp2
    all_goals
      try (rw [hp0, hp1] at h01; exact absurd rfl h01)
      try (rw [hp0, hp2] at h02; exact absurd rfl h02)
      try (rw [hp1, hp2] at h12; exact absurd rfl h12)
    · exact ⟨hp0, hp1, hp2⟩
    · exfalso; rw [hp0] at hf3; rw [hp1] at hf8; rw [hf8] at hf10
      rw [hf3, hf10] at hno310; exact hno310 rfl
    · exfalso; rw [hp0] at hf3; rw [hp2] at hf7
      rw [hf3, hf7] at hno37; exact hno37 rfl
    · exfalso; rw [hp0] at hf3; rw [hp2] at hf7
      rw [hf3, hf7] at hno37; exact hno37 rfl
    · exfalso; rw [hp0] at hf3; rw [hp2] at hf7
      rw [hf3, hf7] at hno37; exact hno37 rfl
    · exfalso; rw [hp0] at hf3; rw [hp1] at hf8; rw [hf8] at hf10
      rw [hf3, hf10] at hno310; exact hno310 rfl
  obtain ⟨h0, h1, h2⟩ := hid012
  apply Aut.ext
  apply fin12_cases (fun v => f.equiv.toFun v = (Aut.id witnessG12).equiv.toFun v)
  · exact h0
  · exact h1
  · exact h2
  · rw [hf3, h0]; rfl
  · rw [hf4, h2]; rfl
  · rw [hf5, h1]; rfl
  · rw [hf6, h0]; rfl
  · rw [hf7, h2]; rfl
  · rw [hf8, h1]; rfl
  · rw [hf9, hf6, h0]; rfl
  · rw [hf10, hf8, h1]; rfl
  · rw [hf11, hf7, h2]; rfl

/-- Non-vacuity theorem: connected asymmetric unstable graphs exist (verified on 12 vertices),
    confirming that `mizzi_unstable_asymmetric_conjecture` is non-vacuously satisfied. -/
theorem nonvacuity_witness_12 :
    ∃ G : SimpleGraph (Fin 12), G.Connected ∧ G.IsAsymmetric ∧ G.IsUnstable :=
  ⟨witnessG12, witnessG12_connected, witnessG12_asymmetric, witnessG12_unstable⟩

end NonVacuity

end MizziConjecture

#print axioms MizziConjecture.mizzi_unstable_asymmetric_conjecture
#print axioms MizziConjecture.SimpleGraph.liftAut_injective
#print axioms MizziConjecture.nonvacuity_witness_12
