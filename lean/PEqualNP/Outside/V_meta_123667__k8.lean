import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123667__k8.Elim
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end PEqualNP.Outside.V_meta_123667__k8.Elim

namespace PEqualNP.Outside.V_meta_123667__k8.Support

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

inductive Expr where
  | lit (b : Bool)
  | var (i : ℕ)
  | inv (a : Expr)
  | conj (a b : Expr)
  | disj (a b : Expr)

namespace Expr

def vars : Expr → List ℕ
  | .lit _ => []
  | .var i => [i]
  | .inv a => a.vars
  | .conj a b | .disj a b => a.vars ++ b.vars

def support (a : Expr) : Finset ℕ := a.vars.toFinset

theorem mem_support {a : Expr} {i : ℕ} : i ∈ a.support ↔ i ∈ a.vars :=
  List.mem_toFinset

def eval (x : ℕ → Bool) : Expr → Bool
  | .lit b => b
  | .var i => x i
  | .inv a => !(a.eval x)
  | .conj a b => a.eval x && b.eval x
  | .disj a b => a.eval x || b.eval x

theorem eval_congr (a : Expr) {x y : ℕ → Bool}
    (h : ∀ i ∈ a.vars, x i = y i) : a.eval x = a.eval y := by
  induction a with
  | lit b => rfl
  | var i => exact h i (by simp [vars])
  | inv a ih => simp only [eval, ih h]
  | conj a b iha ihb | disj a b iha ihb =>
    have ha := iha (fun i hi => h i (List.mem_append_left _ hi))
    have hb := ihb (fun i hi => h i (List.mem_append_right _ hi))
    simp only [eval, ha, hb]

def subst (a : Expr) (p : ℕ) (v : Expr) : Expr :=
  match a with
  | .lit b => .lit b
  | .var i => if i = p then v else .var i
  | .inv a => .inv (a.subst p v)
  | .conj a b => .conj (a.subst p v) (b.subst p v)
  | .disj a b => .disj (a.subst p v) (b.subst p v)

theorem eval_subst (a v : Expr) (p : ℕ) (x : ℕ → Bool) :
    (a.subst p v).eval x = a.eval (fun q => if q = p then v.eval x else x q) := by
  induction a with
  | lit b => rfl
  | var i => by_cases h : i = p <;> simp [subst, eval, h]
  | inv a ih => simp only [subst, eval, ih]
  | conj a b iha ihb | disj a b iha ihb => simp only [subst, eval, iha, ihb]

theorem subst_noop (a v : Expr) {p : ℕ} (h : p ∉ a.vars) :
    a.subst p v = a := by
  induction a with
  | lit b => rfl
  | var i =>
    have hp : i ≠ p := by simpa [vars, eq_comm] using h
    simp [subst, hp]
  | inv a ih => simp only [subst, ih h]
  | conj a b iha ihb | disj a b iha ihb =>
    have ha : p ∉ a.vars := fun ha => h (List.mem_append_left _ ha)
    have hb : p ∉ b.vars := fun hb => h (List.mem_append_right _ hb)
    simp only [subst, iha ha, ihb hb]

theorem mem_subst (a v : Expr) (p i : ℕ) :
    i ∈ (a.subst p v).vars ↔
      (i ∈ a.vars ∧ i ≠ p) ∨ (p ∈ a.vars ∧ i ∈ v.vars) := by
  induction a with
  | lit b => simp [subst, vars]
  | var q =>
    by_cases hp : q = p
    · subst q
      simp only [subst, vars, List.mem_singleton, true_and]
      tauto
    · simp only [subst, vars, ite_eq_right hp, List.mem_singleton, Ne.symm hp,
        false_and, or_false]
      constructor
      · rintro rfl; exact ⟨rfl, hp⟩
      · exact And.left
  | inv a ih => simpa only [subst, vars] using ih
  | conj a b iha ihb | disj a b iha ihb =>
    simp only [subst, vars, List.mem_append, iha, ihb]
    tauto

theorem vars_length_subst (a v : Expr) (p : ℕ) :
    (a.subst p v).vars.length + a.vars.count p =
      a.vars.length + a.vars.count p * v.vars.length := by
  induction a with
  | lit b => simp [subst, vars]
  | var i =>
    by_cases h : i = p
    · subst i
      simp [subst, vars, Nat.add_comm]
    · simp [subst, vars, h]
  | inv a ih => simpa only [subst, vars] using ih
  | conj a b iha ihb | disj a b iha ihb =>
    simp only [subst, vars, List.length_append, List.count_append, Nat.add_mul]
    omega

theorem subst_bounds (a v : Expr) (p b : ℕ) (hb : v.vars.length ≤ b + 1) :
    (a.subst p v).support.card ≤ a.support.card + b ∧
    (a.vars.Nodup → (a.subst p v).support.card = a.support.card + b →
      (a.subst p v).vars.Nodup) := by
  by_cases hp : p ∈ a.vars
  · have herase := Finset.card_erase_of_mem (mem_support.mpr hp)
    have hs : (a.subst p v).support ⊆ a.support.erase p ∪ v.support := by
      intro i hi
      rw [mem_support, mem_subst] at hi
      rcases hi with ⟨hi, ne⟩ | ⟨_, hi⟩
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne, mem_support.mpr hi⟩)
      · exact Finset.mem_union_right _ (mem_support.mpr hi)
    have h1 := Finset.card_le_card hs
    have h2 := Finset.card_union_le (a.support.erase p) v.support
    have h3 : v.support.card ≤ v.vars.length := List.toFinset_card_le v.vars
    have h4 : 0 < a.support.card := Finset.card_pos.mpr ⟨p, mem_support.mpr hp⟩
    refine ⟨by omega, ?_⟩
    intro hn he
    have hl := vars_length_subst a v p
    rw [List.count_eq_one_of_mem hn hp, Nat.one_mul] at hl
    have hnodup := List.toFinset_card_of_nodup hn
    change a.support.card = a.vars.length at hnodup
    have hle : (a.subst p v).support.card ≤ (a.subst p v).vars.length :=
      List.toFinset_card_le (a.subst p v).vars
    have hEq : (a.subst p v).support.card = (a.subst p v).vars.length := by omega
    exact (Multiset.toFinset_card_eq_card_iff_nodup
      (m := ((a.subst p v).vars : Multiset ℕ))).mp hEq
  · rw [subst_noop a v hp]
    exact ⟨by omega, fun hn _ => hn⟩

def Monotone (a : Expr) : Prop :=
  ∀ (x y : ℕ → Bool), (∀ i, x i ≤ y i) → a.eval x ≤ a.eval y

def IncreasingAt (a : Expr) (p : ℕ) : Prop :=
  ∀ (x y : ℕ → Bool), (∀ i ≠ p, x i = y i) → x p ≤ y p → a.eval x ≤ a.eval y

def DecreasingAt (a : Expr) (p : ℕ) : Prop :=
  ∀ (x y : ℕ → Bool), (∀ i ≠ p, x i = y i) → x p ≤ y p → a.eval y ≤ a.eval x

theorem and_mono : ∀ a b c d : Bool, a ≤ b → c ≤ d → (a && c) ≤ (b && d) := by
  decide

theorem or_mono : ∀ a b c d : Bool, a ≤ b → c ≤ d → (a || c) ≤ (b || d) := by
  decide

theorem not_anti : ∀ a b : Bool, a ≤ b → (!b) ≤ (!a) := by
  decide

def NoInv : Expr → Prop
  | .lit _ | .var _ => True
  | .inv _ => False
  | .conj a b | .disj a b => a.NoInv ∧ b.NoInv

theorem monotone_of_noInv (a : Expr) (h : a.NoInv) : a.Monotone := by
  induction a with
  | lit b => intro _ _ _; exact le_rfl
  | var i => intro _ _ hxy; exact hxy i
  | inv a => exact False.elim h
  | conj a b ha hb =>
    intro x y hxy
    exact and_mono _ _ _ _ (ha h.1 x y hxy) (hb h.2 x y hxy)
  | disj a b ha hb =>
    intro x y hxy
    exact or_mono _ _ _ _ (ha h.1 x y hxy) (hb h.2 x y hxy)

theorem noInv_subst (a v : Expr) (p : ℕ) (ha : a.NoInv) (hv : v.NoInv) :
    (a.subst p v).NoInv := by
  induction a with
  | lit b => trivial
  | var i => by_cases h : i = p <;> simp [subst, NoInv, h, hv]
  | inv a => exact False.elim ha
  | conj a b iha ihb | disj a b iha ihb => exact ⟨iha ha.1, ihb ha.2⟩

theorem read_once_unate (a : Expr) (h : a.vars.Nodup) (p : ℕ) :
    a.IncreasingAt p ∨ a.DecreasingAt p := by
  have helper (a b : Expr) (f : Bool → Bool → Bool)
      (hf : ∀ a b c d : Bool, a ≤ b → c ≤ d → f a c ≤ f b d)
      (hd : ∀ i ∈ a.vars, i ∉ b.vars)
      (ha : a.IncreasingAt p ∨ a.DecreasingAt p)
      (hb : b.IncreasingAt p ∨ b.DecreasingAt p) :
      (∀ (x y : ℕ → Bool), (∀ i ≠ p, x i = y i) → x p ≤ y p →
        f (a.eval x) (b.eval x) ≤ f (a.eval y) (b.eval y)) ∨
      (∀ (x y : ℕ → Bool), (∀ i ≠ p, x i = y i) → x p ≤ y p →
        f (a.eval y) (b.eval y) ≤ f (a.eval x) (b.eval x)) := by
    by_cases hp : p ∈ a.vars
    · have hb' : p ∉ b.vars := hd p hp
      have eq (x y : ℕ → Bool) (hxy : ∀ i ≠ p, x i = y i) : b.eval x = b.eval y :=
        b.eval_congr (fun i hi => hxy i (fun e => hb' (e ▸ hi)))
      rcases ha with ha | ha
      · exact .inl (fun x y hxy hp => hf _ _ _ _ (ha x y hxy hp) (le_of_eq (eq x y hxy)))
      · exact .inr (fun x y hxy hp => hf _ _ _ _ (ha x y hxy hp) (le_of_eq (eq x y hxy).symm))
    · have eq (x y : ℕ → Bool) (hxy : ∀ i ≠ p, x i = y i) : a.eval x = a.eval y :=
        a.eval_congr (fun i hi => hxy i (fun e => hp (e ▸ hi)))
      rcases hb with hb | hb
      · exact .inl (fun x y hxy hp => hf _ _ _ _ (le_of_eq (eq x y hxy)) (hb x y hxy hp))
      · exact .inr (fun x y hxy hp => hf _ _ _ _ (le_of_eq (eq x y hxy).symm) (hb x y hxy hp))
  induction a with
  | lit b => exact .inl (fun _ _ _ _ => le_rfl)
  | var i =>
    left
    intro x y hxy hp
    by_cases he : i = p
    · simpa [eval, he] using hp
    · exact le_of_eq (hxy i he)
  | inv a ih =>
    rcases ih h with hp | hp
    · exact .inr (fun x y hxy hle => not_anti _ _ (hp x y hxy hle))
    · exact .inl (fun x y hxy hle => not_anti _ _ (hp x y hxy hle))
  | conj a b iha ihb =>
    have h' := List.nodup_append.mp (show (a.vars ++ b.vars).Nodup from h)
    exact helper a b (· && ·) and_mono (fun i hi hj => h'.2.2 i hi i hj rfl)
      (iha h'.1) (ihb h'.2.1)
  | disj a b iha ihb =>
    have h' := List.nodup_append.mp (show (a.vars ++ b.vars).Nodup from h)
    exact helper a b (· || ·) or_mono (fun i hi hj => h'.2.2 i hi i hj rfl)
      (iha h'.1) (ihb h'.2.1)

end Expr

def gateExpr (g : Gate) : Expr :=
  match g.op, g.inputs with
  | .and, [] => .lit true
  | .and, [i] => .var i
  | .and, i :: j :: _ => .conj (.var i) (.var j)
  | .or, [] => .lit false
  | .or, [i] => .var i
  | .or, i :: j :: _ => .disj (.var i) (.var j)
  | .not, [] => .lit true
  | .not, i :: _ => .inv (.var i)
  | _, _ => .lit false

def isNot (g : Gate) : Bool :=
  match g.op with
  | .not => true
  | _ => false

def binaryBudget (gs : List Gate) : ℕ := gs.countP fun g => !isNot g

theorem gates_split (gs : List Gate) : binaryBudget gs + gs.countP isNot = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [binaryBudget, List.countP_cons] at ih ⊢
    cases isNot g <;> simp <;> omega

private theorem gateExpr_budget (g : Gate) :
    (gateExpr g).vars.length ≤ (if !isNot g then 1 else 0) + 1 := by
  obtain ⟨op, xs⟩ := g
  rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩ <;> cases op <;>
    simp [gateExpr, Expr.vars, isNot]

private theorem gateExpr_mem (g : Gate) {i : ℕ} (h : i ∈ (gateExpr g).vars) :
    i ∈ g.inputs := by
  obtain ⟨op, xs⟩ := g
  rcases xs with _ | ⟨j, _ | ⟨k, t⟩⟩ <;> cases op <;>
    simp_all [gateExpr, Expr.vars] <;> tauto

private theorem gateExpr_noInv (g : Gate) (h : isNot g = false) :
    (gateExpr g).NoInv := by
  obtain ⟨op, xs⟩ := g
  rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩ <;> cases op <;> simp_all [gateExpr, Expr.NoInv, isNot]

private abbrev Legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

private theorem gateExpr_eval (g : Gate) (h : Legal g) (x : ℕ → Bool) :
    (gateExpr g).eval x = g.op.eval (g.inputs.map x) := by
  obtain ⟨op, xs⟩ := g
  obtain ⟨hop, hx⟩ := h
  change op = .and ∨ op = .or ∨ op = .not at hop
  change xs.length ≤ 2 at hx
  rcases hop with rfl | rfl | rfl <;>
    rcases xs with _ | ⟨i, _ | ⟨j, _ | ⟨k, t⟩⟩⟩ <;>
    simp_all [Expr.eval, gateExpr, GateOp.eval]

def expand (n : ℕ) (gs : List Gate) (f : Expr) : Expr :=
  match gs with
  | [] => f
  | g :: gs => (expand (n + 1) gs f).subst n (gateExpr g)

private theorem expand_bounds (gs : List Gate) (n : ℕ) (f : Expr) :
    (expand n gs f).support.card ≤ f.support.card + binaryBudget gs ∧
    (f.vars.Nodup → (expand n gs f).support.card = f.support.card + binaryBudget gs →
      (expand n gs f).vars.Nodup) := by
  induction gs generalizing n with
  | nil => exact ⟨le_rfl, fun h _ => h⟩
  | cons g gs ih =>
    have ⟨h₁, h₂⟩ := ih (n + 1)
    let b : ℕ := if !isNot g then 1 else 0
    have ⟨h₃, h₄⟩ := Expr.subst_bounds (expand (n + 1) gs f) (gateExpr g) n b (gateExpr_budget g)
    change (expand n (g :: gs) f).support.card ≤ (expand (n + 1) gs f).support.card + b at h₃
    have hb : binaryBudget (g :: gs) = binaryBudget gs + b := by
      simp only [binaryBudget, List.countP_cons, b]
    refine ⟨by omega, ?_⟩
    intro hf he
    have hTail : (expand (n + 1) gs f).support.card = f.support.card + binaryBudget gs := by omega
    have hStep : (expand n (g :: gs) f).support.card = (expand (n + 1) gs f).support.card + b := by
      omega
    exact h₄ (h₂ hf hTail) hStep

private abbrev Back (n : ℕ) (gs : List Gate) : Prop :=
  ∀ (j : ℕ) (hj : j < gs.length), ∀ i ∈ gs[j].inputs, i < n + j

private theorem end_below (gs : List Gate) (n : ℕ) (f : Expr) (h : Back n gs)
    (hf : ∀ i ∈ f.vars, i < n + gs.length) : ∀ i ∈ (expand n gs f).vars, i < n := by
  induction gs generalizing n with
  | nil => simpa [expand] using hf
  | cons g gs ih =>
    have hg : ∀ i ∈ g.inputs, i < n := by
      intro i hi
      have hi' := h 0 (by simp) i hi
      omega
    have ht : Back (n + 1) gs := by
      intro j hj i hi
      have ht := h (j + 1) (by simpa) i (by simpa using hi)
      omega
    intro i hi
    change i ∈ ((expand (n + 1) gs f).subst n (gateExpr g)).vars at hi
    rw [Expr.mem_subst] at hi
    rcases hi with ⟨hi, hn⟩ | ⟨_, hi⟩
    · have hi' := ih (n + 1) ht (fun i hi => by have := hf i hi; simp at this; omega) i hi
      omega
    · exact hg i (gateExpr_mem g hi)

private theorem expand_noInv (gs : List Gate) (n : ℕ) (f : Expr)
    (hg : ∀ g ∈ gs, isNot g = false) (hf : f.NoInv) : (expand n gs f).NoInv := by
  induction gs generalizing n with
  | nil => exact hf
  | cons g gs ih =>
    exact Expr.noInv_subst _ _ _ (ih _ (fun g hm => hg g (by simp [hm])))
      (gateExpr_noInv g (hg g (by simp)))

private def boolStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem getD_snoc (w : List Bool) (b : Bool) (i : ℕ) :
    (w ++ [b]).getD i false = if i = w.length then b else w.getD i false := by
  by_cases hi : i < w.length
  · rw [List.getD_append _ _ _ _ hi, ite_eq_right (by omega)]
  rw [List.getD_append_right _ _ _ _ (by omega), List.getD_eq_default w false (by omega)]
  by_cases he : i = w.length
  · simp [he]
  · rw [ite_eq_right he, List.getD_eq_default _ _ (by simp; omega)]

private theorem expand_eval (gs : List Gate) (w : List Bool) (f : Expr)
    (h : ∀ g ∈ gs, Legal g) :
    f.eval (fun i => (gs.foldl boolStep w).getD i false) =
      (expand w.length gs f).eval (fun i => w.getD i false) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ (fun g hm => h g (by simp [hm]))]
    have hg := h g (by simp)
    have hlen : (boolStep w g).length = w.length + 1 := by simp [boolStep]
    rw [hlen]
    change (expand (w.length + 1) gs f).eval (fun i => (boolStep w g).getD i false) =
      ((expand (w.length + 1) gs f).subst w.length (gateExpr g)).eval (fun i => w.getD i false)
    rw [Expr.eval_subst, gateExpr_eval g hg]
    exact Expr.eval_congr _ (fun i _ => getD_snoc _ _ _)

private theorem wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size := by
  change (C.gates.foldl boolStep x).length = x.length + C.gates.length
  generalize C.gates = gs
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp [ih, boolStep, Nat.add_comm, Nat.add_left_comm]

theorem circuit_expr (n : ℕ) (C : Circuit) (fan : FanInTwo C) (back : ReadsBack n C) :
    ∃ f : Expr,
      (∀ x : List Bool, x.length = n → f.eval (fun i => x.getD i false) = C.eval x) ∧
      (∀ i ∈ f.vars, i < n) ∧
      f.support.card ≤ 1 + binaryBudget C.gates ∧
      (f.support.card = 1 + binaryBudget C.gates → f.vars.Nodup) ∧
      (C.gates.countP isNot = 0 → f.Monotone) := by
  by_cases hout : C.output < n + C.gates.length
  · let f := expand n C.gates (.var C.output)
    have ⟨hbound, hnodup⟩ := expand_bounds C.gates n (.var C.output)
    have hcard : (Expr.var C.output).support.card = 1 := by simp [Expr.support, Expr.vars]
    have hBack : Back n C.gates := by
      intro j hj i hi
      exact back j hj i (by simpa [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hi)
    refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have he := expand_eval C.gates x (.var C.output) (fun g hg => by
        obtain ⟨hop, hl⟩ := fan g hg
        exact ⟨by simpa using hop, hl⟩)
      rw [hx] at he
      exact he.symm
    · exact end_below C.gates n _ hBack (by simpa [Expr.vars] using hout)
    · simpa only [hcard] using hbound
    · intro he
      exact hnodup (by simp [Expr.vars]) (by simpa only [hcard] using he)
    · intro hnot
      apply Expr.monotone_of_noInv
      refine expand_noInv _ _ _ ?_ (by trivial)
      intro g hg
      apply Bool.eq_false_iff.mpr
      intro hz
      have : 0 < C.gates.countP isNot := List.countP_pos_iff.mpr ⟨g, hg, hz⟩
      omega
  · refine ⟨.lit false, ?_, by simp [Expr.vars], by simp [Expr.support, Expr.vars],
      fun _ => by simp [Expr.vars], fun _ => by intro _ _ _; exact le_rfl⟩
    intro x hx
    unfold Circuit.eval
    rw [List.getD_eq_default _ _ (by rw [wires_length, hx]; unfold Circuit.size; omega)]
    rfl

end PEqualNP.Outside.V_meta_123667__k8.Support

namespace PEqualNP.Outside.V_meta_123667__k8.Grid

open PEqualNP.Represents

abbrev Assignment := Fin 10 → Bool
abbrev Supports := Finset (Fin 10)

def rowWire (r : Fin 5) : Fin 10 := Fin.castAdd 5 r

def colWire (c : Fin 5) : Fin 10 := Fin.natAdd 5 c

def table (r c : Fin 5) : Bool := Nat.testBit 9740513 (5 * r.val + c.val)

def sample (r c : Fin 5) (p : Fin 10) : Bool :=
  decide (p = rowWire r ∨ p = colWire c)

set_option maxRecDepth 10000 in
theorem sampleList : ∀ r c : Fin 5, List.ofFn (sample r c) = oneEach r c := by
  decide +kernel

def agrees (S : Supports) (run : Assignment → Bool) : Prop :=
  ∀ x y : Assignment, (∀ p ∈ S, x p = y p) → run x = run y

def fits (run : Assignment → Bool) : Prop :=
  ∀ r c, run (sample r c) = table r c

def rowClass (r : Fin 5) : Nat := min r.val 3

def colClass (c : Fin 5) : Nat := if c.val = 2 then 1 else c.val

set_option maxRecDepth 10000 in
theorem row_class : ∀ r r' : Fin 5,
    (∀ c : Fin 5, table r c = table r' c) → rowClass r = rowClass r' := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem col_class : ∀ c c' : Fin 5,
    (∀ r : Fin 5, table r c = table r c') → colClass c = colClass c' := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem sameRow : ∀ r r' c : Fin 5, ∀ p : Fin 10,
    p ≠ rowWire r → p ≠ rowWire r' → sample r c p = sample r' c p := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem sameCol : ∀ r c c' : Fin 5, ∀ p : Fin 10,
    p ≠ colWire c → p ≠ colWire c' → sample r c p = sample r c' p := by
  decide +kernel

def compatible (S : Supports) : Prop :=
  (∀ r r', rowWire r ∉ S → rowWire r' ∉ S → rowClass r = rowClass r') ∧
  (∀ c c', colWire c ∉ S → colWire c' ∉ S → colClass c = colClass c')

theorem compatibility {S : Supports} {run : Assignment → Bool}
    (h : agrees S run) (v : fits run) : compatible S := by
  constructor
  · intro r r' mr mr'
    apply row_class r r'
    intro c
    have e := h (sample r c) (sample r' c) fun p hp =>
      sameRow r r' c p (fun e => mr (e ▸ hp)) (fun e => mr' (e ▸ hp))
    rw [v r c, v r' c] at e
    exact e
  · intro c c' mc mc'
    apply col_class c c'
    intro r
    have e := h (sample r c) (sample r c') fun p hp =>
      sameCol r c c' p (fun e => mc (e ▸ hp)) (fun e => mc' (e ▸ hp))
    rw [v r c, v r c'] at e
    exact e

def six : Supports := {0, 1, 2, 5, 8, 9}

private theorem row_masks : ∀ T : Finset (Fin 5),
    (∀ r r', r ∉ T → r' ∉ T → rowClass r = rowClass r') →
      3 ≤ T.card ∧ (T.card = 3 → T = {0, 1, 2}) := by
  decide +kernel

private theorem col_masks : ∀ T : Finset (Fin 5),
    (∀ c c', c ∉ T → c' ∉ T → colClass c = colClass c') →
      3 ≤ T.card ∧ (T.card = 3 → T = {0, 3, 4}) := by
  decide +kernel

theorem masks (S : Supports) (h : compatible S) :
    6 ≤ S.card ∧
    (S.card ≤ 7 → (rowWire 1 ∈ S ∧ rowWire 3 ∉ S) ∨ (colWire 3 ∈ S ∧ colWire 1 ∉ S)) ∧
    (S.card = 6 → S = six) := by
  let R : Finset (Fin 5) := Finset.univ.filter fun r => rowWire r ∈ S
  let T : Finset (Fin 5) := Finset.univ.filter fun c => colWire c ∈ S
  have row_mem {r : Fin 5} : r ∈ R ↔ rowWire r ∈ S := by simp [R]
  have col_mem {c : Fin 5} : c ∈ T ↔ colWire c ∈ S := by simp [T]
  have ⟨hr, er⟩ := row_masks R fun r r' a b => h.1 r r' (a ∘ row_mem.mpr) (b ∘ row_mem.mpr)
  have ⟨ht, et⟩ := col_masks T fun c c' a b => h.2 c c' (a ∘ col_mem.mpr) (b ∘ col_mem.mpr)
  let left := R.map (Fin.castAddEmb 5)
  let right := T.map (Fin.natAddEmb 5)
  have eq : left ∪ right = S := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_union.mp hp with hp | hp
      · obtain ⟨r, hr, eq⟩ := Finset.mem_map.mp hp
        exact eq ▸ row_mem.mp hr
      · obtain ⟨c, hc, eq⟩ := Finset.mem_map.mp hp
        exact eq ▸ col_mem.mp hc
    · intro hp
      by_cases hl : p.val < 5
      · let r : Fin 5 := ⟨p.val, hl⟩
        have eq : rowWire r = p := Fin.ext rfl
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨r, row_mem.mpr (eq.symm ▸ hp), eq⟩)
      · let c : Fin 5 := ⟨p.val - 5, by have := p.isLt; omega⟩
        have eq : colWire c = p := Fin.ext (by change 5 + (p.val - 5) = p.val; omega)
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨c, col_mem.mpr (eq.symm ▸ hp), eq⟩)
  have disj : Disjoint left right := by
    apply Finset.disjoint_left.mpr
    intro p hl ht
    obtain ⟨r, _, rl⟩ := Finset.mem_map.mp hl
    obtain ⟨c, _, ct⟩ := Finset.mem_map.mp ht
    have e := congrArg Fin.val (rl.trans ct.symm)
    change r.val = 5 + c.val at e
    have := r.isLt
    omega
  have count : S.card = R.card + T.card := by
    rw [← eq, Finset.card_union_of_disjoint disj]
    simp [left, right]
  refine ⟨by omega, ?_, ?_⟩
  · intro upper
    by_cases r : R.card = 3
    · left
      have eqr := er r
      exact ⟨row_mem.mp (eqr.symm ▸ (by decide : (1 : Fin 5) ∈ ({0, 1, 2} : Finset (Fin 5)))),
        fun a => (by decide : (3 : Fin 5) ∉ ({0, 1, 2} : Finset (Fin 5))) (eqr ▸ row_mem.mpr a)⟩
    · right
      have eqt := et (by omega)
      exact ⟨col_mem.mp (eqt.symm ▸ (by decide : (3 : Fin 5) ∈ ({0, 3, 4} : Finset (Fin 5)))),
        fun a => (by decide : (1 : Fin 5) ∉ ({0, 3, 4} : Finset (Fin 5))) (eqt ▸ col_mem.mpr a)⟩
  · intro size
    have eqr := er (by omega)
    have eqt := et (by omega)
    rw [← eq]
    change (R.map (Fin.castAddEmb 5)) ∪ (T.map (Fin.natAddEmb 5)) = six
    rw [eqr, eqt]
    decide +kernel

def unateAt (run : Assignment → Bool) (p : Fin 10) : Prop :=
  (∀ x, run (Function.update x p false) ≤ run (Function.update x p true)) ∨
  (∀ x, run (Function.update x p true) ≤ run (Function.update x p false))

set_option maxRecDepth 10000 in
theorem rowUpdateZero : ∀ c : Fin 5, ∀ p : Fin 10,
    Function.update (sample 3 c) (rowWire 1) false p = sample 3 c p := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rowUpdateOne : ∀ c : Fin 5, ∀ p : Fin 10, p ≠ rowWire 3 →
    Function.update (sample 3 c) (rowWire 1) true p = sample 1 c p := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem colUpdateZero : ∀ r : Fin 5, ∀ p : Fin 10,
    Function.update (sample r 1) (colWire 3) false p = sample r 1 p := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem colUpdateOne : ∀ r : Fin 5, ∀ p : Fin 10, p ≠ colWire 1 →
    Function.update (sample r 1) (colWire 3) true p = sample r 3 p := by
  decide +kernel

theorem row_not_unate {S : Supports} {run : Assignment → Bool} (h : agrees S run)
    (v : fits run) (omitted : rowWire 3 ∉ S) : ¬ unateAt run (rowWire 1) := by
  have z (c : Fin 5) : run (Function.update (sample 3 c) (rowWire 1) false) = table 3 c :=
    (h _ _ fun p _ => rowUpdateZero c p).trans (v 3 c)
  have u (c : Fin 5) : run (Function.update (sample 3 c) (rowWire 1) true) = table 1 c :=
    (h _ _ fun p hp => rowUpdateOne c p (fun e => omitted (e ▸ hp))).trans (v 1 c)
  rintro (increasing | decreasing)
  · have hh := increasing (sample 3 3)
    rw [z 3, u 3, show table 3 3 = true by decide, show table 1 3 = false by decide] at hh
    exact (show ¬ (true ≤ false) by decide) hh
  · have hh := decreasing (sample 3 1)
    rw [z 1, u 1, show table 3 1 = false by decide, show table 1 1 = true by decide] at hh
    exact (show ¬ (true ≤ false) by decide) hh

theorem col_not_unate {S : Supports} {run : Assignment → Bool} (h : agrees S run)
    (v : fits run) (omitted : colWire 1 ∉ S) : ¬ unateAt run (colWire 3) := by
  have z (r : Fin 5) : run (Function.update (sample r 1) (colWire 3) false) = table r 1 :=
    (h _ _ fun p _ => colUpdateZero r p).trans (v r 1)
  have u (r : Fin 5) : run (Function.update (sample r 1) (colWire 3) true) = table r 3 :=
    (h _ _ fun p hp => colUpdateOne r p (fun e => omitted (e ▸ hp))).trans (v r 3)
  rintro (increasing | decreasing)
  · have hh := increasing (sample 1 1)
    rw [z 1, u 1, show table 1 1 = true by decide, show table 1 3 = false by decide] at hh
    exact (show ¬ (true ≤ false) by decide) hh
  · have hh := decreasing (sample 3 1)
    rw [z 3, u 3, show table 3 1 = false by decide, show table 3 3 = true by decide] at hh
    exact (show ¬ (true ≤ false) by decide) hh

end PEqualNP.Outside.V_meta_123667__k8.Grid

namespace PEqualNP.Outside.V_meta_123667__k8.Mono

def sample (r c : Fin 5) : Fin 10 → Bool :=
  Fin.append (fun i : Fin 5 => decide (i = r)) (fun j : Fin 5 => decide (j = c))

def target (r c : Fin 5) : Bool :=
  Nat.testBit 9740513 (5 * r.val + c.val)

theorem sample_list : ∀ r c : Fin 5,
    List.ofFn (sample r c) = Represents.oneEach r c := by
  intro r c
  exact List.ofFn_fin_append
    (fun i : Fin 5 => decide (i = r)) (fun j : Fin 5 => decide (j = c))

private def probePair (p : Fin 10) : (Fin 5 × Fin 5) × (Fin 5 × Fin 5) :=
  match p.val with
  | 0 => ((0, 0), (2, 0))
  | 1 => ((1, 1), (0, 1))
  | 2 => ((2, 3), (0, 3))
  | 3 => ((3, 0), (2, 0))
  | 4 => ((4, 0), (2, 0))
  | 5 => ((0, 0), (0, 4))
  | 6 => ((1, 1), (1, 4))
  | 7 => ((1, 2), (1, 4))
  | 8 => ((2, 3), (2, 4))
  | _ => ((0, 0), (0, 0))

private theorem probes : ∀ p : Fin 10, p ≠ 9 →
    let u := (probePair p).1
    let v := (probePair p).2
    target u.1 u.2 = true ∧ target v.1 v.2 = false ∧
      ∀ q : Fin 10, q ≠ p → sample u.1 u.2 q ≤ sample v.1 v.2 q := by
  decide +kernel

theorem card_support_of_mono (S : Finset (Fin 10)) (run : (Fin 10 → Bool) → Bool)
    (monoOnS : ∀ x y, (∀ p ∈ S, x p ≤ y p) → run x ≤ run y)
    (fit : ∀ r c, run (sample r c) = target r c) : 9 ≤ S.card := by
  have sub : Finset.univ.erase 9 ⊆ S := by
    intro p hp
    by_contra hmiss
    have p9 : p ≠ 9 := (Finset.mem_erase.mp hp).1
    let u := (probePair p).1
    let v := (probePair p).2
    obtain ⟨ht, hf, ord⟩ := probes p p9
    have le := monoOnS (sample u.1 u.2) (sample v.1 v.2) fun q hq =>
      ord q (fun he => hmiss (he ▸ hq))
    have hleft : run (sample u.1 u.2) = true := (fit _ _).trans ht
    have hright : run (sample v.1 v.2) = false := (fit _ _).trans hf
    rw [hleft, hright] at le
    exact (by decide : ¬ (true : Bool) ≤ false) le
  exact (by decide : 9 ≤ (Finset.univ.erase (9 : Fin 10)).card).trans
    (Finset.card_le_card sub)

end PEqualNP.Outside.V_meta_123667__k8.Mono

namespace PEqualNP.Outside.V_meta_123667__k8.Xor

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev W := BitVec 4

def inputs : List W := [10, 12]

def target : W := 6

def atom (k : Fin 4) (i : Fin 2) : Bool := k.val.testBit i.val

def output (x : Fin 2 → Bool) : Bool := Bool.xor (x 0) (x 1)

def bit (k : Fin 4) (w : W) : Bool := w[k.val]

private theorem inputs_spec : ∀ k : Fin 4, inputs.map (bit k) = List.ofFn (atom k) := by
  decide +kernel

private theorem target_spec : ∀ k : Fin 4, bit k target = output (atom k) := by
  decide +kernel

def Holds (s : Finset W) (w : W) : Prop :=
  w = 0#4 ∨ w = BitVec.allOnes 4 ∨ w ∈ s

inductive Step (s : Finset W) : W → Prop
  | compl {x : W} : x ∈ s → Step s (~~~x)
  | and {x y : W} : x ∈ s → y ∈ s → x ≠ y → Step s (x &&& y)
  | or {x y : W} : x ∈ s → y ∈ s → x ≠ y → Step s (x ||| y)

inductive Search (t : W) : ℕ → Finset W → Prop
  | done {s : Finset W} : t ∈ s → Search t 0 s
  | skip {s : Finset W} {k : ℕ} : Search t k s → Search t (k + 1) s
  | add {s : Finset W} {k : ℕ} {w : W} :
      Step s w → Search t k (insert w s) → Search t (k + 1) s

theorem Search.lift {t : W} {s : Finset W} {k l : ℕ}
    (h : Search t k s) (hle : k ≤ l) : Search t l s := by
  induction hle with
  | refl => exact h
  | step _ ih => exact .skip ih

private theorem Holds.insert {s : Finset W} {x : W} (h : Holds s x) (z : W) :
    Holds (insert z s) x := by
  rcases h with hz | ho | hm
  · exact .inl hz
  · exact .inr (.inl ho)
  · exact .inr (.inr (Finset.mem_insert_of_mem hm))

private theorem read_holds {w : List W} {s : Finset W}
    (h : ∀ u ∈ w, Holds s u) (j : ℕ) : Holds s (w.getD j 0#4) := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : w[j]? with
  | none => exact .inl rfl
  | some u => exact h u (List.mem_of_getElem? hj)

private theorem step_compl {s : Finset W} {x : W} (hx : Holds s x) :
    Holds s (~~~x) ∨ Step s (~~~x) := by
  rcases hx with hx | hx | hx
  · subst x
    exact .inl (.inr (.inl (by decide)))
  · subst x
    exact .inl (.inl (by decide))
  · exact .inr (.compl hx)

private theorem step_and {s : Finset W} {x y : W} (hx : Holds s x) (hy : Holds s y) :
    Holds s (x &&& y) ∨ Step s (x &&& y) := by
  by_cases h : x = y
  · subst y
    exact .inl (by simpa using hx)
  rcases hx with hx0 | hx1 | hxs
  · subst x
    exact .inl (.inl (by simp))
  · subst x
    rw [BitVec.allOnes_and]
    exact .inl hy
  rcases hy with hy0 | hy1 | hys
  · subst y
    exact .inl (.inl (by simp))
  · subst y
    rw [BitVec.and_allOnes]
    exact .inl (.inr (.inr hxs))
  · exact .inr (.and hxs hys h)

private theorem step_or {s : Finset W} {x y : W} (hx : Holds s x) (hy : Holds s y) :
    Holds s (x ||| y) ∨ Step s (x ||| y) := by
  by_cases h : x = y
  · subst y
    exact .inl (by simpa using hx)
  rcases hx with hx0 | hx1 | hxs
  · subst x
    exact .inl (by simpa using hy)
  · subst x
    exact .inl (.inr (.inl BitVec.allOnes_or))
  rcases hy with hy0 | hy1 | hys
  · subst y
    exact .inl (by simpa using (show Holds s x from .inr (.inr hxs)))
  · subst y
    exact .inl (.inr (.inl BitVec.or_allOnes))
  · exact .inr (.or hxs hys h)

private def Legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

private def boolStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def action (w : List W) (g : Gate) : W :=
  let args := g.inputs.map fun i => w.getD i 0#4
  match g.op with
  | .and => args.foldr (· &&& ·) (BitVec.allOnes 4)
  | .or => args.foldr (· ||| ·) 0#4
  | .not => ~~~(args.headD 0#4)
  | _ => 0#4

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 4) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0#4) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp [bit]

private theorem action_spec (w : List W) (g : Gate) (hg : Legal g) (k : Fin 4) :
    boolStep (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hlen
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hlen
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [boolStep, List.map_cons, List.map_nil, read_bit, List.map_append,
      action, GateOp.eval, List.foldr_cons, List.foldr_nil, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, List.headD_nil, List.headD_cons, id_eq, bit,
      BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero,
      BitVec.getElem_allOnes, Bool.and_true, Bool.or_false, Bool.not_false]

private theorem action_step (w : List W) (s : Finset W) (hw : ∀ x ∈ w, Holds s x)
    (g : Gate) (hg : Legal g) : Holds s (action w g) ∨ Step s (action w g) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hlen
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hlen
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [action, List.map_nil, List.map_cons, List.foldr_nil, List.foldr_cons,
      List.headD_nil, List.headD_cons, BitVec.and_allOnes, BitVec.or_zero]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inl (read_holds hw _)
    | exact step_and (read_holds hw _) (read_holds hw _)
    | exact step_or (read_holds hw _) (read_holds hw _)
    | exact step_compl (read_holds hw _)

private theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, Legal g)
    (w : List W) (s : Finset W) (hw : ∀ x ∈ w, Holds s x)
    (he : ∀ k : Fin 4, (gs.foldl boolStep (w.map (bit k))).getD out false = bit k target) :
    Search target gs.length s := by
  induction gs generalizing w s with
  | nil =>
    have hv : w.getD out 0#4 = target := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have hm := hv ▸ read_holds hw out
    rcases hm with hz | ho | hm
    · exact False.elim ((by decide : target ≠ 0#4) hz)
    · exact False.elim ((by decide : target ≠ BitVec.allOnes 4) ho)
    · exact .done hm
  | cons g gs ih =>
    let z := action w g
    have hg' := hg g (by simp)
    have nextEval : ∀ k : Fin 4,
        (gs.foldl boolStep ((w ++ [z]).map (bit k))).getD out false = bit k target := by
      intro k
      simpa only [List.foldl_cons, action_spec w g hg' k] using he k
    have tail : ∀ q : Finset W, (∀ x ∈ w, Holds q x) → Holds q z → Search target gs.length q := by
      intro q hold new
      refine ih (fun t ht => hg t (by simp [ht])) (w ++ [z]) q ?_ nextEval
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hold x hx
      · exact (List.mem_singleton.mp hx) ▸ new
    rcases action_step w s hw g hg' with hkeep | hstep
    · exact .skip (tail s hw hkeep)
    · exact .add hstep (tail (insert z s) (fun x hx => (hw x hx).insert z)
        (.inr (.inr (Finset.mem_insert_self _ _))))

private theorem search_of_circuit (C : Circuit) (hfan : FanInTwo C)
    (hcorrect : ∀ x : Fin 2 → Bool, C.eval (List.ofFn x) = output x) :
    Search target C.size inputs.toFinset := by
  refine compile C.gates C.output (fun g hg => ?_) inputs inputs.toFinset ?_ ?_
  · obtain ⟨hop, hlen⟩ := hfan g hg
    exact ⟨by simpa using hop, hlen⟩
  · intro w hw
    exact .inr (.inr (List.mem_toFinset.mpr hw))
  · intro k
    rw [inputs_spec k, target_spec k]
    exact hcorrect (atom k)

private def choices (s : List W) : List W :=
  s.map (~~~·) ++ s.flatMap (fun a => s.flatMap fun b => [a &&& b, a ||| b])

private def reaches : ℕ → List W → Bool
  | 0, s => s.contains target
  | k + 1, s => reaches k s || (choices s).any (fun v => reaches k (v :: s))

private theorem step_mem_choices {s : List W} {w : W} (h : Step s.toFinset w) :
    w ∈ choices s := by
  cases h with
  | compl hx =>
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_toFinset.mp hx))
  | and hx hy _ =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_toFinset.mp hx,
      List.mem_flatMap.mpr ⟨_, List.mem_toFinset.mp hy, by simp⟩⟩)
  | or hx hy _ =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_toFinset.mp hx,
      List.mem_flatMap.mpr ⟨_, List.mem_toFinset.mp hy, by simp⟩⟩)

private theorem search_reaches {k : ℕ} {s : List W} (h : Search target k s.toFinset) :
    reaches k s = true := by
  induction k generalizing s with
  | zero =>
    cases h with
    | done hm => exact List.contains_iff_mem.mpr (List.mem_toFinset.mp hm)
  | succ k ih =>
    cases h with
    | skip tail =>
      exact Bool.or_eq_true_iff.mpr (Or.inl (ih tail))
    | add step tail =>
      apply Bool.or_eq_true_iff.mpr
      apply Or.inr
      apply List.any_eq_true.mpr
      refine ⟨_, step_mem_choices step, ?_⟩
      apply ih
      simpa using tail

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem refusesThree : reaches 3 inputs = false := by
  decide +kernel

theorem noSmall (h : HasCircuitSize 2 output 3) : False := by
  obtain ⟨C, fit, size, computes⟩ := h
  have has := (search_of_circuit C fit computes).lift size
  have accepted := search_reaches has
  rw [refusesThree] at accepted
  contradiction

end PEqualNP.Outside.V_meta_123667__k8.Xor

namespace PEqualNP.Outside.V_meta_123667__k8.Projection

open PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_123667__k8.Elim

def target (i j : Fin 5) : Bool := Nat.testBit 9740513 (5 * i.val + j.val)

private def bits (n k : ℕ) : Fin n → Bool := fun x => k.testBit x.val

def projSix (i j : Fin 5) : Fin 6 → Bool :=
  ![decide (i = 1), decide (j = 3), decide (j = 4),
    decide (j = 0), decide (i = 2), decide (i = 0)]

private theorem snocBits {n k : ℕ} (h : k.testBit n = false) :
    Fin.snoc (bits n k) false = bits (n + 1) k := by
  funext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · simpa [bits] using h.symm
  · simp [bits]

private theorem eliminateLast (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ x y : Fin n → Bool, f (Fin.snoc x false) ≠ f (Fin.snoc y false))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun x => f (Fin.snoc x false)) s := by
  obtain ⟨t, ht, c, hfan, hsize, heval⟩ := gate_elim_one n f false (s + 1) hdep hnc h
  exact ⟨c, hfan, by omega, heval⟩

theorem projectedSix_lower (f : (Fin 6 → Bool) → Bool)
    (hmatch : ∀ i j, f (projSix i j) = target i j)
    (hf : HasCircuitSize 6 f 7)
    (xorNoSmall : HasCircuitSize 2 (fun x => Bool.xor (x 0) (x 1)) 3 → False) : False := by
  have h0 : f (bits 6 0) = false := by
    rw [show bits 6 0 = projSix 3 1 by decide +kernel, hmatch] <;> decide
  have h1 : f (bits 6 1) = true := by
    rw [show bits 6 1 = projSix 1 1 by decide +kernel, hmatch] <;> decide
  have h2 : f (bits 6 2) = true := by
    rw [show bits 6 2 = projSix 3 3 by decide +kernel, hmatch] <;> decide
  have h3 : f (bits 6 3) = false := by
    rw [show bits 6 3 = projSix 1 3 by decide +kernel, hmatch] <;> decide
  have h5 : f (bits 6 5) = false := by
    rw [show bits 6 5 = projSix 1 4 by decide +kernel, hmatch] <;> decide
  have h8 : f (bits 6 8) = true := by
    rw [show bits 6 8 = projSix 3 0 by decide +kernel, hmatch] <;> decide
  have h24 : f (bits 6 24) = false := by
    rw [show bits 6 24 = projSix 2 0 by decide +kernel, hmatch] <;> decide
  have h34 : f (bits 6 34) = false := by
    rw [show bits 6 34 = projSix 0 3 by decide +kernel, hmatch] <;> decide
  let f5 (x : Fin 5 → Bool) := f (Fin.snoc x false)
  let f4 (x : Fin 4 → Bool) := f5 (Fin.snoc x false)
  let f3 (x : Fin 3 → Bool) := f4 (Fin.snoc x false)
  let f2 (x : Fin 2 → Bool) := f3 (Fin.snoc x false)
  have k5 {k : ℕ} (hk : k.testBit 5 = false) : f5 (bits 5 k) = f (bits 6 k) :=
    congrArg f (snocBits hk)
  have k4 {k : ℕ} (hk4 : k.testBit 4 = false) (hk5 : k.testBit 5 = false) :
      f4 (bits 4 k) = f (bits 6 k) :=
    (congrArg f5 (snocBits hk4)).trans (k5 hk5)
  have k3 {k : ℕ} (hk3 : k.testBit 3 = false) (hk4 : k.testBit 4 = false)
      (hk5 : k.testBit 5 = false) : f3 (bits 3 k) = f (bits 6 k) :=
    (congrArg f4 (snocBits hk3)).trans (k4 hk4 hk5)
  have k2 {k : ℕ} (hk2 : k.testBit 2 = false) (hk3 : k.testBit 3 = false)
      (hk4 : k.testBit 4 = false) (hk5 : k.testBit 5 = false) :
      f2 (bits 2 k) = f (bits 6 k) :=
    (congrArg f3 (snocBits hk2)).trans (k3 hk3 hk4 hk5)
  have hf5 : HasCircuitSize 5 f5 6 := by
    apply eliminateLast 5 f 6 _ _ hf
    · let x := bits 6 2
      refine ⟨x, ?_⟩
      rw [show Function.update x (Fin.last 5) (!x (Fin.last 5)) = bits 6 34 by decide +kernel, h34, show f x = true from h2]
      decide
    · refine ⟨bits 5 0, bits 5 1, ?_⟩
      change f5 (bits 5 0) ≠ f5 (bits 5 1)
      rw [k5 (k := 0) (by decide), k5 (k := 1) (by decide), h0, h1]
      decide
  have hf4 : HasCircuitSize 4 f4 5 := by
    apply eliminateLast 4 f5 5 _ _ hf5
    · let x := bits 5 8
      refine ⟨x, ?_⟩
      rw [show Function.update x (Fin.last 4) (!x (Fin.last 4)) = bits 5 24 by decide +kernel,
        k5 (k := 24) (by decide), h24, show f5 x = true from (k5 (k := 8) (by decide)).trans h8]
      decide
    · refine ⟨bits 4 0, bits 4 1, ?_⟩
      change f4 (bits 4 0) ≠ f4 (bits 4 1)
      rw [k4 (k := 0) (by decide) (by decide), k4 (k := 1) (by decide) (by decide), h0, h1]
      decide
  have hf3 : HasCircuitSize 3 f3 4 := by
    apply eliminateLast 3 f4 4 _ _ hf4
    · let x := bits 4 0
      refine ⟨x, ?_⟩
      rw [show Function.update x (Fin.last 3) (!x (Fin.last 3)) = bits 4 8 by decide +kernel,
        k4 (k := 8) (by decide) (by decide), h8, show f4 x = false from (k4 (k := 0) (by decide) (by decide)).trans h0]
      decide
    · refine ⟨bits 3 0, bits 3 1, ?_⟩
      change f3 (bits 3 0) ≠ f3 (bits 3 1)
      rw [k3 (k := 0) (by decide) (by decide) (by decide), k3 (k := 1) (by decide) (by decide) (by decide), h0, h1]
      decide
  have hf2 : HasCircuitSize 2 f2 3 := by
    apply eliminateLast 2 f3 3 _ _ hf3
    · let x := bits 3 1
      refine ⟨x, ?_⟩
      rw [show Function.update x (Fin.last 2) (!x (Fin.last 2)) = bits 3 5 by decide +kernel,
        k3 (k := 5) (by decide) (by decide) (by decide), h5,
        show f3 x = true from (k3 (k := 1) (by decide) (by decide) (by decide)).trans h1]
      decide
    · refine ⟨bits 2 0, bits 2 1, ?_⟩
      change f2 (bits 2 0) ≠ f2 (bits 2 1)
      rw [k2 (by decide) (by decide) (by decide) (by decide),
        k2 (by decide) (by decide) (by decide) (by decide), h0, h1]
      decide
  have xorEq : f2 = fun x => Bool.xor (x 0) (x 1) := by
    funext x
    have four : ∀ x : Fin 2 → Bool, ∃ v : Fin 4, x = bits 2 v.val := by decide +kernel
    obtain ⟨v, rfl⟩ := four x
    fin_cases v
    · rw [k2 (k := 0) (by decide) (by decide) (by decide) (by decide), h0] <;> decide
    · rw [k2 (k := 1) (by decide) (by decide) (by decide) (by decide), h1] <;> decide
    · rw [k2 (k := 2) (by decide) (by decide) (by decide) (by decide), h2] <;> decide
    · rw [k2 (k := 3) (by decide) (by decide) (by decide) (by decide), h3] <;> decide
  rw [xorEq] at hf2
  exact xorNoSmall hf2

end PEqualNP.Outside.V_meta_123667__k8.Projection

namespace PEqualNP.Outside.V_meta_123667__k8.Upper

open CircuitLowerBounds

private def witness8 : Circuit :=
  ⟨[⟨.or, [5, 1]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [13, 2]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [11, 16]⟩], 17⟩

theorem upper8 : ∃ C : Circuit,
    MetaComplexity.FanInTwo C ∧ MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 8 ∧
    Represents.Represents (fun (i : Fin 5) (j : Fin 5) =>
      Nat.testBit 9740513 (5 * i.val + j.val)) C := by
  refine ⟨witness8, ?_, ?_, ?_, ?_⟩
  · simp [MetaComplexity.FanInTwo, witness8]
  · decide +kernel
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_123667__k8.Upper

namespace PEqualNP.Outside.V_meta_123667__k8

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Outside.V_meta_123667__k8.Support

private def extend (x : Grid.Assignment) (k : ℕ) : Bool :=
  if h : k < 10 then x ⟨k, h⟩ else false

private theorem extend_eq_getD (x : Grid.Assignment) :
    extend x = fun k => (List.ofFn x).getD k false := by
  funext k
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases hk : k < 10 <;> simp [extend, hk]

private theorem updates_agree (x : Grid.Assignment) (p : Fin 10) :
    ∀ k ≠ p.val, extend (Function.update x p false) k = extend (Function.update x p true) k := by
  intro k different
  by_cases hk : k < 10
  · have hp : (⟨k, hk⟩ : Fin 10) ≠ p := fun eq => different (congrArg Fin.val eq)
    simp [extend, hk, hp]
  · simp [extend, hk]

private theorem updates_order (x : Grid.Assignment) (p : Fin 10) :
    extend (Function.update x p false) p.val ≤ extend (Function.update x p true) p.val := by
  simp [extend, p.isLt]

private def projectWire (p : Fin 10) : Fin 6 :=
  match p.val with
  | 0 => 5
  | 2 => 4
  | 5 => 3
  | 8 => 1
  | 9 => 2
  | _ => 0

private theorem project_agrees : ∀ (r c : Fin 5) (p : Fin 10), p ∈ Grid.six →
    PEqualNP.Outside.V_meta_123667__k8.Projection.projSix r c (projectWire p) = Grid.sample r c p := by
  decide +kernel

private theorem mono_sample : ∀ (r c : Fin 5) (p : Fin 10),
    PEqualNP.Outside.V_meta_123667__k8.Mono.sample r c p = Grid.sample r c p := by
  decide +kernel

private theorem lower8 (C : Circuit) (fan : FanInTwo C) (back : ReadsBack 10 C)
    (rep : PEqualNP.Represents.Represents Grid.table C) : 8 ≤ C.size := by
  by_contra! small
  have len : C.gates.length ≤ 7 := by
    change C.gates.length < 8 at small
    omega
  obtain ⟨f, eval, vars, cardBound, nodup, mono⟩ := circuit_expr 10 C fan back
  let S : Grid.Supports := Finset.univ.filter fun p => p.val ∈ f.support
  let run (x : Grid.Assignment) := C.eval (List.ofFn x)
  have semantics (x : Grid.Assignment) : f.eval (extend x) = run x := by
    rw [extend_eq_getD]
    exact eval _ List.length_ofFn
  have image : S.map (Fin.valEmbedding (n := 10)) = f.support := by
    ext k
    constructor
    · intro hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hk
      exact (Finset.mem_filter.mp hp).2
    · intro hk
      have hlt := vars k (Expr.mem_support.mp hk)
      exact Finset.mem_map.mpr ⟨⟨k, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  have card : S.card = f.support.card := by rw [← image, Finset.card_map]
  have agree : Grid.agrees S run := by
    intro x y eq
    rw [← semantics x, ← semantics y]
    apply Expr.eval_congr
    intro k hk
    have hlt := vars k hk
    simpa [extend, hlt] using eq ⟨k, hlt⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Expr.mem_support.mpr hk⟩)
  have fit : Grid.fits run := by
    intro r c
    change C.eval (List.ofFn (Grid.sample r c)) = Grid.table r c
    rw [Grid.sampleList]
    exact rep r c
  have count := gates_split C.gates
  obtain ⟨minSupport, omitted, onlySix⟩ := Grid.masks S (Grid.compatibility agree fit)
  by_cases nots : C.gates.countP isNot = 0
  · have ordered : ∀ x y : Grid.Assignment, (∀ p ∈ S, x p ≤ y p) → run x ≤ run y := by
      intro x y xy
      let z : Grid.Assignment := fun p => if p ∈ S then x p else y p
      have zx := agree z x (fun p hp => by simp [z, hp])
      rw [← zx, ← semantics z, ← semantics y]
      apply mono nots
      intro k
      by_cases hk : k < 10
      · by_cases hs : (⟨k, hk⟩ : Fin 10) ∈ S
        · simpa [extend, hk, z, hs] using xy ⟨k, hk⟩ hs
        · simp [extend, hk, z, hs]
      · simp [extend, hk]
    have fitMono : ∀ r c : Fin 5, run (PEqualNP.Outside.V_meta_123667__k8.Mono.sample r c) =
        PEqualNP.Outside.V_meta_123667__k8.Mono.target r c := by
      intro r c
      have eq : PEqualNP.Outside.V_meta_123667__k8.Mono.sample r c = Grid.sample r c :=
        funext (mono_sample r c)
      exact (congrArg run eq).trans (fit r c)
    have nine := PEqualNP.Outside.V_meta_123667__k8.Mono.card_support_of_mono S run ordered fitMono
    omega
  · have atMostSeven : S.card ≤ 7 := by omega
    by_cases six : S.card = 6
    · have supports := onlySix six
      have legal : HasCircuitSize 10 run 7 :=
        ⟨C, fan, len, fun _ => rfl⟩
      have lowered := Elim.relabel_size projectWire run 7 legal
      apply PEqualNP.Outside.V_meta_123667__k8.Projection.projectedSix_lower _ _ lowered Xor.noSmall
      intro r c
      change run (PEqualNP.Outside.V_meta_123667__k8.Projection.projSix r c ∘ projectWire) = Grid.table r c
      refine (agree _ _ ?_).trans (fit r c)
      intro p hp
      exact project_agrees r c p (supports ▸ hp)
    · have saturated : f.support.card = 1 + binaryBudget C.gates := by omega
      have readOnce := nodup saturated
      have unate (p : Fin 10) : Grid.unateAt run p := by
        rcases f.read_once_unate readOnce p.val with inc | dec
        · left
          intro x
          rw [← semantics, ← semantics]
          exact inc _ _ (updates_agree x p) (updates_order x p)
        · right
          intro x
          rw [← semantics, ← semantics]
          exact dec _ _ (updates_agree x p) (updates_order x p)
      rcases omitted atMostSeven with row | col
      · exact Grid.row_not_unate agree fit row.2 (unate _)
      · exact Grid.col_not_unate agree fit col.2 (unate _)

end PEqualNP.Outside.V_meta_123667__k8

theorem PEqualNP.Outside.V_meta_123667__k8 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9740513 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9740513 (5 * i.val + j.val)) C →
  8 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_123667__k8.Upper.upper8, PEqualNP.Outside.V_meta_123667__k8.lower8⟩
