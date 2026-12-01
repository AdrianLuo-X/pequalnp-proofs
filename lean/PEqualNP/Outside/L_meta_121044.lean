import PEqualNP.Defs
import Mathlib.Data.Fintype.Pi

namespace PEqualNP.Outside.L_meta_121044_aux.LeafK4

def zeroGate (k : Fin 4) (a b : Bool) : Bool :=
  match k.val with
  | 0 => a && b
  | 1 => a || b
  | 2 => a && !b
  | _ => !a && b

theorem zeroGate_canalizes :
    ∀ k : Fin 4,
      (∃ b c : Bool, ∀ a : Bool, zeroGate k a b = c) ∧
      (∃ a c : Bool, ∀ b : Bool, zeroGate k a b = c) := by
  decide

def singleInput {n : Nat} (i : Fin n) : Fin n → Bool :=
  fun j => decide (j = i)

def pairInput {n : Nat} (i j : Fin n) : Fin n → Bool :=
  fun k => decide (k = i ∨ k = j)

section Generic
variable {α : Type} {β : Type}

def UC (G : Fin 4 → α → α → α) (A : Fin 4 → Prop) : ℕ → (α → Prop) → α → Prop
  | 0, S, f => S f
  | t + 1, S, f => UC G A t S f ∨
      ∃ k a b, A k ∧ S a ∧ S b ∧ UC G A t (fun w => w = G k a b ∨ S w) f

theorem UC_monoS (G : Fin 4 → α → α → α) (A : Fin 4 → Prop) :
    ∀ (t : ℕ) (S S' : α → Prop) (f : α), (∀ w, S w → S' w) → UC G A t S f → UC G A t S' f
  | 0, _, _, f, h, hu => h f hu
  | t + 1, S, S', f, h, hu => by
    rcases hu with hu | ⟨k, a, b, hk, ha, hb, hu⟩
    · exact Or.inl (UC_monoS G A t S S' f h hu)
    · exact Or.inr ⟨k, a, b, hk, h a ha, h b hb,
        UC_monoS G A t _ _ f (fun w hw => hw.imp id (h w)) hu⟩

theorem UC_le {G : Fin 4 → α → α → α} {A : Fin 4 → Prop} {t t' : ℕ} {S : α → Prop} {f : α}
    (h : t ≤ t') (hu : UC G A t S f) : UC G A t' S f := by
  induction h with
  | refl => exact hu
  | step _ ih => exact Or.inl ih

theorem UC_gate {G : Fin 4 → α → α → α} {A : Fin 4 → Prop} {t : ℕ} {S : α → Prop} {f : α}
    (k : Fin 4) (a b : α) (hk : A k) (ha : S a) (hb : S b)
    (hu : UC G A t (fun w => w = G k a b ∨ S w) f) : UC G A (t + 1) S f :=
  Or.inr ⟨k, a, b, hk, ha, hb, hu⟩

theorem UC_map {G : Fin 4 → α → α → α} {G' : Fin 4 → β → β → β} {A : Fin 4 → Prop} (e : α → β)
    (he : ∀ k a b, e (G k a b) = G' k (e a) (e b)) :
    ∀ (t : ℕ) (S : α → Prop) (S' : β → Prop) (f : α), (∀ w, S w → S' (e w)) →
      UC G A t S f → UC G' A t S' (e f)
  | 0, _, _, f, h, hu => h f hu
  | t + 1, S, S', f, h, hu => by
    rcases hu with hu | ⟨k, a, b, hk, ha, hb, hu⟩
    · exact Or.inl (UC_map e he t S S' f h hu)
    · refine Or.inr ⟨k, e a, e b, hk, h a ha, h b hb, UC_map e he t _ _ f ?_ hu⟩
      intro w hw
      rcases hw with rfl | hw
      · exact Or.inl (he k a b)
      · exact Or.inr (h w hw)

def TR (G : Fin 4 → α → α → α) (C : Fin 4 → α → α → Prop) (ys : List α) (t : ℕ)
    (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 ys →
    (∀ s xs zs, List.Perm xs zs → P s xs → P s zs) →
    (∀ s a b r (k : Fin 4) (u : ℕ), C k a b →
      P s (List.replicate (u + 1) (G k a b) ++ r) → P (s + 1) (a :: b :: r)) →
    P t ws

section Run
variable {G : Fin 4 → α → α → α} {C : Fin 4 → α → α → Prop} {ys : List α}

theorem TR.done : TR G C ys 0 ys := fun _ d _ _ => d

theorem TR.perm {s : ℕ} {xs zs : List α} (p : List.Perm xs zs) (h : TR G C ys s xs) :
    TR G C ys s zs := fun P d q st => q s xs zs p (h P d q st)

theorem TR.step {s : ℕ} {a b : α} {r : List α} (k : Fin 4) (u : ℕ) (hc : C k a b)
    (h : TR G C ys s (List.replicate (u + 1) (G k a b) ++ r)) :
    TR G C ys (s + 1) (a :: b :: r) := fun P d q st => st s a b r k u hc (h P d q st)

theorem TR.ind {P : ℕ → List α → Prop} {t : ℕ} {ws : List α} (h : TR G C ys t ws)
    (d : P 0 ys)
    (p : ∀ s xs zs, List.Perm xs zs → TR G C ys s xs → P s xs → P s zs)
    (st : ∀ s a b r (k : Fin 4) (u : ℕ), C k a b →
      TR G C ys s (List.replicate (u + 1) (G k a b) ++ r) →
      P s (List.replicate (u + 1) (G k a b) ++ r) → P (s + 1) (a :: b :: r)) : P t ws :=
  (h (fun s xs => TR G C ys s xs ∧ P s xs) ⟨TR.done, d⟩
    (fun s xs zs hp hx => ⟨TR.perm hp hx.1, p s xs zs hp hx.1 hx.2⟩)
    (fun s a b r k u hc hx => ⟨TR.step k u hc hx.1, st s a b r k u hc hx.1 hx.2⟩)).2

theorem TR.inv {t : ℕ} {ws : List α} (h : TR G C ys t ws) :
    (t = 0 → List.Perm ws ys) ∧
    (∀ s, t = s + 1 → ∃ (k : Fin 4) (u : ℕ) (a b : α) (r : List α), C k a b ∧
      List.Perm ws (a :: b :: r) ∧ TR G C ys s (List.replicate (u + 1) (G k a b) ++ r)) := by
  refine TR.ind (P := fun t ws => (t = 0 → List.Perm ws ys) ∧
    (∀ s, t = s + 1 → ∃ (k : Fin 4) (u : ℕ) (a b : α) (r : List α), C k a b ∧
      List.Perm ws (a :: b :: r) ∧ TR G C ys s (List.replicate (u + 1) (G k a b) ++ r))) h
    ⟨fun _ => List.Perm.refl _, fun s hs => by omega⟩ ?_ ?_
  · intro s xs zs hp _ ih
    refine ⟨fun h0 => hp.symm.trans (ih.1 h0), fun s' hs => ?_⟩
    obtain ⟨k, u, a, b, r, hc, hq, hr⟩ := ih.2 s' hs
    exact ⟨k, u, a, b, r, hc, hp.symm.trans hq, hr⟩
  · intro s a b r k u hc hr _
    refine ⟨fun h0 => by omega, fun s' hs => ?_⟩
    have : s = s' := by omega
    subst this
    exact ⟨k, u, a, b, r, hc, List.Perm.refl _, hr⟩

theorem TR.len {t : ℕ} {ws : List α} (h : TR G C ys t ws) : ws.length ≤ t + ys.length := by
  refine TR.ind (P := fun t ws => ws.length ≤ t + ys.length) h (by simp) ?_ ?_
  · intro s xs zs hp _ ih
    rw [← hp.length_eq]; exact ih
  · intro s a b r k u _ _ ih
    simp only [List.length_append, List.length_replicate, List.length_cons] at ih ⊢
    omega

theorem TR.monoC {C' : Fin 4 → α → α → Prop} (hC : ∀ k a b, C k a b → C' k a b) {t : ℕ}
    {ws : List α} (h : TR G C ys t ws) : TR G C' ys t ws :=
  TR.ind (P := fun t ws => TR G C' ys t ws) h TR.done (fun _ _ _ hp _ ih => TR.perm hp ih)
    (fun _ _ _ _ k u hc _ ih => TR.step k u (hC _ _ _ hc) ih)

end Run

def strictC (G : Fin 4 → α → α → α) (z : α) (A : Fin 4 → Prop) (I : α → Prop) :
    Fin 4 → α → α → Prop :=
  fun k a b => A k ∧ I a ∧ I b ∧ a ≠ b ∧ G k a b ≠ a ∧ G k a b ≠ b ∧ G k a b ≠ z

theorem normalize [DecidableEq α] (G : Fin 4 → α → α → α) (z : α) (A : Fin 4 → Prop)
    (I : α → Prop) (hI : ∀ k a b, I a → I b → I (G k a b))
    (hz1 : ∀ k b, G k z b = z ∨ G k z b = b) (hz2 : ∀ k a, G k a z = z ∨ G k a z = a)
    (hd : ∀ k a, G k a a = z ∨ G k a a = a) :
    ∀ (t : ℕ) (S : α → Prop) (f : α), (∀ w, S w → I w) → f ≠ z → UC G A t S f →
      ∃ t', t' ≤ t ∧ ∃ ws : List α, (∀ w ∈ ws, S w ∧ w ≠ z) ∧
        TR G (strictC G z A I) [f] t' ws
  | 0, S, f, _, hf, hu => ⟨0, le_rfl, [f], by simpa using ⟨hu, hf⟩, TR.done⟩
  | t + 1, S, f, hS, hf, hu => by
    rcases hu with hu | ⟨k, a, b, hk, ha, hb, hu⟩
    · obtain ⟨t', ht, ws, hws, hr⟩ := normalize G z A I hI hz1 hz2 hd t S f hS hf hu
      exact ⟨t', by omega, ws, hws, hr⟩
    · obtain ⟨t', ht, ws, hws, hr⟩ := normalize G z A I hI hz1 hz2 hd t _ f (by
        rintro w (rfl | hw)
        · exact hI k a b (hS a ha) (hS b hb)
        · exact hS w hw) hf hu
      by_cases hg : S (G k a b)
      · refine ⟨t', by omega, ws, fun w hw => ⟨?_, (hws w hw).2⟩, hr⟩
        rcases (hws w hw).1 with rfl | h
        · exact hg
        · exact h
      by_cases hc : G k a b ∈ ws
      · have hgz : G k a b ≠ z := (hws _ hc).2
        have hga : G k a b ≠ a := fun h => hg (by rw [h]; exact ha)
        have hgb : G k a b ≠ b := fun h => hg (by rw [h]; exact hb)
        have hab : a ≠ b := by
          rintro rfl
          rcases hd k a with h | h
          · exact hgz h
          · exact hga h
        have haz : a ≠ z := by
          rintro rfl
          rcases hz1 k b with h | h
          · exact hgz h
          · exact hgb h
        have hbz : b ≠ z := by
          rintro rfl
          rcases hz2 k a with h | h
          · exact hgz h
          · exact hga h
        obtain ⟨u, hu1⟩ : ∃ u, List.count (G k a b) ws = u + 1 :=
          ⟨List.count (G k a b) ws - 1, by have := List.count_pos_iff.2 hc; omega⟩
        have hperm : ws.Perm (List.replicate (u + 1) (G k a b) ++ ws.filter (· ≠ G k a b)) := by
          rw [← hu1, ← List.filter_eq]
          have := List.filter_append_perm (fun x => decide (x = G k a b)) ws
          refine this.symm.trans ?_
          simp
        refine ⟨t' + 1, by omega, a :: b :: ws.filter (· ≠ G k a b), ?_,
          TR.step k u ⟨hk, hS a ha, hS b hb, hab, hga, hgb, hgz⟩ (TR.perm hperm hr)⟩
        intro w hw
        simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at hw
        rcases hw with rfl | rfl | ⟨hw, hne⟩
        · exact ⟨ha, haz⟩
        · exact ⟨hb, hbz⟩
        · rcases (hws w hw).1 with h | h
          · exact absurd h hne
          · exact ⟨h, (hws w hw).2⟩
      · refine ⟨t', by omega, ws, fun w hw => ⟨?_, (hws w hw).2⟩, hr⟩
        rcases (hws w hw).1 with rfl | h
        · exact absurd hw hc
        · exact h

theorem TR.map {G : Fin 4 → α → α → α} {G' : Fin 4 → β → β → β} {C : Fin 4 → α → α → Prop}
    {C' : Fin 4 → β → β → Prop} (e : α → β) (he : ∀ k a b, e (G k a b) = G' k (e a) (e b))
    (hC : ∀ k a b, C k a b → C' k (e a) (e b)) {ys : List α} {t : ℕ} {ws : List α}
    (h : TR G C ys t ws) : TR G' C' (ys.map e) t (ws.map e) := by
  refine TR.ind (P := fun t ws => TR G' C' (ys.map e) t (ws.map e)) h TR.done
    (fun _ _ _ hp _ ih => TR.perm (hp.map e) ih) ?_
  intro s a b r k u hc _ ih
  rw [List.map_append, List.map_replicate, he] at ih
  exact TR.step k u (hC _ _ _ hc) ih

theorem TR.rel {G : Fin 4 → α → α → α} {A : Fin 4 → Prop} (R : α → α → Prop)
    (hR : ∀ k a a' b b', R a a' → R b b' → R (G k a b) (G k a' b')) {ys : List α} {t : ℕ}
    {ws : List α} (h : TR G (fun k _ _ => A k) ys t ws) :
    ∀ ws', List.Forall₂ R ws ws' →
      ∃ ys', List.Forall₂ R ys ys' ∧ TR G (fun k _ _ => A k) ys' t ws' := by
  refine TR.ind (P := fun t ws => ∀ ws', List.Forall₂ R ws ws' →
      ∃ ys', List.Forall₂ R ys ys' ∧ TR G (fun k _ _ => A k) ys' t ws') h
    (fun ws' hw => ⟨ws', hw, TR.done⟩) ?_ ?_
  · intro s xs zs hp _ ih zs' hz
    obtain ⟨xs', hx, hp'⟩ := List.perm_comp_forall₂ hp hz
    obtain ⟨ys', hy, hr⟩ := ih xs' hx
    exact ⟨ys', hy, TR.perm hp' hr⟩
  · intro s a b r k u hc _ ih ws' hw
    obtain ⟨a', t1, ha, ht1, rfl⟩ := List.forall₂_cons_left_iff.1 hw
    obtain ⟨b', r', hb, hr', rfl⟩ := List.forall₂_cons_left_iff.1 ht1
    have h1 : List.Forall₂ R (List.replicate (u + 1) (G k a b) ++ r)
        (List.replicate (u + 1) (G k a' b') ++ r') := by
      refine List.rel_append ?_ hr'
      generalize u + 1 = n
      induction n with
      | zero => exact List.Forall₂.nil
      | succ n ih => exact List.Forall₂.cons (hR k a a' b b' ha hb) ih
    obtain ⟨ys', hy, hrun⟩ := ih _ h1
    exact ⟨ys', hy, TR.step k u hc hrun⟩

end Generic

abbrev BF := (Fin 4 → Bool) → Bool

def gF (k : Fin 4) (a b : BF) : BF := fun x => zeroGate k (a x) (b x)

def var (i : Fin 4) : BF := fun x => x i

def gM (k a b : ℕ) : ℕ :=
  match k with
  | 0 => a &&& b
  | 1 => a ||| b
  | 2 => a ^^^ (a &&& b)
  | _ => b ^^^ (a &&& b)

def gN (k : Fin 4) (a b : ℕ) : ℕ := gM k.val a b

theorem gN_testBit (k : Fin 4) (a b i : ℕ) :
    (gN k a b).testBit i = zeroGate k (a.testBit i) (b.testBit i) := by
  fin_cases k <;>
    simp [gN, gM, zeroGate, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
    cases a.testBit i <;> cases b.testBit i <;> rfl

theorem gN_zero_left (k : Fin 4) (b : ℕ) : gN k 0 b = 0 ∨ gN k 0 b = b := by
  fin_cases k <;> simp [gN, gM]

theorem gN_zero_right (k : Fin 4) (a : ℕ) : gN k a 0 = 0 ∨ gN k a 0 = a := by
  fin_cases k <;> simp [gN, gM]

theorem gN_self (k : Fin 4) (a : ℕ) : gN k a a = 0 ∨ gN k a a = a := by
  fin_cases k <;> simp [gN, gM]

theorem gN_lt (k : Fin 4) (a b : ℕ) (ha : a < 1024) (hb : b < 1024) : gN k a b < 1024 := by
  apply Nat.lt_pow_two_of_testBit (n := 10)
  intro i hi
  have hp : (1024 : ℕ) ≤ 2 ^ i :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (show 0 < 2 by norm_num) hi)
  rw [gN_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hp),
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hp)]
  fin_cases k <;> rfl

def enc {ρ : Type} (w : ρ → Bool) : List ρ → ℕ
  | [] => 0
  | p :: t => Nat.bit (w p) (enc w t)

theorem enc_testBit {ρ : Type} (w : ρ → Bool) : ∀ (l : List ρ) (j : ℕ),
    (enc w l).testBit j = (l.map w).getD j false
  | [], j => by simp [enc]
  | p :: t, 0 => by simp [enc]
  | p :: t, j + 1 => by simp [enc, Nat.testBit_bit_succ, enc_testBit w t j]

theorem enc_gate {ρ : Type} (k : Fin 4) (a b : ρ → Bool) (l : List ρ) :
    enc (fun r => zeroGate k (a r) (b r)) l = gN k (enc a l) (enc b l) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [gN_testBit, enc_testBit, enc_testBit, enc_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    fin_cases k <;> rfl

theorem enc_gF (k : Fin 4) (a b : BF) (l : List (Fin 4 → Bool)) :
    enc (gF k a b) l = gN k (enc a l) (enc b l) := enc_gate k a b l

theorem enc_lt {ρ : Type} (w : ρ → Bool) (l : List ρ) : enc w l < 2 ^ l.length := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [enc_testBit, List.getD_eq_default _ _ (by simp; omega)]

theorem TRN_det {C : Fin 4 → ℕ → ℕ → Prop} {y : ℕ} {s : ℕ} {ws : List ℕ}
    (h : TR gN C [y] s ws) (i j : ℕ) :
    (∀ t ∈ ws, t.testBit i = t.testBit j) → y.testBit i = y.testBit j := by
  refine TR.ind (P := fun _ ws => (∀ t ∈ ws, t.testBit i = t.testBit j) →
    y.testBit i = y.testBit j) h (fun h => h y (by simp)) ?_ ?_
  · intro s xs zs hp _ ih hz
    exact ih fun t ht => hz t (hp.mem_iff.1 ht)
  · intro s a b r k u _ _ ih hz
    apply ih
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · rw [List.eq_of_mem_replicate ht, gN_testBit, gN_testBit, hz a (by simp), hz b (by simp)]
    · exact hz t (by simp [ht])

theorem TRN_zp {C : Fin 4 → ℕ → ℕ → Prop} {y : ℕ} {s : ℕ} {ws : List ℕ}
    (h : TR gN C [y] s ws) (i : ℕ) :
    (∀ t ∈ ws, t.testBit i = false) → y.testBit i = false := by
  refine TR.ind (P := fun _ ws => (∀ t ∈ ws, t.testBit i = false) →
    y.testBit i = false) h (fun h => h y (by simp)) ?_ ?_
  · intro s xs zs hp _ ih hz
    exact ih fun t ht => hz t (hp.mem_iff.1 ht)
  · intro s a b r k u _ _ ih hz
    apply ih
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · rw [List.eq_of_mem_replicate ht, gN_testBit, hz a (by simp), hz b (by simp)]
      fin_cases k <;> rfl
    · exact hz t (by simp [ht])

def sg (p t : ℕ) : ℕ := if t.testBit p then t ^^^ 1023 else t

def covB (f : ℕ → ℕ) (ws : List ℕ) : Bool :=
  ws.foldl (fun acc t => acc ||| f t) 0 &&& 1008 == 1008

def cov (ws : List ℕ) : Bool :=
  covB id ws && covB (sg 0) ws && covB (sg 1) ws && covB (sg 2) ws && covB (sg 3) ws

theorem fold_bit (f : ℕ → ℕ) (i : ℕ) : ∀ (ws : List ℕ) (a : ℕ),
    (ws.foldl (fun acc t => acc ||| f t) a).testBit i =
      (a.testBit i || ws.any fun t => (f t).testBit i)
  | [], a => by simp
  | t :: ws, a => by
    rw [List.foldl_cons, fold_bit f i ws, Nat.testBit_or, List.any_cons, Bool.or_assoc]

theorem covB_iff (f : ℕ → ℕ) (ws : List ℕ) :
    covB f ws = true ↔
      ∀ i, (1008 : ℕ).testBit i = true → ∃ t ∈ ws, (f t).testBit i = true := by
  unfold covB
  rw [beq_iff_eq]
  constructor
  · intro h i hi
    have h1 := congrArg (fun n => n.testBit i) h
    simp only [Nat.testBit_and, hi, Bool.and_true, fold_bit, Nat.zero_testBit, Bool.false_or,
      List.any_eq_true] at h1
    exact h1
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : (1008 : ℕ).testBit i
    · simp
    · rw [Bool.and_true, fold_bit, Nat.zero_testBit, Bool.false_or, List.any_eq_true]
      exact h i hi

theorem sg_bit (p t i : ℕ) (hi : (1008 : ℕ).testBit i = true) :
    (sg p t).testBit i = (t.testBit i != t.testBit p) := by
  have h1023 : (1023 : ℕ).testBit i = true := by
    have hlt : i < 10 := by
      by_contra hc
      have h2 : (1008 : ℕ) < 2 ^ i :=
        lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc))
      rw [Nat.testBit_lt_two_pow h2] at hi
      exact Bool.noConfusion hi
    interval_cases i <;> rfl
  have e : (sg p t).testBit i =
      if t.testBit p = true then (t.testBit i ^^ true) else t.testBit i := by
    unfold sg
    split_ifs with h
    · rw [Nat.testBit_xor, h1023]
    · rfl
  rw [e]
  cases t.testBit i <;> cases t.testBit p <;> rfl

theorem TRN_cov {C : Fin 4 → ℕ → ℕ → Prop} {s : ℕ} {ws : List ℕ}
    (h : TR gN C [1008] s ws) : cov ws = true := by
  have hd := TRN_det h
  have hz := TRN_zp h
  have k1 : ∀ i, (1008 : ℕ).testBit i = true → ∃ t ∈ ws, (id t).testBit i = true := by
    intro i hi
    by_contra hc
    have h1 : ∀ t ∈ ws, t.testBit i = false := by
      intro t ht
      by_contra h2
      exact hc ⟨t, ht, by simpa using h2⟩
    rw [hz i h1] at hi
    exact Bool.noConfusion hi
  have k2 : ∀ p, (1008 : ℕ).testBit p = false → ∀ i, (1008 : ℕ).testBit i = true →
      ∃ t ∈ ws, (sg p t).testBit i = true := by
    intro p hp i hi
    by_contra hc
    have h1 : ∀ t ∈ ws, t.testBit i = t.testBit p := by
      intro t ht
      by_contra h2
      refine hc ⟨t, ht, ?_⟩
      rw [sg_bit p t i hi]
      simpa using h2
    rw [hd i p h1, hp] at hi
    exact Bool.noConfusion hi
  simp only [cov, Bool.and_eq_true, covB_iff]
  exact ⟨⟨⟨⟨k1, k2 0 (by decide)⟩, k2 1 (by decide)⟩, k2 2 (by decide)⟩, k2 3 (by decide)⟩

def tryG (g a b : ℕ) (f : ℕ → Bool) : Bool :=
  match g with
  | 0 => false
  | g' + 1 => g' + 1 != a && g' + 1 != b && f (g' + 1)

theorem tryG_iff (g a b : ℕ) (f : ℕ → Bool) :
    tryG g a b f = true ↔ g ≠ 0 ∧ g ≠ a ∧ g ≠ b ∧ f g = true := by
  cases g <;> simp [tryG, and_assoc]

def search : ℕ → List ℕ → Bool
  | 0, ws => decide (ws = [1008])
  | s + 1, ws =>
    decide (ws.length ≤ s + 2) && cov ws &&
      ws.dedup.any fun a => ws.dedup.any fun b => decide (a < b) &&
        [0, 1, 2, 3].any fun k =>
          tryG (gM k a b) a b fun g =>
            (List.range (s + 3 - ws.length)).any fun u =>
              search s (List.replicate (u + 1) g ++ (ws.erase a).erase b)

theorem search_succ (s : ℕ) (ws : List ℕ) :
    search (s + 1) ws = true ↔ ws.length ≤ s + 2 ∧ cov ws = true ∧
      ∃ a ∈ ws, ∃ b ∈ ws, a < b ∧ ∃ k, k < 4 ∧ gM k a b ≠ 0 ∧ gM k a b ≠ a ∧ gM k a b ≠ b ∧
        ∃ u, u < s + 3 - ws.length ∧
          search s (List.replicate (u + 1) (gM k a b) ++ (ws.erase a).erase b) = true := by
  simp only [search, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_dedup,
    tryG_iff, List.mem_range, and_assoc]
  constructor
  · rintro ⟨h1, h2, a, ha, b, hb, hab, k, hk, h3⟩
    refine ⟨h1, h2, a, ha, b, hb, hab, k, ?_, h3⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  · rintro ⟨h1, h2, a, ha, b, hb, hab, k, hk, h3⟩
    refine ⟨h1, h2, a, ha, b, hb, hab, k, ?_, h3⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

theorem cov_perm {xs zs : List ℕ} (hp : xs.Perm zs) (h : cov xs = true) : cov zs = true := by
  simp only [cov, Bool.and_eq_true, covB_iff] at h ⊢
  have key : ∀ f : ℕ → ℕ,
      (∀ i, (1008 : ℕ).testBit i = true → ∃ t ∈ xs, (f t).testBit i = true) →
      ∀ i, (1008 : ℕ).testBit i = true → ∃ t ∈ zs, (f t).testBit i = true :=
    fun f hf i hi => let ⟨t, ht, h3⟩ := hf i hi; ⟨t, hp.mem_iff.1 ht, h3⟩
  exact ⟨⟨⟨⟨key _ h.1.1.1.1, key _ h.1.1.1.2⟩, key _ h.1.1.2⟩, key _ h.1.2⟩, key _ h.2⟩

theorem search_perm : ∀ (s : ℕ) (xs zs : List ℕ), xs.Perm zs → search s xs = true →
    search s zs = true
  | 0, xs, zs, hp, h => by
    simp only [search, decide_eq_true_eq] at h ⊢
    subst h
    exact List.perm_singleton.1 hp.symm
  | s + 1, xs, zs, hp, h => by
    rw [search_succ] at h ⊢
    obtain ⟨h1, h2, a, ha, b, hb, hab, k, hk, h3, h4, h5, u, hu, h6⟩ := h
    refine ⟨hp.length_eq ▸ h1, cov_perm hp h2, a, hp.mem_iff.1 ha, b, hp.mem_iff.1 hb, hab, k,
      hk, h3, h4, h5, u, hp.length_eq ▸ hu, ?_⟩
    exact search_perm s _ _ (List.Perm.append_left _ ((hp.erase a).erase b)) h6

theorem gM_swap (k a b : ℕ) (hk : k < 4) :
    ∃ k', k' < 4 ∧ gM k' b a = gM k a b := by
  interval_cases k
  · exact ⟨0, by omega, by simp [gM, Nat.and_comm]⟩
  · exact ⟨1, by omega, by simp [gM, Nat.or_comm]⟩
  · exact ⟨3, by omega, by simp [gM, Nat.and_comm]⟩
  · exact ⟨2, by omega, by simp [gM, Nat.and_comm]⟩

abbrev NR (s : ℕ) (ws : List ℕ) : Prop :=
  TR gN (strictC gN 0 (fun _ => True) fun t => t < 1024) [1008] s ws

theorem run_search {s : ℕ} {ws : List ℕ} (h : NR s ws) : search s ws = true := by
  refine TR.ind (P := fun s ws => search s ws = true) h (by simp [search]) ?_ ?_
  · intro s xs zs hp _ ih
    exact search_perm s xs zs hp ih
  · intro s a b r k u hc hr ih
    have hrun := TR.step k u hc hr
    obtain ⟨-, -, -, hab, hga, hgb, hgz⟩ := hc
    have hlen := TR.len hr
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
    rw [search_succ]
    refine ⟨by have := TR.len hrun; simpa using this, TRN_cov hrun, ?_⟩
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · refine ⟨a, by simp, b, by simp, hlt, k.val, k.isLt, hgz, hga, hgb, u, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · have : ((a :: b :: r).erase a).erase b = r := by simp
        rw [this]
        exact ih
    · obtain ⟨k', hk', he⟩ := gM_swap k.val a b k.isLt
      have he' : gM k' b a = gN k a b := he
      refine ⟨b, by simp, a, by simp, hlt, k', hk', by rw [he']; exact hgz, by rw [he']; exact hgb,
        by rw [he']; exact hga, u, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · rw [he']
        have : ((a :: b :: r).erase b).erase a = r := by
          rw [List.erase_cons_tail (by simpa using hab), List.erase_cons_head,
            List.erase_cons_head]
        rw [this]
        exact ih

def bperm (rho : List ℕ) (t : ℕ) : ℕ := enc (fun i => t.testBit i) rho

theorem bperm_gN (rho : List ℕ) (k : Fin 4) (a b : ℕ) :
    bperm rho (gN k a b) = gN k (bperm rho a) (bperm rho b) := by
  unfold bperm
  rw [← enc_gate]
  congr 1
  funext i
  exact gN_testBit k a b i

theorem NR_perm (rho : List ℕ) (hlen : rho.length = 10)
    (hinv : ∀ t, t < 1024 → bperm rho (bperm rho t) = t) (h0 : bperm rho 0 = 0)
    (h1008 : bperm rho 1008 = 1008) {s : ℕ} {ws : List ℕ} (h : NR s ws) :
    NR s (ws.map (bperm rho)) := by
  have hlt : ∀ t, bperm rho t < 1024 := fun t => by
    have := enc_lt (fun i => t.testBit i) rho
    rw [hlen] at this
    exact this
  have hinj : ∀ a b, a < 1024 → b < 1024 → bperm rho a = bperm rho b → a = b := by
    intro a b ha hb he
    rw [← hinv a ha, ← hinv b hb, he]
  have h1 := TR.map (C' := strictC gN 0 (fun _ => True) fun t => t < 1024) (bperm rho)
    (bperm_gN rho) (by
      rintro k a b ⟨hk, ha, hb, hab, hga, hgb, hgz⟩
      have hg := gN_lt k a b ha hb
      refine ⟨hk, hlt a, hlt b, fun e => hab (hinj a b ha hb e), ?_, ?_, ?_⟩
      · rw [← bperm_gN]; exact fun e => hga (hinj _ _ hg ha e)
      · rw [← bperm_gN]; exact fun e => hgb (hinj _ _ hg hb e)
      · rw [← bperm_gN, ← h0]; exact fun e => hgz (hinj _ _ hg (by norm_num) e)) h
  simp only [List.map_cons, List.map_nil, h1008] at h1
  exact h1

def mk (m0 m1 m2 m3 : ℕ) : List ℕ :=
  List.replicate m0 113 ++ List.replicate m1 402 ++ List.replicate m2 676 ++ List.replicate m3 840

theorem mk_perm (ws : List ℕ) (h : ∀ w ∈ ws, w = 113 ∨ w = 402 ∨ w = 676 ∨ w = 840) :
    ws.Perm (mk (ws.count 113) (ws.count 402) (ws.count 676) (ws.count 840)) := by
  rw [List.perm_iff_count]
  intro a
  simp only [mk, List.count_append, List.count_replicate]
  by_cases h0 : a = 113
  · subst h0; simp
  by_cases h1 : a = 402
  · subst h1; simp
  by_cases h2 : a = 676
  · subst h2; simp
  by_cases h3 : a = 840
  · subst h3; simp
  have : a ∉ ws := fun hm => by rcases h a hm with h | h | h | h <;> contradiction
  simp [List.count_eq_zero_of_not_mem this, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3]

def Good (s m0 m1 m2 m3 : ℕ) : Prop := ∃ ws : List ℕ, ws.Perm (mk m0 m1 m2 m3) ∧ NR s ws

def rho01 : List ℕ := [1, 0, 2, 3, 4, 7, 8, 5, 6, 9]

def rho12 : List ℕ := [0, 2, 1, 3, 5, 4, 6, 7, 9, 8]

def rho23 : List ℕ := [0, 1, 3, 2, 4, 6, 5, 8, 7, 9]

theorem inv01 : ∀ t, t < 1024 → bperm rho01 (bperm rho01 t) = t := by decide +kernel

theorem inv12 : ∀ t, t < 1024 → bperm rho12 (bperm rho12 t) = t := by decide +kernel

theorem inv23 : ∀ t, t < 1024 → bperm rho23 (bperm rho23 t) = t := by decide +kernel

theorem good01 {s m0 m1 m2 m3 : ℕ} (h : Good s m0 m1 m2 m3) : Good s m1 m0 m2 m3 := by
  obtain ⟨ws, hp, hr⟩ := h
  refine ⟨ws.map (bperm rho01), (hp.map _).trans ?_,
    NR_perm rho01 rfl inv01 (by decide) (by decide) hr⟩
  have e1 : bperm rho01 113 = 402 := by decide
  have e2 : bperm rho01 402 = 113 := by decide
  have e3 : bperm rho01 676 = 676 := by decide
  have e4 : bperm rho01 840 = 840 := by decide
  simp only [mk, List.map_append, List.map_replicate, e1, e2, e3, e4]
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append, List.count_replicate]
  omega

theorem good12 {s m0 m1 m2 m3 : ℕ} (h : Good s m0 m1 m2 m3) : Good s m0 m2 m1 m3 := by
  obtain ⟨ws, hp, hr⟩ := h
  refine ⟨ws.map (bperm rho12), (hp.map _).trans ?_,
    NR_perm rho12 rfl inv12 (by decide) (by decide) hr⟩
  have e1 : bperm rho12 113 = 113 := by decide
  have e2 : bperm rho12 402 = 676 := by decide
  have e3 : bperm rho12 676 = 402 := by decide
  have e4 : bperm rho12 840 = 840 := by decide
  simp only [mk, List.map_append, List.map_replicate, e1, e2, e3, e4]
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append, List.count_replicate]
  omega

theorem good23 {s m0 m1 m2 m3 : ℕ} (h : Good s m0 m1 m2 m3) : Good s m0 m1 m3 m2 := by
  obtain ⟨ws, hp, hr⟩ := h
  refine ⟨ws.map (bperm rho23), (hp.map _).trans ?_,
    NR_perm rho23 rfl inv23 (by decide) (by decide) hr⟩
  have e1 : bperm rho23 113 = 113 := by decide
  have e2 : bperm rho23 402 = 402 := by decide
  have e3 : bperm rho23 676 = 840 := by decide
  have e4 : bperm rho23 840 = 676 := by decide
  simp only [mk, List.map_append, List.map_replicate, e1, e2, e3, e4]
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append, List.count_replicate]
  omega

theorem good_sorted (s : ℕ) : ∀ (n m0 m1 m2 m3 : ℕ), m1 + 2 * m2 + 3 * m3 ≤ n →
    Good s m0 m1 m2 m3 →
    ∃ a b c d, d ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a + b + c + d = m0 + m1 + m2 + m3 ∧ Good s a b c d
  | 0, m0, m1, m2, m3, hn, h => ⟨m0, m1, m2, m3, by omega, by omega, by omega, rfl, h⟩
  | n + 1, m0, m1, m2, m3, hn, h => by
    by_cases h1 : m1 ≤ m0
    · by_cases h2 : m2 ≤ m1
      · by_cases h3 : m3 ≤ m2
        · exact ⟨m0, m1, m2, m3, h3, h2, h1, rfl, h⟩
        · obtain ⟨a, b, c, d, q1, q2, q3, q4, q5⟩ :=
            good_sorted s n m0 m1 m3 m2 (by omega) (good23 h)
          exact ⟨a, b, c, d, q1, q2, q3, by omega, q5⟩
      · obtain ⟨a, b, c, d, q1, q2, q3, q4, q5⟩ :=
          good_sorted s n m0 m2 m1 m3 (by omega) (good12 h)
        exact ⟨a, b, c, d, q1, q2, q3, by omega, q5⟩
    · obtain ⟨a, b, c, d, q1, q2, q3, q4, q5⟩ :=
        good_sorted s n m1 m0 m2 m3 (by omega) (good01 h)
      exact ⟨a, b, c, d, q1, q2, q3, by omega, q5⟩

def searchS (s : ℕ) : Bool :=
  (List.range (s + 2)).any fun m0 => (List.range (m0 + 1)).any fun m1 =>
    (List.range (m1 + 1)).any fun m2 => (List.range (m2 + 1)).any fun m3 =>
      search s (mk m0 m1 m2 m3)

theorem run_searchS {s : ℕ} {ws : List ℕ} (h : NR s ws)
    (hw : ∀ w ∈ ws, w = 113 ∨ w = 402 ∨ w = 676 ∨ w = 840) : searchS s = true := by
  have hp := mk_perm ws hw
  have hl := TR.len h
  rw [hp.length_eq] at hl
  simp only [mk, List.length_append, List.length_replicate, List.length_singleton] at hl
  obtain ⟨a, b, c, d, q1, q2, q3, q4, ws', hp', hr'⟩ :=
    good_sorted s _ _ _ _ _ le_rfl ⟨ws, hp, h⟩
  have hs := search_perm s _ _ hp' (run_search hr')
  simp only [searchS, List.any_eq_true, List.mem_range]
  exact ⟨a, by omega, b, by omega, c, by omega, d, by omega, hs⟩

set_option maxRecDepth 100000 in
theorem searchS_false : (List.range 7).all (fun s => !searchS s) = true := by
  decide +kernel

theorem U4 (ι : Fin 4 → Fin 4) (hι : Function.Injective ι) (F : BF)
    (hs : ∀ j, F (singleInput (ι j)) = false)
    (hp : ∀ j j', j ≠ j' → F (pairInput (ι j) (ι j')) = true) :
    ¬ UC gF (fun _ => True) 6 (fun w => ∃ j, w = var (ι j)) F := by
  intro hu
  let rows : List (Fin 4 → Bool) := [singleInput (ι 0), singleInput (ι 1), singleInput (ι 2),
    singleInput (ι 3), pairInput (ι 0) (ι 1), pairInput (ι 0) (ι 2), pairInput (ι 0) (ι 3),
    pairInput (ι 1) (ι 2), pairInput (ι 1) (ι 3), pairInput (ι 2) (ι 3)]
  have hF : enc F rows = 1008 := by
    simp only [rows, enc, hs, hp 0 1 (by decide), hp 0 2 (by decide), hp 0 3 (by decide),
      hp 1 2 (by decide), hp 1 3 (by decide), hp 2 3 (by decide)]
    rfl
  have hv : ∀ j, enc (var (ι j)) rows = 113 ∨ enc (var (ι j)) rows = 402 ∨
      enc (var (ι j)) rows = 676 ∨ enc (var (ι j)) rows = 840 := by
    intro j
    fin_cases j <;>
      simp [rows, enc, var, singleInput, pairInput, hι.eq_iff, Nat.bit]
  have hu2 : UC gN (fun _ => True) 6
      (fun w => w = 113 ∨ w = 402 ∨ w = 676 ∨ w = 840) (enc F rows) :=
    UC_map (fun w => enc w rows) (fun k a b => enc_gF k a b rows) 6 _ _ F
      (by rintro w ⟨j, rfl⟩; exact hv j) hu
  rw [hF] at hu2
  obtain ⟨t', ht, ws, hws, hr⟩ := normalize gN 0 (fun _ => True) (fun t => t < 1024) gN_lt
    gN_zero_left gN_zero_right gN_self 6 _ 1008
    (by rintro w (rfl | rfl | rfl | rfl) <;> norm_num) (by decide) hu2
  have h1 := run_searchS hr fun w hw => (hws w hw).1
  have h2 := searchS_false
  rw [List.all_eq_true] at h2
  have h3 := h2 t' (List.mem_range.2 (by omega))
  rw [h1] at h3
  exact Bool.noConfusion h3

def zF : BF := fun _ => false

def rst (p : Fin 4) (a : BF) : BF := fun x => a (Function.update x p false)

def ThrL (V : Fin 4 → Prop) (F : BF) : Prop :=
  (∀ i, V i → F (singleInput i) = false) ∧
    ∀ i j, V i → V j → i ≠ j → F (pairInput i j) = true

theorem gF_zero_left (k : Fin 4) (b : BF) : gF k zF b = zF ∨ gF k zF b = b := by
  fin_cases k
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])

theorem gF_zero_right (k : Fin 4) (a : BF) : gF k a zF = zF ∨ gF k a zF = a := by
  fin_cases k
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])

theorem gF_self (k : Fin 4) (a : BF) : gF k a a = zF ∨ gF k a a = a := by
  fin_cases k
  · exact Or.inr (funext fun x => by simp [gF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])

theorem gF_zero_zero (k : Fin 4) : gF k zF zF = zF := by
  fin_cases k <;> exact funext fun x => by simp [gF, zF, zeroGate]

theorem upd_single {i p : Fin 4} (h : i ≠ p) :
    Function.update (singleInput i) p false = singleInput i := by
  funext m
  by_cases hm : m = p
  · subst hm; simp [singleInput, Ne.symm h]
  · simp [Function.update_of_ne hm]

theorem upd_pair {i j p : Fin 4} (hi : i ≠ p) (hj : j ≠ p) :
    Function.update (pairInput i j) p false = pairInput i j := by
  funext m
  by_cases hm : m = p
  · subst hm; simp [pairInput, Ne.symm hi, Ne.symm hj]
  · simp [Function.update_of_ne hm]

theorem rst_var_self (p : Fin 4) : rst p (var p) = zF :=
  funext fun x => by simp [rst, var, zF]

theorem rst_var_ne {i p : Fin 4} (h : i ≠ p) : rst p (var i) = var i :=
  funext fun x => by simp [rst, var, Function.update_of_ne h]

theorem var_inj {i j : Fin 4} (h : var i = var j) : i = j := by
  have := congrFun h (singleInput i)
  exact (by simpa [var, singleInput] using this : j = i).symm

theorem TRF_det {C : Fin 4 → BF → BF → Prop} {ys : List BF} {s : ℕ} {ws : List BF}
    (h : TR gF C ys s ws) (x x' : Fin 4 → Bool) :
    (∀ w ∈ ws, w x = w x') → ∀ y ∈ ys, y x = y x' := by
  refine TR.ind (P := fun _ ws => (∀ w ∈ ws, w x = w x') → ∀ y ∈ ys, y x = y x') h
    (fun h => h) ?_ ?_
  · intro s xs zs hp _ ih hz
    exact ih fun t ht => hz t (hp.mem_iff.1 ht)
  · intro s a b r k u _ _ ih hz
    apply ih
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · rw [List.eq_of_mem_replicate ht]
      show zeroGate k (a x) (b x) = zeroGate k (a x') (b x')
      rw [hz a (by simp), hz b (by simp)]
    · exact hz t (by simp [ht])

def dcount (p : Fin 4) (ws : List BF) : ℕ := ws.countP fun w => decide (rst p w = zF)

theorem dcount_cons (p : Fin 4) (a : BF) (l : List BF) :
    dcount p (a :: l) = dcount p l + if rst p a = zF then 1 else 0 := by
  simp [dcount, List.countP_cons]

theorem dcount_rep (p : Fin 4) (n : ℕ) (g : BF) (r : List BF) :
    dcount p (List.replicate n g ++ r) = (if rst p g = zF then n else 0) + dcount p r := by
  simp only [dcount, List.countP_append, List.countP_replicate]
  split_ifs <;> simp_all

theorem pot_dead {A : Fin 4 → Prop} (p : Fin 4) {F : BF} (hF : rst p F ≠ zF) {s : ℕ}
    {ws : List BF} (h : TR gF (fun k _ _ => A k) [F] s ws) :
    dcount p ws ≤ s ∧ ∀ S : BF → Prop, (∀ w ∈ ws, rst p w ≠ zF → S (rst p w)) →
      UC gF A (s - dcount p ws) S (rst p F) := by
  refine TR.ind (P := fun s ws => dcount p ws ≤ s ∧ ∀ S : BF → Prop,
    (∀ w ∈ ws, rst p w ≠ zF → S (rst p w)) → UC gF A (s - dcount p ws) S (rst p F)) h ?_ ?_ ?_
  · refine ⟨by simp [dcount, hF], fun S hS => ?_⟩
    have : dcount p [F] = 0 := by simp [dcount, hF]
    rw [this]
    exact hS F (by simp) hF
  · intro s xs zs hp _ ih
    have hc : dcount p zs = dcount p xs := (hp.countP_eq _).symm
    rw [hc]
    exact ⟨ih.1, fun S hS => ih.2 S fun w hw => hS w (hp.mem_iff.1 hw)⟩
  · intro s a b r k u hk _ ih
    obtain ⟨ih1, ih2⟩ := ih
    have hg : rst p (gF k a b) = gF k (rst p a) (rst p b) := rfl
    rw [dcount_rep] at ih1 ih2
    rw [dcount_cons, dcount_cons]
    have hmem : ∀ (S : BF → Prop), (∀ w ∈ a :: b :: r, rst p w ≠ zF → S (rst p w)) →
        ∀ w ∈ r, rst p w ≠ zF → S (rst p w) := fun S hS w hw => hS w (by simp [hw])
    by_cases ha : rst p a = zF <;> by_cases hb : rst p b = zF
    · have hgz : rst p (gF k a b) = zF := by rw [hg, ha, hb, gF_zero_zero]
      simp only [hgz, ha, hb, ite_true] at ih1 ih2 ⊢
      refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
      intro w hw hwz
      rcases List.mem_append.1 hw with hw | hw
      · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
      · exact hmem S hS w hw hwz
    · by_cases hgz : rst p (gF k a b) = zF
      · simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
        · exact hmem S hS w hw hwz
      · have hgb : rst p (gF k a b) = rst p b := by
          rcases gF_zero_left k (rst p b) with h | h
          · exact absurd (by rw [hg, ha, h]) hgz
          · rw [hg, ha, h]
        simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · rw [List.eq_of_mem_replicate hw, hgb]
          exact hS b (by simp) hb
        · exact hmem S hS w hw hwz
    · by_cases hgz : rst p (gF k a b) = zF
      · simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
        · exact hmem S hS w hw hwz
      · have hga : rst p (gF k a b) = rst p a := by
          rcases gF_zero_right k (rst p a) with h | h
          · exact absurd (by rw [hg, hb, h]) hgz
          · rw [hg, hb, h]
        simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · rw [List.eq_of_mem_replicate hw, hga]
          exact hS a (by simp) ha
        · exact hmem S hS w hw hwz
    · by_cases hgz : rst p (gF k a b) = zF
      · simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
        · exact hmem S hS w hw hwz
      · simp only [hgz, ha, hb, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => ?_⟩
        have h1 := ih2 (fun w => w = gF k (rst p a) (rst p b) ∨ S w) (by
          intro w hw hwz
          rcases List.mem_append.1 hw with hw | hw
          · exact Or.inl (by rw [List.eq_of_mem_replicate hw, hg])
          · exact Or.inr (hmem S hS w hw hwz))
        have h2 := UC_gate k (rst p a) (rst p b) hk (hS a (by simp) ha) (hS b (by simp) hb) h1
        exact UC_le (by omega) h2

def MonoA : Fin 4 → Prop := fun k => k.val < 2

abbrev MR (ys : List BF) (s : ℕ) (ws : List BF) : Prop := TR gF (fun k _ _ => MonoA k) ys s ws

def outF (ys : List BF) : BF := fun x => ys.any fun y => y x

def otop (x : Fin 4) : BF := fun p => decide (∃ i, i ≠ x ∧ p i = true)

theorem mono_cases (k : Fin 4) (hk : MonoA k) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp_all [MonoA]

theorem gF_and (a b : BF) : gF 0 a b = fun p => a p && b p := rfl

theorem gF_or (a b : BF) : gF 1 a b = fun p => a p || b p := rfl

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gv (g : Gate) (W : List BF) : BF :=
  fun x => g.op.eval (g.inputs.map fun i => (W.getD i zF) x)

def wiresF : List Gate → List BF → List BF
  | [], W => W
  | g :: gs, W => wiresF gs (W ++ [gv g W])

theorem getD_map_x (W : List BF) (i : ℕ) (x : Fin 4 → Bool) :
    (W.map fun w => w x).getD i false = (W.getD i zF) x := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases W[i]? <;> rfl

theorem wires_eq (x : Fin 4 → Bool) : ∀ (gs : List Gate) (W : List BF),
    gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (W.map fun w => w x) = (wiresF gs W).map fun w => w x
  | [], W => rfl
  | g :: gs, W => by
    simp only [List.foldl_cons, wiresF]
    rw [← wires_eq x gs (W ++ [gv g W])]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil, gv, getD_map_x]

theorem getD_mem (W : List BF) (i : ℕ) : W.getD i zF ∈ W ∨ W.getD i zF = zF := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : W[i]? with _ | a
  · exact Or.inr rfl
  · exact Or.inl (List.mem_of_getElem? h)

theorem gate_form (g : Gate) (W : List BF)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hl : g.inputs.length ≤ 2) :
    gv g W = zF ∨ gv g W = (fun _ => true) ∨
    (∃ a, (a ∈ W ∨ a = zF) ∧ gv g W = a) ∨
    (∃ a, (a ∈ W ∨ a = zF) ∧ gv g W = fun x => !a x) ∨
    (∃ k a b, MonoA k ∧ (a ∈ W ∨ a = zF) ∧ (b ∈ W ∨ b = zF) ∧ gv g W = gF k a b) := by
  rcases g with ⟨op, ins⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨l, rest⟩⟩⟩
  · rcases hop with rfl | rfl | rfl
    · exact Or.inr (Or.inl (funext fun x => by simp [gv, GateOp.eval]))
    · exact Or.inl (funext fun x => by simp [gv, GateOp.eval, zF])
    · exact Or.inr (Or.inl (funext fun x => by simp [gv, GateOp.eval]))
  · rcases hop with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨W.getD i zF, getD_mem W i,
        funext fun x => by simp [gv, GateOp.eval]⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨W.getD i zF, getD_mem W i,
        funext fun x => by simp [gv, GateOp.eval]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨W.getD i zF, getD_mem W i,
        funext fun x => by simp [gv, GateOp.eval]⟩)))
  · rcases hop with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0, W.getD i zF, W.getD j zF, by simp [MonoA],
        getD_mem W i, getD_mem W j, funext fun x => by simp [gv, GateOp.eval, gF_and]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1, W.getD i zF, W.getD j zF, by simp [MonoA],
        getD_mem W i, getD_mem W j, funext fun x => by simp [gv, GateOp.eval, gF_or]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨W.getD i zF, getD_mem W i,
        funext fun x => by simp [gv, GateOp.eval]⟩)))
  · simp at hl

def ori (w : BF) : BF := fun x => xor (w x) (w fun _ => false)

theorem ori_zero : ori zF = zF := funext fun x => by simp [ori, zF]

theorem ori_true : ori (fun _ => true) = zF := funext fun x => by simp [ori, zF]

theorem ori_not (a : BF) : ori (fun x => !a x) = ori a :=
  funext fun x => by
    simp only [ori]
    cases a x <;> cases a (fun _ => false) <;> rfl

theorem ori_zp {w : BF} (h : w (fun _ => false) = false) : ori w = w :=
  funext fun x => by simp [ori, h]

theorem ori_gate (k : Fin 4) (hk : MonoA k) (a b : BF) :
    ∃ k', ori (gF k a b) = gF k' (ori a) (ori b) := by
  rcases mono_cases k hk with rfl | rfl
  · cases hu : a (fun _ => false) <;> cases hv : b (fun _ => false)
    · exact ⟨0, funext fun x => by
        cases hax : a x <;> cases hbx : b x <;> simp [ori, gF, zeroGate, hu, hv, hax, hbx]⟩
    · exact ⟨2, funext fun x => by
        cases hax : a x <;> cases hbx : b x <;> simp [ori, gF, zeroGate, hu, hv, hax, hbx]⟩
    · exact ⟨3, funext fun x => by
        cases hax : a x <;> cases hbx : b x <;> simp [ori, gF, zeroGate, hu, hv, hax, hbx]⟩
    · exact ⟨1, funext fun x => by
        cases hax : a x <;> cases hbx : b x <;> simp [ori, gF, zeroGate, hu, hv, hax, hbx]⟩
  · cases hu : a (fun _ => false) <;> cases hv : b (fun _ => false)
    · exact ⟨1, funext fun x => by
        cases hax : a x <;> cases hbx : b x <;> simp [ori, gF, zeroGate, hu, hv, hax, hbx]⟩
    · exact ⟨3, funext fun x => by
        cases hax : a x <;> cases hbx : b x <;> simp [ori, gF, zeroGate, hu, hv, hax, hbx]⟩
    · exact ⟨2, funext fun x => by
        cases hax : a x <;> cases hbx : b x <;> simp [ori, gF, zeroGate, hu, hv, hax, hbx]⟩
    · exact ⟨0, funext fun x => by
        cases hax : a x <;> cases hbx : b x <;> simp [ori, gF, zeroGate, hu, hv, hax, hbx]⟩

abbrev GOK (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem ori_key (g : Gate) (W : List BF) (S : BF → Prop)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hl : g.inputs.length ≤ 2) (hW : ∀ w ∈ W, ori w = zF ∨ S (ori w)) :
    (ori (gv g W) = zF ∨ S (ori (gv g W))) ∨
      ∃ k a b, S a ∧ S b ∧ ori (gv g W) = gF k a b := by
  have hWz : ∀ a, (a ∈ W ∨ a = zF) → ori a = zF ∨ S (ori a) := by
    rintro a (h | rfl)
    · exact hW a h
    · exact Or.inl ori_zero
  rcases gate_form g W hop hl with h | h | ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨k, a, b, hk, ha, hb, h⟩
  · rw [h]; exact Or.inl (Or.inl ori_zero)
  · rw [h]; exact Or.inl (Or.inl ori_true)
  · rw [h]; exact Or.inl (hWz a ha)
  · rw [h, ori_not]; exact Or.inl (hWz a ha)
  · obtain ⟨k', hk'⟩ := ori_gate k hk a b
    rw [h, hk']
    rcases hWz a ha with ha1 | ha1
    · rw [ha1]
      rcases gF_zero_left k' (ori b) with e | e
      · rw [e]; exact Or.inl (Or.inl rfl)
      · rw [e]; exact Or.inl (hWz b hb)
    rcases hWz b hb with hb1 | hb1
    · rw [hb1]
      rcases gF_zero_right k' (ori a) with e | e
      · rw [e]; exact Or.inl (Or.inl rfl)
      · rw [e]; exact Or.inl (Or.inr ha1)
    exact Or.inr ⟨k', ori a, ori b, ha1, hb1, rfl⟩

def graphTable (a : ℕ) (x : Fin 4 → Bool) : Bool := a.testBit (tableIndex x)

def assignment (a : ℕ) (i : Fin 4) : Bool := a.testBit i.val

def isNot : GateOp → Bool
  | .not => true
  | _ => false

theorem isNot_true (op : GateOp) : isNot op = true ↔ op = GateOp.not := by
  cases op <;> simp [isNot]

def countBinary : List Gate → ℕ
  | [] => 0
  | g :: gs => countBinary gs + if isNot g.op then 0 else 1

theorem countBinary_le (gs : List Gate) : countBinary gs ≤ gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [countBinary, List.length_cons]
    split <;> omega

theorem countBinary_lt (gs : List Gate) (h : ∃ g ∈ gs, g.op = GateOp.not) :
    countBinary gs < gs.length := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    obtain ⟨a, ha, he⟩ := h
    rcases List.mem_cons.1 ha with rfl | ha
    · have hb := countBinary_le gs
      simp [countBinary, he, isNot, Nat.lt_succ_of_le hb]
    · have hb := ih ⟨a, ha, he⟩
      simp only [countBinary, List.length_cons]
      split <;> omega

theorem not_key (g : Gate) (W : List BF) (S : BF → Prop) (hop : g.op = GateOp.not)
    (hW : ∀ w ∈ W, ori w = zF ∨ S (ori w)) :
    ori (gv g W) = zF ∨ S (ori (gv g W)) := by
  obtain ⟨op, ins⟩ := g
  change op = GateOp.not at hop
  subst op
  cases ins with
  | nil => exact Or.inl ori_true
  | cons i rest =>
    have he : gv ⟨GateOp.not, i :: rest⟩ W = fun x => !(W.getD i zF) x := rfl
    rw [he, ori_not]
    rcases getD_mem W i with h | h
    · exact hW _ h
    · rw [h]; exact Or.inl ori_zero

theorem trans_binary : ∀ (gs : List Gate) (W : List BF) (S : BF → Prop), GOK gs →
    (∀ w ∈ W, ori w = zF ∨ S (ori w)) → ∀ o : ℕ,
    ori ((wiresF gs W).getD o zF) = zF ∨
      UC gF (fun _ => True) (countBinary gs) S (ori ((wiresF gs W).getD o zF))
  | [], W, S, _, hw, o => by
    rcases getD_mem W o with h | h
    · exact hw _ h
    · rw [wiresF, h]; exact Or.inl ori_zero
  | g :: gs, W, S, hg, hw, o => by
    have hg1 := hg g (by simp)
    have hg2 : GOK gs := fun g' h => hg g' (by simp [h])
    have free (h : ori (gv g W) = zF ∨ S (ori (gv g W))) :=
      trans_binary gs (W ++ [gv g W]) S hg2 (by
        intro w hm
        rcases List.mem_append.1 hm with hm | hm
        · exact hw w hm
        · rw [List.mem_singleton.1 hm]; exact h) o
    simp only [wiresF, countBinary]
    by_cases hn : g.op = GateOp.not
    · simpa [hn, isNot] using free (not_key g W S hn hw)
    · rw [if_neg (fun ht => hn ((isNot_true g.op).1 ht))]
      rcases ori_key g W S hg1.1 hg1.2 hw with h | ⟨k, a, b, ha, hb, h⟩
      · exact (free h).imp id (UC_le (Nat.le_succ _))
      · have next := trans_binary gs (W ++ [gv g W]) (fun w => w = gF k a b ∨ S w) hg2 (by
          intro w hm
          rcases List.mem_append.1 hm with hm | hm
          · exact (hw w hm).imp id Or.inr
          · rw [List.mem_singleton.1 hm]; exact Or.inr (Or.inl h)) o
        exact next.imp id (UC_gate k a b trivial ha hb)

def sourceVars (xs : Finset (Fin 4)) (f : BF) : Prop := ∃ i ∈ xs, f = var i

theorem remove_var (F : BF) (p : Fin 4) (xs : Finset (Fin 4)) (s : ℕ)
    (hd : ∃ x, rst p F x ≠ F x) (hn : rst p F ≠ zF)
    (h : UC gF (fun _ => True) s (sourceVars xs) F) :
    ∃ t, t + 1 ≤ s ∧ UC gF (fun _ => True) t (sourceVars (xs.erase p)) (rst p F) := by
  have hf : F ≠ zF := fun e => hn (by rw [e]; rfl)
  obtain ⟨k, hk, ws, hws, run⟩ := normalize gF zF (fun _ => True) (fun _ => True)
    (fun _ _ _ _ _ => trivial) gF_zero_left gF_zero_right gF_self
    s (sourceVars xs) F (fun _ _ => trivial) hf h
  have hp : var p ∈ ws := by
    by_contra hmiss
    obtain ⟨x, hx⟩ := hd
    apply hx
    exact TRF_det run (Function.update x p false) x (by
      intro w hw
      obtain ⟨i, _, rfl⟩ := (hws w hw).1
      have hi : i ≠ p := fun e => hmiss (e ▸ hw)
      exact Function.update_of_ne hi false x) F (by simp)
  have hc : 1 ≤ dcount p ws := by
    apply Nat.succ_le_of_lt
    unfold dcount
    exact List.countP_pos_iff.2 ⟨var p, hp, by simp [rst_var_self]⟩
  have dr := pot_dead p hn (TR.monoC (fun _ _ _ _ => trivial) run)
  refine ⟨k - dcount p ws, by omega, dr.2 (sourceVars (xs.erase p)) ?_⟩
  intro w hw hz
  obtain ⟨i, hi, rfl⟩ := (hws w hw).1
  have hne : i ≠ p := fun e => hz (e ▸ rst_var_self p)
  exact ⟨i, Finset.mem_erase.2 ⟨hne, hi⟩, rst_var_ne hne⟩

def F (x : Fin 4 → Bool) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) || (x 1 && x 3) || (x 2 && x 3)

theorem actualBound (gs : List Gate) (o : ℕ) (hg : GOK gs)
    (hf : ∀ x : Fin 4 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = F x) : 7 ≤ countBinary gs := by
  have hg' : (wiresF gs (List.ofFn var)).getD o zF = F := by
    funext x
    rw [← hf x, ← getD_map_x, ← wires_eq]
    simp only [Circuit.eval, Circuit.wires, List.map_ofFn]
    rfl
  have start := trans_binary gs (List.ofFn var) (fun w => ∃ i : Fin 4, w = var i) hg (by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact Or.inr ⟨i,ori_zp rfl⟩) o
  rw [hg',ori_zp (show F (fun _ => false) = false by decide)] at start
  rcases start with h | run
  · exact False.elim ((by decide : F (fun _ => true) ≠ zF (fun _ => true)) (congrFun h _))
  by_contra! tooShort
  exact U4 id Function.injective_id F (by decide +kernel) (by decide +kernel) (UC_le (by omega) run)

end PEqualNP.Outside.L_meta_121044_aux.LeafK4

namespace PEqualNP.Outside.L_meta_121044_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
namespace RecCore

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2
def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def rcStep (nOut : ℕ) (st : List Gate × List (Bool ⊕ ℕ)) (g : Gate) : List Gate × List (Bool ⊕ ℕ) :=
  let out := st.1
  let env := st.2
  match g.op with
  | GateOp.not =>
    match g.inputs with
    | [] => (out, env ++ [Sum.inl true])
    | i :: _ =>
      match env.getD i (Sum.inl false) with
      | Sum.inl b => (out, env ++ [Sum.inl (!b)])
      | Sum.inr w' => (out ++ [{ op := GateOp.not, inputs := [w'] }], env ++ [Sum.inr (nOut + out.length)])
  | GateOp.and =>
    if g.inputs.any (fun i => match env.getD i (Sum.inl false) with | Sum.inl false => true | _ => false) then
      (out, env ++ [Sum.inl false])
    else
      let ws' := g.inputs.filterMap (fun i => match env.getD i (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none)
      match ws' with
      | [] => (out, env ++ [Sum.inl true])
      | [w'] => (out, env ++ [Sum.inr w'])
      | _ => (out ++ [{ op := GateOp.and, inputs := ws' }], env ++ [Sum.inr (nOut + out.length)])
  | GateOp.or =>
    if g.inputs.any (fun i => match env.getD i (Sum.inl false) with | Sum.inl true => true | _ => false) then
      (out, env ++ [Sum.inl true])
    else
      let ws' := g.inputs.filterMap (fun i => match env.getD i (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none)
      match ws' with
      | [] => (out, env ++ [Sum.inl false])
      | [w'] => (out, env ++ [Sum.inr w'])
      | _ => (out ++ [{ op := GateOp.or, inputs := ws' }], env ++ [Sum.inr (nOut + out.length)])
  | _ => (out, env ++ [Sum.inl false])

def rcCircuit (nOut : ℕ) (env0 : List (Bool ⊕ ℕ)) (gs : List Gate) (o : ℕ) : List Gate × ℕ :=
  let res := gs.foldl (rcStep nOut) ([], env0)
  match res.2.getD o (Sum.inl false) with
  | Sum.inr w' => (res.1, w')
  | Sum.inl false => (res.1, nOut + res.1.length)
  | Sum.inl true => (res.1 ++ [{ op := GateOp.not, inputs := [] }], nOut + res.1.length)

lemma list_filterMap_len_le {α β : Type} (f : α → Option β) (l : List α) :
    (l.filterMap f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih => cases h : f a <;> simp [h] <;> omega

lemma list_filterMap_len_lt {α β : Type} (f : α → Option β) (l : List α)
    (x : α) (hx : x ∈ l) (hnone : f x = none) :
    (l.filterMap f).length < l.length := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · simp only [List.filterMap_cons, hnone, List.length_cons]
      have := list_filterMap_len_le f t; omega
    · have hlt := ih hxt
      cases h : f a with
      | none => simp only [List.filterMap_cons, h, List.length_cons]; omega
      | some b => simp only [List.filterMap_cons, h, List.length_cons]; omega

lemma wfold_len (gs : List Gate) (xs : List Bool) :
    (gs.foldl step xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons, List.length_cons, ih, step, List.length_append, List.length_nil]; omega

lemma rcStep_env_len (nOut : ℕ) (st : List Gate × List (Bool ⊕ ℕ)) (g : Gate) :
    (rcStep nOut st g).2.length = st.2.length + 1 := by
  rcases st with ⟨out, env⟩
  cases h : g.op
  · simp only [rcStep, h]; split_ifs
    · simp
    · cases g.inputs.filterMap _ with
      | nil => simp
      | cons a t => cases t <;> simp
  · simp only [rcStep, h]; split_ifs
    · simp
    · cases g.inputs.filterMap _ with
      | nil => simp
      | cons a t => cases t <;> simp
  · simp only [rcStep, h]
    cases g.inputs with
    | nil => simp
    | cons i _ =>
      dsimp only
      cases env.getD i (Sum.inl false) <;> simp
  · simp [rcStep, h]
  · simp [rcStep, h]

lemma rcStep_legal (nOut : ℕ) (st : List Gate × List (Bool ⊕ ℕ)) (g : Gate)
    (h1 : ∀ g' ∈ st.1, legal g') (hg : legal g) :
    ∀ g' ∈ (rcStep nOut st g).1, legal g' := by
  rcases st with ⟨out, env⟩
  dsimp only at h1 ⊢
  obtain ⟨hop, hlen⟩ := hg
  change g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not at hop
  rcases hop with hop | hop | hop
  · simp only [rcStep, hop]
    split_ifs
    · exact h1
    · cases hins : g.inputs.filterMap _ with
      | nil => exact h1
      | cons a t =>
        cases t with
        | nil => exact h1
        | cons b t2 =>
          intro g' hg'
          simp only [List.mem_append, List.mem_singleton] at hg'
          rcases hg' with h | rfl
          · exact h1 g' h
          · have hl := list_filterMap_len_le (fun i => match env.getD i (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none) g.inputs
            rw [hins] at hl
            exact ⟨by simp, hl.trans hlen⟩
  · simp only [rcStep, hop]
    split_ifs
    · exact h1
    · cases hins : g.inputs.filterMap _ with
      | nil => exact h1
      | cons a t =>
        cases t with
        | nil => exact h1
        | cons b t2 =>
          intro g' hg'
          simp only [List.mem_append, List.mem_singleton] at hg'
          rcases hg' with h | rfl
          · exact h1 g' h
          · have hl := list_filterMap_len_le (fun i => match env.getD i (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none) g.inputs
            rw [hins] at hl
            exact ⟨by simp, hl.trans hlen⟩
  · simp only [rcStep, hop]
    cases g.inputs with
    | nil => exact h1
    | cons i _ =>
      dsimp only
      cases env.getD i (Sum.inl false) with
      | inl b => exact h1
      | inr w' =>
        intro g' hg'
        simp only [List.mem_append, List.mem_singleton] at hg'
        rcases hg' with h | rfl
        · exact h1 g' h
        · exact ⟨by simp, by simp⟩

lemma rcFold_legal (nOut : ℕ) (gs : List Gate) (st : List Gate × List (Bool ⊕ ℕ))
    (h1 : ∀ g' ∈ st.1, legal g') (hM : ∀ g ∈ gs, legal g) :
    ∀ g' ∈ (gs.foldl (rcStep nOut) st).1, legal g' := by
  induction gs generalizing st with
  | nil => exact h1
  | cons g rest ih =>
    simp only [List.foldl_cons]
    exact ih (rcStep nOut st g) (rcStep_legal nOut st g h1 (hM g List.mem_cons_self))
      (fun g' hg' => hM g' (List.mem_cons_of_mem _ hg'))

lemma binaryCost_append_one (gs : List Gate) (g : Gate) :
    binaryCost (gs ++ [g]) = binaryCost gs + (if isBinary g then 1 else 0) := by
  unfold binaryCost
  rw [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  cases isBinary g <;> simp

lemma rcStep_binCost_le (nOut : ℕ) (st : List Gate × List (Bool ⊕ ℕ)) (g : Gate) :
    binaryCost (rcStep nOut st g).1 ≤ binaryCost st.1 + (if isBinary g then 1 else 0) := by
  rcases st with ⟨out, env⟩
  dsimp only
  cases h : g.op
  · simp only [rcStep, h, isBinary, ite_true]
    split_ifs
    · dsimp only; omega
    · cases g.inputs.filterMap _ with
      | nil => dsimp only; omega
      | cons a t =>
        cases t with
        | nil => dsimp only; omega
        | cons b t2 => dsimp only; rw [binaryCost_append_one]; simp [isBinary]
  · simp only [rcStep, h, isBinary, ite_true]
    split_ifs
    · dsimp only; omega
    · cases g.inputs.filterMap _ with
      | nil => dsimp only; omega
      | cons a t =>
        cases t with
        | nil => dsimp only; omega
        | cons b t2 => dsimp only; rw [binaryCost_append_one]; simp [isBinary]
  · simp only [rcStep, h, isBinary, Bool.false_eq_true, ite_false, Nat.add_zero]
    cases g.inputs with
    | nil => dsimp only; exact le_refl _
    | cons i _ =>
      dsimp only
      cases env.getD i (Sum.inl false) with
      | inl b => dsimp only; exact le_refl _
      | inr w' => dsimp only; rw [binaryCost_append_one]; simp [isBinary]
  · simp [rcStep, h, isBinary]
  · simp [rcStep, h, isBinary]

lemma rcFold_binCost_le (nOut : ℕ) (gs : List Gate) (st : List Gate × List (Bool ⊕ ℕ)) :
    binaryCost (gs.foldl (rcStep nOut) st).1 ≤ binaryCost st.1 + binaryCost gs := by
  induction gs generalizing st with
  | nil => simp [binaryCost]
  | cons g rest ih =>
    simp only [List.foldl_cons]
    have h1 := ih (rcStep nOut st g)
    have h2 := rcStep_binCost_le nOut st g
    have h3 : binaryCost (g :: rest) = binaryCost rest + (if isBinary g then 1 else 0) := by
      unfold binaryCost; rw [List.filter_cons]; cases isBinary g <;> simp
    omega

lemma rcFold_eval_inv (nOut : ℕ) (gs : List Gate) (ys : List Bool) (hyl : ys.length = nOut)
    (hM : ∀ g ∈ gs, legal g) (ws : List Bool) (st : List Gate × List (Bool ⊕ ℕ))
    (hlen_ws : ws.length = st.2.length)
    (hinv : ∀ i, match st.2.getD i (Sum.inl false) with
      | Sum.inl b => ws.getD i false = b
      | Sum.inr w' => w' < nOut + st.1.length ∧ ws.getD i false = (st.1.foldl step ys).getD w' false) :
    let ws' := gs.foldl step ws
    let st' := gs.foldl (rcStep nOut) st
    ws'.length = st'.2.length ∧
    ∀ i, match st'.2.getD i (Sum.inl false) with
      | Sum.inl b => ws'.getD i false = b
      | Sum.inr w' => w' < nOut + st'.1.length ∧ ws'.getD i false = (st'.1.foldl step ys).getD w' false := by
  induction gs generalizing ws st with
  | nil => exact ⟨hlen_ws, hinv⟩
  | cons g rest ih =>
    simp only [List.foldl_cons]
    have hg := hM g List.mem_cons_self
    rcases st with ⟨out, env⟩
    dsimp only at hlen_ws hinv
    have hws'_len : (step ws g).length = env.length + 1 := by simp [step, hlen_ws]
    have hget_old : ∀ i < env.length, (step ws g).getD i false = ws.getD i false := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by simp [step]; omega), List.getD_eq_getElem _ _ (by omega)]
      simp [step, List.getElem_append_left (by omega : i < ws.length)]
    have hget_last : (step ws g).getD env.length false = g.op.eval (g.inputs.map fun i => ws.getD i false) := by
      rw [← hlen_ws, List.getD_eq_getElem _ _ (by simp [step])]; simp [step]
    have hget_hi : ∀ i, env.length + 1 ≤ i → (step ws g).getD i false = false := fun i hi =>
      List.getD_eq_default _ _ (by omega)
    have hstep_inv :
        (step ws g).length = (rcStep nOut (out, env) g).2.length ∧
        ∀ i, match (rcStep nOut (out, env) g).2.getD i (Sum.inl false) with
          | Sum.inl b => (step ws g).getD i false = b
          | Sum.inr w' => w' < nOut + (rcStep nOut (out, env) g).1.length ∧
              (step ws g).getD i false = ((rcStep nOut (out, env) g).1.foldl step ys).getD w' false := by
      constructor
      · rw [rcStep_env_len]; exact hws'_len
      · have hfold_app : ∀ (gnew : Gate),
            ((out ++ [gnew]).foldl step ys) = step (out.foldl step ys) gnew := fun gnew => by
          rw [List.foldl_append]; rfl
        have hkeep_old : ∀ (x : Bool ⊕ ℕ) (i : ℕ) (hi : i < env.length),
            match (env ++ [x]).getD i (Sum.inl false) with
            | Sum.inl b => (step ws g).getD i false = b
            | Sum.inr w' => w' < nOut + out.length ∧ (step ws g).getD i false = (out.foldl step ys).getD w' false := by
          intro x i hi
          have h1 : (env ++ [x]).getD i (Sum.inl false) = env.getD i (Sum.inl false) := by
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi]
            simp [List.getElem_append_left hi]
          rw [h1, hget_old i hi]; exact hinv i
        have hkeep_old_app : ∀ (x : Bool ⊕ ℕ) (gnew : Gate) (i : ℕ) (hi : i < env.length),
            match (env ++ [x]).getD i (Sum.inl false) with
            | Sum.inl b => (step ws g).getD i false = b
            | Sum.inr w' => w' < nOut + (out ++ [gnew]).length ∧
                (step ws g).getD i false = ((out ++ [gnew]).foldl step ys).getD w' false := by
          intro x gnew i hi
          have hk := hkeep_old x i hi
          cases hm : (env ++ [x]).getD i (Sum.inl false) with
          | inl b => rw [hm] at hk; exact hk
          | inr w' =>
            rw [hm] at hk; dsimp only at hk
            have hw' : w' < nOut + out.length := hk.1
            refine ⟨by simp; omega, ?_⟩
            rw [hk.2, hfold_app gnew]
            have hlen_out : (out.foldl step ys).length = nOut + out.length := by rw [wfold_len, hyl]
            have hlen_w : (step (out.foldl step ys) gnew).length = nOut + out.length + 1 := by simp [step, hlen_out]
            rw [List.getD_eq_getElem _ _ (by omega : w' < (out.foldl step ys).length),
                List.getD_eq_getElem _ _ (by omega : w' < (step (out.foldl step ys) gnew).length)]
            simp [step, List.getElem_append_left (by omega : w' < (out.foldl step ys).length)]
        have hkeep_hi : ∀ (x : Bool ⊕ ℕ) (i : ℕ) (hi : env.length + 1 ≤ i),
            (env ++ [x]).getD i (Sum.inl false) = Sum.inl false := fun x i hi =>
          List.getD_eq_default _ _ (by simp; omega)
        have hget_env_last : ∀ (x : Bool ⊕ ℕ), (env ++ [x]).getD env.length (Sum.inl false) = x := fun x => by
          rw [List.getD_eq_getElem _ _ (by simp)]; simp
        have hmem_bound : ∀ w' ∈ g.inputs.filterMap (fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none),
            w' < nOut + out.length := by
          intro w' hw'
          obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hw'
          have hij := hinv j
          cases hm : env.getD j (Sum.inl false) with
          | inl b => rw [hm] at hj; cases hj
          | inr w0 =>
            rw [hm] at hj hij; dsimp only at hij
            cases hj; exact hij.1
        have hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := hg.1
        rcases hop with hop | hop | hop
        ·
          simp only [rcStep, hop]
          split_ifs with hany
          · intro i
            by_cases hi : i < env.length
            · exact hkeep_old (Sum.inl false) i hi
            · by_cases heq : i = env.length
              · subst heq
                rw [hget_env_last (Sum.inl false), hget_last, hop]
                simp only [GateOp.eval, List.all_eq_false, id_eq]
                rw [List.any_eq_true] at hany
                obtain ⟨j, hj, hjf⟩ := hany
                have hj' := hinv j
                cases hm : env.getD j (Sum.inl false) with
                | inl b =>
                  rw [hm] at hjf hj'; dsimp only at hj'
                  cases b with
                  | false => exact ⟨ws.getD j false, List.mem_map.mpr ⟨j, hj, rfl⟩, by rw [hj']; decide⟩
                  | true => simp at hjf
                | inr w' => rw [hm] at hjf; simp at hjf
              · rw [hkeep_hi (Sum.inl false) i (by omega)]; exact hget_hi i (by omega)
          · have hand_eq : (g.inputs.map fun j => ws.getD j false).all id =
                ((g.inputs.filterMap fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none).map
                  fun w' => (out.foldl step ys).getD w' false).all id := by
              have hnof : ∀ j ∈ g.inputs, env.getD j (Sum.inl false) ≠ Sum.inl false := by
                intro j hj heqf
                apply hany; rw [List.any_eq_true]; exact ⟨j, hj, by rw [heqf]⟩
              have hlist : ∀ l : List ℕ, (∀ j ∈ l, env.getD j (Sum.inl false) ≠ Sum.inl false) →
                  (l.map fun j => ws.getD j false).all id =
                  ((l.filterMap fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none).map
                    fun w' => (out.foldl step ys).getD w' false).all id := by
                intro l
                induction l with
                | nil => intro _; rfl
                | cons a t iht =>
                  intro hnf
                  have ha := hnf a List.mem_cons_self
                  have hia := hinv a
                  have ht := iht (fun j hj => hnf j (List.mem_cons_of_mem _ hj))
                  cases hm : env.getD a (Sum.inl false) with
                  | inl b =>
                    cases b with
                    | false => exact absurd hm ha
                    | true =>
                      rw [hm] at hia; dsimp only at hia
                      simp only [List.filterMap_cons, hm, List.map_cons, List.all_cons, id_eq, hia, Bool.true_and, ht]
                  | inr w' =>
                    rw [hm] at hia; dsimp only at hia
                    simp only [List.filterMap_cons, hm, List.map_cons, List.all_cons, id_eq, hia.2, ht]
              exact hlist g.inputs hnof
            cases hins : g.inputs.filterMap (fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none) with
            | nil =>
              rw [hins] at hand_eq
              intro i
              by_cases hi : i < env.length
              · exact hkeep_old (Sum.inl true) i hi
              · by_cases heq : i = env.length
                · subst heq; rw [hget_env_last (Sum.inl true), hget_last, hop]; simpa [GateOp.eval] using hand_eq
                · rw [hkeep_hi (Sum.inl true) i (by omega)]; exact hget_hi i (by omega)
            | cons a t =>
              cases t with
              | nil =>
                rw [hins] at hand_eq
                intro i
                by_cases hi : i < env.length
                · exact hkeep_old (Sum.inr a) i hi
                · by_cases heq : i = env.length
                  · subst heq
                    rw [hget_env_last (Sum.inr a)]
                    refine ⟨hmem_bound a (by rw [hins]; simp), ?_⟩
                    rw [hget_last, hop]; simpa [GateOp.eval] using hand_eq
                  · rw [hkeep_hi (Sum.inr a) i (by omega)]; exact hget_hi i (by omega)
              | cons b t2 =>
                rw [hins] at hand_eq
                intro i
                by_cases hi : i < env.length
                · exact hkeep_old_app (Sum.inr (nOut + out.length)) _ i hi
                · by_cases heq : i = env.length
                  · subst heq
                    rw [hget_env_last (Sum.inr (nOut + out.length))]
                    refine ⟨by simp, ?_⟩
                    rw [hget_last, hop, hfold_app]
                    have hlen_out : (out.foldl step ys).length = nOut + out.length := by rw [wfold_len, hyl]
                    rw [← hlen_out, List.getD_eq_getElem _ _ (by simp [step])]
                    simp only [step, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
                    simpa [GateOp.eval] using hand_eq
                  · rw [hkeep_hi (Sum.inr (nOut + out.length)) i (by omega)]; exact hget_hi i (by omega)
        ·
          simp only [rcStep, hop]
          split_ifs with hany
          · intro i
            by_cases hi : i < env.length
            · exact hkeep_old (Sum.inl true) i hi
            · by_cases heq : i = env.length
              · subst heq
                rw [hget_env_last (Sum.inl true), hget_last, hop]
                simp only [GateOp.eval, List.any_eq_true, id_eq]
                rw [List.any_eq_true] at hany
                obtain ⟨j, hj, hjt⟩ := hany
                have hj' := hinv j
                cases hm : env.getD j (Sum.inl false) with
                | inl b =>
                  rw [hm] at hjt hj'; dsimp only at hj'
                  cases b with
                  | true => exact ⟨ws.getD j false, List.mem_map.mpr ⟨j, hj, rfl⟩, hj'⟩
                  | false => simp at hjt
                | inr w' => rw [hm] at hjt; simp at hjt
              · rw [hkeep_hi (Sum.inl true) i (by omega)]; exact hget_hi i (by omega)
          · have hor_eq : (g.inputs.map fun j => ws.getD j false).any id =
                ((g.inputs.filterMap fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none).map
                  fun w' => (out.foldl step ys).getD w' false).any id := by
              have hnot : ∀ j ∈ g.inputs, env.getD j (Sum.inl false) ≠ Sum.inl true := by
                intro j hj heqt
                apply hany; rw [List.any_eq_true]; exact ⟨j, hj, by rw [heqt]⟩
              have hlist : ∀ l : List ℕ, (∀ j ∈ l, env.getD j (Sum.inl false) ≠ Sum.inl true) →
                  (l.map fun j => ws.getD j false).any id =
                  ((l.filterMap fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none).map
                    fun w' => (out.foldl step ys).getD w' false).any id := by
                intro l
                induction l with
                | nil => intro _; rfl
                | cons a t iht =>
                  intro hnt
                  have ha := hnt a List.mem_cons_self
                  have hia := hinv a
                  have ht := iht (fun j hj => hnt j (List.mem_cons_of_mem _ hj))
                  cases hm : env.getD a (Sum.inl false) with
                  | inl b =>
                    cases b with
                    | true => exact absurd hm ha
                    | false =>
                      rw [hm] at hia; dsimp only at hia
                      simp only [List.filterMap_cons, hm, List.map_cons, List.any_cons, id_eq, hia, Bool.false_or, ht]
                  | inr w' =>
                    rw [hm] at hia; dsimp only at hia
                    simp only [List.filterMap_cons, hm, List.map_cons, List.any_cons, id_eq, hia.2, ht]
              exact hlist g.inputs hnot
            cases hins : g.inputs.filterMap (fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none) with
            | nil =>
              rw [hins] at hor_eq
              intro i
              by_cases hi : i < env.length
              · exact hkeep_old (Sum.inl false) i hi
              · by_cases heq : i = env.length
                · subst heq; rw [hget_env_last (Sum.inl false), hget_last, hop]; simpa [GateOp.eval] using hor_eq
                · rw [hkeep_hi (Sum.inl false) i (by omega)]; exact hget_hi i (by omega)
            | cons a t =>
              cases t with
              | nil =>
                rw [hins] at hor_eq
                intro i
                by_cases hi : i < env.length
                · exact hkeep_old (Sum.inr a) i hi
                · by_cases heq : i = env.length
                  · subst heq
                    rw [hget_env_last (Sum.inr a)]
                    refine ⟨hmem_bound a (by rw [hins]; simp), ?_⟩
                    rw [hget_last, hop]; simpa [GateOp.eval] using hor_eq
                  · rw [hkeep_hi (Sum.inr a) i (by omega)]; exact hget_hi i (by omega)
              | cons b t2 =>
                rw [hins] at hor_eq
                intro i
                by_cases hi : i < env.length
                · exact hkeep_old_app (Sum.inr (nOut + out.length)) _ i hi
                · by_cases heq : i = env.length
                  · subst heq
                    rw [hget_env_last (Sum.inr (nOut + out.length))]
                    refine ⟨by simp, ?_⟩
                    rw [hget_last, hop, hfold_app]
                    have hlen_out : (out.foldl step ys).length = nOut + out.length := by rw [wfold_len, hyl]
                    rw [← hlen_out, List.getD_eq_getElem _ _ (by simp [step])]
                    simp only [step, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
                    simpa [GateOp.eval] using hor_eq
                  · rw [hkeep_hi (Sum.inr (nOut + out.length)) i (by omega)]; exact hget_hi i (by omega)
        ·
          simp only [rcStep, hop]
          cases hgi : g.inputs with
          | nil =>
            intro i
            by_cases hi : i < env.length
            · exact hkeep_old (Sum.inl true) i hi
            · by_cases heq : i = env.length
              · subst heq; rw [hget_env_last (Sum.inl true), hget_last, hop, hgi]; rfl
              · rw [hkeep_hi (Sum.inl true) i (by omega)]; exact hget_hi i (by omega)
          | cons j rest_i =>
            dsimp only
            cases hm : env.getD j (Sum.inl false) with
            | inl b =>
              dsimp only
              have hj' := hinv j; rw [hm] at hj'; dsimp only at hj'
              intro i
              by_cases hi : i < env.length
              · exact hkeep_old (Sum.inl (!b)) i hi
              · by_cases heq : i = env.length
                · subst heq; rw [hget_env_last (Sum.inl (!b)), hget_last, hop, hgi]; simpa [GateOp.eval] using hj'
                · rw [hkeep_hi (Sum.inl (!b)) i (by omega)]; exact hget_hi i (by omega)
            | inr w' =>
              dsimp only
              have hj' := hinv j; rw [hm] at hj'; dsimp only at hj'
              intro i
              by_cases hi : i < env.length
              · exact hkeep_old_app (Sum.inr (nOut + out.length)) _ i hi
              · by_cases heq : i = env.length
                · subst heq
                  rw [hget_env_last (Sum.inr (nOut + out.length))]
                  refine ⟨by simp, ?_⟩
                  rw [hget_last, hop, hgi, hfold_app]
                  have hlen_out : (out.foldl step ys).length = nOut + out.length := by rw [wfold_len, hyl]
                  rw [← hlen_out, List.getD_eq_getElem _ _ (by simp [step])]
                  simp only [step, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
                  simpa [GateOp.eval] using hj'.2
                · rw [hkeep_hi (Sum.inr (nOut + out.length)) i (by omega)]; exact hget_hi i (by omega)
    exact ih (fun g' hg' => hM g' (List.mem_cons_of_mem _ hg')) (step ws g) (rcStep nOut (out, env) g)
      hstep_inv.1 hstep_inv.2

lemma rcFold_inr_agree (nOut : ℕ) (gs : List Gate) (hM : ∀ g ∈ gs, legal g)
    (wx wy : List Bool) (st : List Gate × List (Bool ⊕ ℕ))
    (hxlen : wx.length = st.2.length) (hylen : wy.length = st.2.length)
    (heq_cost : binaryCost (gs.foldl (rcStep nOut) st).1 = binaryCost st.1 + binaryCost gs)
    (hagree : ∀ i w', st.2.getD i (Sum.inl false) = Sum.inr w' → wx.getD i false = wy.getD i false) :
    ∀ i w', (gs.foldl (rcStep nOut) st).2.getD i (Sum.inl false) = Sum.inr w' →
      (gs.foldl step wx).getD i false = (gs.foldl step wy).getD i false := by
  induction gs generalizing wx wy st with
  | nil => exact hagree
  | cons g rest ih =>
    simp only [List.foldl_cons] at heq_cost ⊢
    have hg := hM g List.mem_cons_self
    have h1 := rcFold_binCost_le nOut rest (rcStep nOut st g)
    have h2 := rcStep_binCost_le nOut st g
    have h3 : binaryCost (g :: rest) = binaryCost rest + (if isBinary g then 1 else 0) := by
      unfold binaryCost; rw [List.filter_cons]; cases isBinary g <;> simp
    have hstep_cost : binaryCost (rcStep nOut st g).1 = binaryCost st.1 + (if isBinary g then 1 else 0) := by omega
    have hrest_cost : binaryCost (rest.foldl (rcStep nOut) (rcStep nOut st g)).1 =
        binaryCost (rcStep nOut st g).1 + binaryCost rest := by omega
    rcases st with ⟨out, env⟩
    dsimp only at hxlen hylen hagree hstep_cost
    refine ih (fun g' hg' => hM g' (List.mem_cons_of_mem _ hg')) (step wx g) (step wy g)
      (rcStep nOut (out, env) g) (by rw [rcStep_env_len]; simp [step, hxlen])
      (by rw [rcStep_env_len]; simp [step, hylen]) hrest_cost ?_
    have hget_old_x : ∀ i < env.length, (step wx g).getD i false = wx.getD i false := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by simp [step]; omega), List.getD_eq_getElem _ _ (by omega)]
      simp [step, List.getElem_append_left (by omega : i < wx.length)]
    have hget_old_y : ∀ i < env.length, (step wy g).getD i false = wy.getD i false := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by simp [step]; omega), List.getD_eq_getElem _ _ (by omega)]
      simp [step, List.getElem_append_left (by omega : i < wy.length)]
    have hget_last_x : (step wx g).getD env.length false = g.op.eval (g.inputs.map fun j => wx.getD j false) := by
      rw [← hxlen, List.getD_eq_getElem _ _ (by simp [step])]; simp [step]
    have hget_last_y : (step wy g).getD env.length false = g.op.eval (g.inputs.map fun j => wy.getD j false) := by
      rw [← hylen, List.getD_eq_getElem _ _ (by simp [step])]; simp [step]
    have hall_inr_of_len2 :
        (g.inputs.filterMap fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none).length ≥ 2 →
        ∀ j ∈ g.inputs, ∃ w0, env.getD j (Sum.inl false) = Sum.inr w0 := by
      intro hl2 j hj
      cases hm : env.getD j (Sum.inl false) with
      | inr w0 => exact ⟨w0, rfl⟩
      | inl b =>
        exfalso
        have hlt := list_filterMap_len_lt (fun i => match env.getD i (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none)
          g.inputs j hj (by rw [hm])
        have hcap := hg.2
        omega
    have hstep_env_old : ∀ (x : Bool ⊕ ℕ) (i : ℕ) (hi : i < env.length),
        (env ++ [x]).getD i (Sum.inl false) = env.getD i (Sum.inl false) := fun x i hi => by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi]
      simp [List.getElem_append_left hi]
    have hstep_env_hi : ∀ (x : Bool ⊕ ℕ) (i : ℕ) (hi : env.length + 1 ≤ i),
        (env ++ [x]).getD i (Sum.inl false) = Sum.inl false := fun x i hi =>
      List.getD_eq_default _ _ (by simp; omega)
    have hstep_env_last : ∀ (x : Bool ⊕ ℕ), (env ++ [x]).getD env.length (Sum.inl false) = x := fun x => by
      rw [List.getD_eq_getElem _ _ (by simp)]; simp
    intro i w' hiw'
    by_cases hi : i < env.length
    · have h1 : (rcStep nOut (out, env) g).2.getD i (Sum.inl false) = env.getD i (Sum.inl false) := by
        cases h : g.op
        · simp only [rcStep, h]; split_ifs
          · exact hstep_env_old _ i hi
          · cases g.inputs.filterMap _ with | nil => exact hstep_env_old _ i hi | cons a t => cases t <;> exact hstep_env_old _ i hi
        · simp only [rcStep, h]; split_ifs
          · exact hstep_env_old _ i hi
          · cases g.inputs.filterMap _ with | nil => exact hstep_env_old _ i hi | cons a t => cases t <;> exact hstep_env_old _ i hi
        · simp only [rcStep, h]; cases g.inputs with
          | nil => exact hstep_env_old _ i hi
          | cons j _ => dsimp only; cases env.getD j (Sum.inl false) <;> exact hstep_env_old _ i hi
        · simp only [rcStep, h]; exact hstep_env_old _ i hi
        · simp only [rcStep, h]; exact hstep_env_old _ i hi
      rw [h1] at hiw'
      rw [hget_old_x i hi, hget_old_y i hi]
      exact hagree i w' hiw'
    · by_cases heq : i = env.length
      · subst heq
        rw [hget_last_x, hget_last_y]
        have hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := hg.1
        rcases hop with hop | hop | hop
        · simp only [rcStep, hop, isBinary, ite_true] at hstep_cost
          split_ifs at hstep_cost with hany
          · dsimp only at hstep_cost; omega
          · cases hins : g.inputs.filterMap (fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none) with
            | nil => rw [hins] at hstep_cost; dsimp only at hstep_cost; omega
            | cons a t =>
              cases t with
              | nil => rw [hins] at hstep_cost; dsimp only at hstep_cost; omega
              | cons b t2 =>
                have hl2 : (g.inputs.filterMap fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none).length ≥ 2 := by
                  rw [hins]; simp
                congr 1; apply List.map_congr_left
                intro j hj
                obtain ⟨w0, hw0⟩ := hall_inr_of_len2 hl2 j hj
                exact hagree j w0 hw0
        · simp only [rcStep, hop, isBinary, ite_true] at hstep_cost
          split_ifs at hstep_cost with hany
          · dsimp only at hstep_cost; omega
          · cases hins : g.inputs.filterMap (fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none) with
            | nil => rw [hins] at hstep_cost; dsimp only at hstep_cost; omega
            | cons a t =>
              cases t with
              | nil => rw [hins] at hstep_cost; dsimp only at hstep_cost; omega
              | cons b t2 =>
                have hl2 : (g.inputs.filterMap fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none).length ≥ 2 := by
                  rw [hins]; simp
                congr 1; apply List.map_congr_left
                intro j hj
                obtain ⟨w0, hw0⟩ := hall_inr_of_len2 hl2 j hj
                exact hagree j w0 hw0
        · simp only [rcStep, hop] at hiw'
          cases hgi : g.inputs with
          | nil =>
            rw [hgi] at hiw'; dsimp only at hiw'; rw [hstep_env_last] at hiw'; cases hiw'
          | cons j rest_i =>
            rw [hgi] at hiw'; dsimp only at hiw'
            cases hm : env.getD j (Sum.inl false) with
            | inl b => rw [hm] at hiw'; dsimp only at hiw'; rw [hstep_env_last] at hiw'; cases hiw'
            | inr w0 =>
              rw [hop]
              simp only [GateOp.eval, List.map_cons, List.headD_cons, hagree j w0 hm]
      · exfalso
        have hlen_st : (rcStep nOut (out, env) g).2.length = env.length + 1 := rcStep_env_len nOut (out, env) g
        rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'

lemma rcCircuit_props (nIn nOut : ℕ) (env0 : List (Bool ⊕ ℕ)) (hlen0 : env0.length = nIn)
    (gs : List Gate) (o : ℕ) (hM : ∀ g ∈ gs, legal g) :
    let res := rcCircuit nOut env0 gs o
    (∀ g ∈ res.1, legal g) ∧
    binaryCost res.1 ≤ binaryCost gs ∧
    (∀ (xs ys : List Bool), xs.length = nIn → ys.length = nOut →
      (∀ i < nIn, match env0.getD i (Sum.inl false) with
        | Sum.inl b => xs.getD i false = b
        | Sum.inr w' => w' < nOut ∧ xs.getD i false = ys.getD w' false) →
      Circuit.eval ⟨res.1, res.2⟩ ys = Circuit.eval ⟨gs, o⟩ xs) := by
  dsimp only [rcCircuit]
  have hfold_leg := rcFold_legal nOut gs ([], env0) (by intro g h; cases h) hM
  have hfold_bc : binaryCost (gs.foldl (rcStep nOut) ([], env0)).1 ≤ binaryCost gs := by
    have := rcFold_binCost_le nOut gs ([], env0); simpa [binaryCost] using this
  have hcore_eval : ∀ (xs ys : List Bool), xs.length = nIn → ys.length = nOut →
      (∀ i < nIn, match env0.getD i (Sum.inl false) with
        | Sum.inl b => xs.getD i false = b
        | Sum.inr w' => w' < nOut ∧ xs.getD i false = ys.getD w' false) →
      ∀ i, match (gs.foldl (rcStep nOut) ([], env0)).2.getD i (Sum.inl false) with
        | Sum.inl b => (gs.foldl step xs).getD i false = b
        | Sum.inr w' => w' < nOut + (gs.foldl (rcStep nOut) ([], env0)).1.length ∧
            (gs.foldl step xs).getD i false = ((gs.foldl (rcStep nOut) ([], env0)).1.foldl step ys).getD w' false := by
    intro xs ys hxl hyl hinit
    have hinit' : ∀ i, match (([] : List Gate), env0).2.getD i (Sum.inl false) with
        | Sum.inl b => xs.getD i false = b
        | Sum.inr w' => w' < nOut + (([] : List Gate), env0).1.length ∧ xs.getD i false = ((([] : List Gate), env0).1.foldl step ys).getD w' false := by
      intro i
      by_cases hi : i < nIn
      · simpa using hinit i hi
      · dsimp only
        rw [List.getD_eq_default _ _ (by omega)]
        exact List.getD_eq_default _ _ (by omega)
    exact (rcFold_eval_inv nOut gs ys hyl hM xs ([], env0) (by simp [hlen0, hxl]) hinit').2
  cases hm : (gs.foldl (rcStep nOut) ([], env0)).2.getD o (Sum.inl false) with
  | inr w' =>
    refine ⟨hfold_leg, hfold_bc, ?_⟩
    intro xs ys hxl hyl hinit
    have h := hcore_eval xs ys hxl hyl hinit o
    rw [hm] at h; exact h.2.symm
  | inl b =>
    cases b with
    | false =>
      refine ⟨hfold_leg, hfold_bc, ?_⟩
      intro xs ys hxl hyl hinit
      have h := hcore_eval xs ys hxl hyl hinit o
      rw [hm] at h
      change ((gs.foldl (rcStep nOut) ([], env0)).1.foldl step ys).getD (nOut + (gs.foldl (rcStep nOut) ([], env0)).1.length) false =
        (gs.foldl step xs).getD o false
      rw [h, List.getD_eq_default _ _ (by rw [wfold_len, hyl])]
    | true =>
      refine ⟨?_, ?_, ?_⟩
      · intro g hg
        simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with h | rfl
        · exact hfold_leg g h
        · exact ⟨by simp, by decide⟩
      · rw [binaryCost_append_one]; simp [isBinary]; exact hfold_bc
      · intro xs ys hxl hyl hinit
        have h := hcore_eval xs ys hxl hyl hinit o
        rw [hm] at h
        change (((gs.foldl (rcStep nOut) ([], env0)).1 ++ [({ op := GateOp.not, inputs := [] } : Gate)]).foldl step ys).getD
            (nOut + (gs.foldl (rcStep nOut) ([], env0)).1.length) false =
          (gs.foldl step xs).getD o false
        rw [h, List.foldl_append]
        change (step ((gs.foldl (rcStep nOut) ([], env0)).1.foldl step ys) ({ op := GateOp.not, inputs := [] } : Gate)).getD
            (nOut + (gs.foldl (rcStep nOut) ([], env0)).1.length) false = true
        have hlen : ((gs.foldl (rcStep nOut) ([], env0)).1.foldl step ys).length =
            nOut + (gs.foldl (rcStep nOut) ([], env0)).1.length := by rw [wfold_len, hyl]
        rw [← hlen, List.getD_eq_getElem _ _ (by simp [step])]
        simp [step, GateOp.eval]

lemma rcCircuit_binCost_lt (n k : ℕ) (hk : k < n) (val : Bool) (gs : List Gate) (o : ℕ) (hM : ∀ g ∈ gs, legal g)
    (x1 x2 : List Bool) (hx1l : x1.length = n) (hx2l : x2.length = n)
    (hagree_xy : ∀ i < n, i ≠ k → x1.getD i false = x2.getD i false)
    (hdiff_xy : Circuit.eval ⟨gs, o⟩ x1 ≠ Circuit.eval ⟨gs, o⟩ x2)
    (z1 z2 : List Bool) (hz1l : z1.length = n) (hz2l : z2.length = n)
    (hz1k : z1.getD k false = val) (hz2k : z2.getD k false = val)
    (hdiff_zz : Circuit.eval ⟨gs, o⟩ z1 ≠ Circuit.eval ⟨gs, o⟩ z2) :
    let env0 : List (Bool ⊕ ℕ) := List.ofFn fun i : Fin n => if i.val = k then Sum.inl val else Sum.inr i.val
    binaryCost (rcCircuit n env0 gs o).1 + 1 ≤ binaryCost gs := by
  intro env0
  have hle_fold : binaryCost (gs.foldl (rcStep n) ([], env0)).1 ≤ binaryCost gs := by
    have := rcFold_binCost_le n gs ([], env0); simpa [binaryCost] using this
  have hbc_rc : binaryCost (rcCircuit n env0 gs o).1 = binaryCost (gs.foldl (rcStep n) ([], env0)).1 := by
    dsimp only [rcCircuit]
    cases (gs.foldl (rcStep n) ([], env0)).2.getD o (Sum.inl false) with
    | inr w' => rfl
    | inl b => cases b with
      | false => rfl
      | true => dsimp only; rw [binaryCost_append_one]; simp [isBinary]
  rw [hbc_rc]
  by_contra hlt
  have hzero : binaryCost ([] : List Gate) = 0 := rfl
  have heq_cost : binaryCost (gs.foldl (rcStep n) ([], env0)).1 = binaryCost ([] : List Gate) + binaryCost gs := by
    rw [hzero, Nat.zero_add]; omega
  cases hm : (gs.foldl (rcStep n) ([], env0)).2.getD o (Sum.inl false) with
  | inr w' =>
    have hinit : ∀ i w0, (([] : List Gate), env0).2.getD i (Sum.inl false) = Sum.inr w0 → x1.getD i false = x2.getD i false := by
      intro i w0 hiw
      by_cases hi : i < n
      · dsimp only at hiw
        rw [List.getD_eq_getElem env0 _ (by simp [env0, hi])] at hiw
        change (List.ofFn fun j : Fin n => if j.val = k then Sum.inl val else Sum.inr j.val)[i]'(by simp [hi]) = Sum.inr w0 at hiw
        rw [List.getElem_ofFn] at hiw
        by_cases hik : i = k
        · simp [hik] at hiw
        · exact hagree_xy i hi hik
      · dsimp only at hiw
        rw [List.getD_eq_default env0 _ (by simp [env0]; omega)] at hiw; cases hiw
    have hsame := rcFold_inr_agree n gs hM x1 x2 ([], env0) (by simp [env0, hx1l]) (by simp [env0, hx2l])
      heq_cost hinit o w' hm
    exact hdiff_xy hsame
  | inl b =>
    have hinit_z : ∀ (z : List Bool), z.length = n → z.getD k false = val →
        ∀ i, match (([] : List Gate), env0).2.getD i (Sum.inl false) with
          | Sum.inl b0 => z.getD i false = b0
          | Sum.inr w' => w' < n + ([] : List Gate).length ∧ z.getD i false = (([] : List Gate).foldl step z).getD w' false := by
      intro z hzl hzk i
      by_cases hi : i < n
      · dsimp only
        rw [List.getD_eq_getElem env0 _ (by simp [env0, hi])]
        change match (List.ofFn fun j : Fin n => if j.val = k then Sum.inl val else Sum.inr j.val)[i]'(by simp [hi]) with
          | Sum.inl b0 => z.getD i false = b0
          | Sum.inr w' => w' < n + 0 ∧ z.getD i false = z.getD w' false
        rw [List.getElem_ofFn]
        by_cases hik : i = k
        · subst hik; simp only [ite_true]; exact hzk
        · simp [hik, hi]
      · dsimp only
        rw [List.getD_eq_default env0 _ (by simp [env0]; omega)]
        exact List.getD_eq_default z false (by omega)
    have hz1 := (rcFold_eval_inv n gs z1 hz1l hM z1 ([], env0) (by simp [env0, hz1l]) (hinit_z z1 hz1l hz1k)).2 o
    have hz2 := (rcFold_eval_inv n gs z2 hz2l hM z2 ([], env0) (by simp [env0, hz2l]) (hinit_z z2 hz2l hz2k)).2 o
    rw [hm] at hz1 hz2
    dsimp only at hz1 hz2
    exact hdiff_zz (hz1.trans hz2.symm)

lemma rcStep_env_old_getD (nOut : ℕ) (st : List Gate × List (Bool ⊕ ℕ)) (g : Gate)
    (i : ℕ) (hi : i < st.2.length) :
    (rcStep nOut st g).2.getD i (Sum.inl false) = st.2.getD i (Sum.inl false) := by
  rcases st with ⟨out, env⟩
  dsimp only at hi ⊢
  have h1 : ∀ x : Bool ⊕ ℕ, (env ++ [x]).getD i (Sum.inl false) = env.getD i (Sum.inl false) := fun x => by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi]
    simp [List.getElem_append_left hi]
  cases h : g.op
  · simp only [rcStep, h]; split_ifs
    · exact h1 _
    · cases g.inputs.filterMap _ with | nil => exact h1 _ | cons a t => cases t <;> exact h1 _
  · simp only [rcStep, h]; split_ifs
    · exact h1 _
    · cases g.inputs.filterMap _ with | nil => exact h1 _ | cons a t => cases t <;> exact h1 _
  · simp only [rcStep, h]; cases g.inputs with
    | nil => exact h1 _
    | cons j _ => dsimp only; cases env.getD j (Sum.inl false) <;> exact h1 _
  · simp only [rcStep, h]; exact h1 _
  · simp only [rcStep, h]; exact h1 _

lemma rcStep_bin_keep (nOut : ℕ) (st : List Gate × List (Bool ⊕ ℕ)) (g : Gate)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or)
    (h2 : g.inputs.length = 2 ∧ ∀ j ∈ g.inputs, ∃ w', st.2.getD j (Sum.inl false) = Sum.inr w') :
    binaryCost (rcStep nOut st g).1 = binaryCost st.1 + 1 ∧
    ∃ w', (rcStep nOut st g).2.getD st.2.length (Sum.inl false) = Sum.inr w' := by
  rcases st with ⟨out, env⟩
  dsimp only at h2 ⊢
  obtain ⟨hl2, hall⟩ := h2
  rcases hins : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · simp [hins] at hl2
  · simp [hins] at hl2
  · obtain ⟨wa, hwa⟩ := hall a (by simp [hins])
    obtain ⟨wb, hwb⟩ := hall b (by simp [hins])
    rcases hop with hop | hop
    · simp only [rcStep, hop, hins, List.any_cons, List.any_nil, hwa, hwb, Bool.or_false, Bool.false_eq_true, ite_false,
        List.filterMap_cons, List.filterMap_nil]
      refine ⟨by rw [binaryCost_append_one]; simp [isBinary], nOut + out.length, ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp)]; simp
    · simp only [rcStep, hop, hins, List.any_cons, List.any_nil, hwa, hwb, Bool.or_false, Bool.false_eq_true, ite_false,
        List.filterMap_cons, List.filterMap_nil]
      refine ⟨by rw [binaryCost_append_one]; simp [isBinary], nOut + out.length, ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp)]; simp
  · simp [hins] at hl2

lemma rcStep_bin_drop (nOut : ℕ) (st : List Gate × List (Bool ⊕ ℕ)) (g : Gate)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (hcap : g.inputs.length ≤ 2)
    (hnot2 : ¬ (g.inputs.length = 2 ∧ ∀ j ∈ g.inputs, ∃ w', st.2.getD j (Sum.inl false) = Sum.inr w')) :
    binaryCost (rcStep nOut st g).1 = binaryCost st.1 := by
  rcases st with ⟨out, env⟩
  dsimp only at hnot2 ⊢
  rcases hins : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · rcases hop with hop | hop <;> simp [rcStep, hop, hins]
  · rcases hop with hop | hop
    · simp only [rcStep, hop, hins, List.any_cons, List.any_nil, Bool.or_false,
        List.filterMap_cons, List.filterMap_nil]
      cases env.getD a (Sum.inl false) with
      | inl bb => cases bb <;> rfl
      | inr wa => rfl
    · simp only [rcStep, hop, hins, List.any_cons, List.any_nil, Bool.or_false,
        List.filterMap_cons, List.filterMap_nil]
      cases env.getD a (Sum.inl false) with
      | inl bb => cases bb <;> rfl
      | inr wa => rfl
  · have hex : ∃ j ∈ ([a, b] : List ℕ), ∀ w', env.getD j (Sum.inl false) ≠ Sum.inr w' := by
      by_contra hno
      apply hnot2
      refine ⟨by simp [hins], ?_⟩
      intro j hj
      rw [hins] at hj
      by_contra hno2
      exact hno ⟨j, hj, fun w' hw' => hno2 ⟨w', hw'⟩⟩
    obtain ⟨j, hj, hnj⟩ := hex
    have hflt : (([a, b] : List ℕ).filterMap fun i => match env.getD i (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none).length < 2 := by
      apply list_filterMap_len_lt _ [a, b] j hj
      cases hm : env.getD j (Sum.inl false) with
      | inl _ => rfl
      | inr w' => exact absurd hm (hnj w')
    rcases hop with hop | hop
    · simp only [rcStep, hop, hins]
      split_ifs
      · rfl
      · cases hf : ([a, b] : List ℕ).filterMap (fun i => match env.getD i (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none) with
        | nil => rfl
        | cons u t =>
          cases t with
          | nil => rfl
          | cons v t2 => rw [hf] at hflt; simp at hflt
    · simp only [rcStep, hop, hins]
      split_ifs
      · rfl
      · cases hf : ([a, b] : List ℕ).filterMap (fun i => match env.getD i (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none) with
        | nil => rfl
        | cons u t =>
          cases t with
          | nil => rfl
          | cons v t2 => rw [hf] at hflt; simp at hflt
  · simp [hins] at hcap

lemma rcStep_bin_inr_no_kill (nOut : ℕ) (st : List Gate × List (Bool ⊕ ℕ)) (g : Gate)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or)
    (w' : ℕ) (hinr : (rcStep nOut st g).2.getD st.2.length (Sum.inl false) = Sum.inr w') :
    ∀ j ∈ g.inputs, ∀ b, st.2.getD j (Sum.inl false) = Sum.inl b →
      (g.op = GateOp.and → b = true) ∧ (g.op = GateOp.or → b = false) := by
  rcases st with ⟨out, env⟩
  dsimp only at hinr ⊢
  intro j hj b hjb
  rcases hop with hop | hop
  · refine ⟨(fun _ => ?_), (fun h => by rw [hop] at h; cases h)⟩
    cases b with
    | true => rfl
    | false =>
      exfalso
      have hany : g.inputs.any (fun i => match env.getD i (Sum.inl false) with | Sum.inl false => true | _ => false) = true :=
        List.any_eq_true.mpr ⟨j, hj, by rw [hjb]⟩
      simp only [rcStep, hop, hany, ite_true] at hinr
      rw [List.getD_eq_getElem _ _ (by simp)] at hinr
      simp at hinr
  · refine ⟨(fun h => by rw [hop] at h; cases h), (fun _ => ?_)⟩
    cases b with
    | false => rfl
    | true =>
      exfalso
      have hany : g.inputs.any (fun i => match env.getD i (Sum.inl false) with | Sum.inl true => true | _ => false) = true :=
        List.any_eq_true.mpr ⟨j, hj, by rw [hjb]⟩
      simp only [rcStep, hop, hany, ite_true] at hinr
      rw [List.getD_eq_getElem _ _ (by simp)] at hinr
      simp at hinr

lemma rcFold_two_elim_contra (nOut : ℕ) (gs : List Gate) (hM : ∀ g ∈ gs, legal g)
    (wx wy : List Bool) (stF stT : List Gate × List (Bool ⊕ ℕ))
    (hxlen : wx.length = stF.2.length) (hylen : wy.length = stF.2.length)
    (hlenFT : stT.2.length = stF.2.length)
    (hshape : ∀ i, (∃ b, stF.2.getD i (Sum.inl false) = Sum.inl b) ↔
                   (∃ b, stT.2.getD i (Sum.inl false) = Sum.inl b))
    (hagreeF : ∀ i w', stF.2.getD i (Sum.inl false) = Sum.inr w' → wx.getD i false = wy.getD i false)
    (hagreeT : ∀ i w', stT.2.getD i (Sum.inl false) = Sum.inr w' → wx.getD i false = wy.getD i false)
    (hsameInl : ∀ i b, stF.2.getD i (Sum.inl false) = Sum.inl b →
                       stT.2.getD i (Sum.inl false) = Sum.inl b →
                       wx.getD i false = b ∧ wy.getD i false = b)
    (hcostF : binaryCost (gs.foldl (rcStep nOut) stF).1 + 1 = binaryCost stF.1 + binaryCost gs)
    (hcostT : binaryCost (gs.foldl (rcStep nOut) stT).1 + 1 = binaryCost stT.1 + binaryCost gs) :
    (∀ i w', (gs.foldl (rcStep nOut) stF).2.getD i (Sum.inl false) = Sum.inr w' →
      (gs.foldl step wx).getD i false = (gs.foldl step wy).getD i false) ∨
    (∀ i w', (gs.foldl (rcStep nOut) stT).2.getD i (Sum.inl false) = Sum.inr w' →
      (gs.foldl step wx).getD i false = (gs.foldl step wy).getD i false) := by
  induction gs generalizing wx wy stF stT with
  | nil =>
    simp [binaryCost] at hcostF
  | cons g rest ih =>
    simp only [List.foldl_cons] at hcostF hcostT ⊢
    have hg := hM g List.mem_cons_self
    have hMrest : ∀ g' ∈ rest, legal g' := fun g' hg' => hM g' (List.mem_cons_of_mem _ hg')
    have hbc_cons : binaryCost (g :: rest) = binaryCost rest + (if isBinary g then 1 else 0) := by
      unfold binaryCost; rw [List.filter_cons]; cases isBinary g <;> simp
    have hshape_inr : ∀ i, (∃ w', stF.2.getD i (Sum.inl false) = Sum.inr w') ↔
                           (∃ w', stT.2.getD i (Sum.inl false) = Sum.inr w') := by
      intro i
      cases hF : stF.2.getD i (Sum.inl false) <;> cases hT : stT.2.getD i (Sum.inl false)
      · simp
      · exfalso; obtain ⟨b, hb⟩ := (hshape i).mp ⟨_, hF⟩; rw [hT] at hb; cases hb
      · exfalso; obtain ⟨b, hb⟩ := (hshape i).mpr ⟨_, hT⟩; rw [hF] at hb; cases hb
      · simp
    set stF' := rcStep nOut stF g with hstF'
    set stT' := rcStep nOut stT g with hstT'
    set wx' := step wx g with hwx'
    set wy' := step wy g with hwy'
    have hlenF' : stF'.2.length = stF.2.length + 1 := rcStep_env_len nOut stF g
    have hlenT' : stT'.2.length = stF.2.length + 1 := by rw [rcStep_env_len, hlenFT]
    have hxlen' : wx'.length = stF'.2.length := by rw [hwx', hlenF']; simp [step, hxlen]
    have hylen' : wy'.length = stF'.2.length := by rw [hwy', hlenF']; simp [step, hylen]
    have hget_old_x : ∀ i < stF.2.length, wx'.getD i false = wx.getD i false := fun i hi => by
      rw [hwx', List.getD_eq_getElem _ _ (by simp [step]; omega), List.getD_eq_getElem _ _ (by omega)]
      simp [step, List.getElem_append_left (by omega : i < wx.length)]
    have hget_old_y : ∀ i < stF.2.length, wy'.getD i false = wy.getD i false := fun i hi => by
      rw [hwy', List.getD_eq_getElem _ _ (by simp [step]; omega), List.getD_eq_getElem _ _ (by omega)]
      simp [step, List.getElem_append_left (by omega : i < wy.length)]
    have hget_last_x : wx'.getD stF.2.length false = g.op.eval (g.inputs.map fun j => wx.getD j false) := by
      rw [hwx', ← hxlen, List.getD_eq_getElem _ _ (by simp [step])]; simp [step]
    have hget_last_y : wy'.getD stF.2.length false = g.op.eval (g.inputs.map fun j => wy.getD j false) := by
      rw [hwy', ← hylen, List.getD_eq_getElem _ _ (by simp [step])]; simp [step]
    have hrc_oldF : ∀ i < stF.2.length, stF'.2.getD i (Sum.inl false) = stF.2.getD i (Sum.inl false) :=
      rcStep_env_old_getD nOut stF g
    have hrc_oldT : ∀ i < stF.2.length, stT'.2.getD i (Sum.inl false) = stT.2.getD i (Sum.inl false) := fun i hi =>
      rcStep_env_old_getD nOut stT g i (by omega)
    have hle_restF := rcFold_binCost_le nOut rest stF'
    have hle_restT := rcFold_binCost_le nOut rest stT'
    have hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := hg.1
    rcases hop with hop | hop | hop
    · have hbin : isBinary g = true := by simp [isBinary, hop]
      by_cases h2 : g.inputs.length = 2 ∧ ∀ j ∈ g.inputs, ∃ w', stF.2.getD j (Sum.inl false) = Sum.inr w'
      · have h2T : g.inputs.length = 2 ∧ ∀ j ∈ g.inputs, ∃ w', stT.2.getD j (Sum.inl false) = Sum.inr w' :=
          ⟨h2.1, fun j hj => (hshape_inr j).mp (h2.2 j hj)⟩
        obtain ⟨hcF, wF, hwF⟩ := rcStep_bin_keep nOut stF g (Or.inl hop) h2
        obtain ⟨hcT, wT, hwT⟩ := rcStep_bin_keep nOut stT g (Or.inl hop) h2T
        have hlast_eq : wx'.getD stF.2.length false = wy'.getD stF.2.length false := by
          rw [hget_last_x, hget_last_y]; congr 1; apply List.map_congr_left
          intro j hj; obtain ⟨w0, hw0⟩ := h2.2 j hj; exact hagreeF j w0 hw0
        apply ih hMrest wx' wy' stF' stT' hxlen' hylen' (by omega)
        · intro i
          by_cases hi : i < stF.2.length
          · rw [hrc_oldF i hi, hrc_oldT i hi]; exact hshape i
          · by_cases heq : i = stF.2.length
            · subst heq; rw [hwF, ← hlenFT, hwT]; simp
            · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
        · intro i w' hiw'
          by_cases hi : i < stF.2.length
          · rw [hrc_oldF i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeF i w' hiw'
          · by_cases heq : i = stF.2.length
            · subst heq; exact hlast_eq
            · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
        · intro i w' hiw'
          by_cases hi : i < stF.2.length
          · rw [hrc_oldT i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeT i w' hiw'
          · by_cases heq : i = stF.2.length
            · subst heq; exact hlast_eq
            · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
        · intro i b hF hT
          by_cases hi : i < stF.2.length
          · rw [hrc_oldF i hi] at hF; rw [hrc_oldT i hi] at hT
            rw [hget_old_x i hi, hget_old_y i hi]; exact hsameInl i b hF hT
          · by_cases heq : i = stF.2.length
            · subst heq; rw [hwF] at hF; cases hF
            · rw [List.getD_eq_default _ _ (by omega)] at hF
              cases hF
              exact ⟨List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)⟩
        · simp only [hbc_cons, hbin, ite_true] at hcostF; rw [← hstF'] at hcF; omega
        · simp only [hbc_cons, hbin, ite_true] at hcostT; rw [← hstT'] at hcT; omega
      · have hnot2T : ¬ (g.inputs.length = 2 ∧ ∀ j ∈ g.inputs, ∃ w', stT.2.getD j (Sum.inl false) = Sum.inr w') :=
          fun h2T => h2 ⟨h2T.1, fun j hj => (hshape_inr j).mpr (h2T.2 j hj)⟩
        have hcF := rcStep_bin_drop nOut stF g (Or.inl hop) hg.2 h2
        have hcT := rcStep_bin_drop nOut stT g (Or.inl hop) hg.2 hnot2T
        have hrestF : binaryCost (rest.foldl (rcStep nOut) stF').1 = binaryCost stF'.1 + binaryCost rest := by
          simp only [hbc_cons, hbin, ite_true] at hcostF; rw [← hstF'] at hcF; omega
        have hrestT : binaryCost (rest.foldl (rcStep nOut) stT').1 = binaryCost stT'.1 + binaryCost rest := by
          simp only [hbc_cons, hbin, ite_true] at hcostT; rw [← hstT'] at hcT; omega
        cases hlastF : stF'.2.getD stF.2.length (Sum.inl false) with
        | inl bf =>
          left
          refine rcFold_inr_agree nOut rest hMrest wx' wy' stF' hxlen' hylen' hrestF ?_
          intro i w' hiw'
          by_cases hi : i < stF.2.length
          · rw [hrc_oldF i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeF i w' hiw'
          · by_cases heq : i = stF.2.length
            · subst heq; rw [hlastF] at hiw'; cases hiw'
            · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
        | inr wF =>
          cases hlastT : stT'.2.getD stF.2.length (Sum.inl false) with
          | inl bt =>
            right
            refine rcFold_inr_agree nOut rest hMrest wx' wy' stT' (by omega) (by omega) hrestT ?_
            intro i w' hiw'
            by_cases hi : i < stF.2.length
            · rw [hrc_oldT i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeT i w' hiw'
            · by_cases heq : i = stF.2.length
              · subst heq; rw [hlastT] at hiw'; cases hiw'
              · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
          | inr wT =>
            left
            have hlast_eq : wx'.getD stF.2.length false = wy'.getD stF.2.length false := by
              rw [hget_last_x, hget_last_y]; congr 1; apply List.map_congr_left
              intro j hj
              cases hjF : stF.2.getD j (Sum.inl false) with
              | inr w0 => exact hagreeF j w0 hjF
              | inl bF =>
                obtain ⟨bT, hjT⟩ := (hshape j).mp ⟨bF, hjF⟩
                have hbF : bF = true := (rcStep_bin_inr_no_kill nOut stF g (Or.inl hop) wF hlastF j hj bF hjF).1 hop
                have hbT : bT = true := (rcStep_bin_inr_no_kill nOut stT g (Or.inl hop) wT (by rw [hlenFT]; exact hlastT) j hj bT hjT).1 hop
                subst hbF; subst hbT
                have hxy := hsameInl j true hjF hjT
                exact hxy.1.trans hxy.2.symm
            refine rcFold_inr_agree nOut rest hMrest wx' wy' stF' hxlen' hylen' hrestF ?_
            intro i w' hiw'
            by_cases hi : i < stF.2.length
            · rw [hrc_oldF i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeF i w' hiw'
            · by_cases heq : i = stF.2.length
              · subst heq; exact hlast_eq
              · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
    · have hbin : isBinary g = true := by simp [isBinary, hop]
      by_cases h2 : g.inputs.length = 2 ∧ ∀ j ∈ g.inputs, ∃ w', stF.2.getD j (Sum.inl false) = Sum.inr w'
      · have h2T : g.inputs.length = 2 ∧ ∀ j ∈ g.inputs, ∃ w', stT.2.getD j (Sum.inl false) = Sum.inr w' :=
          ⟨h2.1, fun j hj => (hshape_inr j).mp (h2.2 j hj)⟩
        obtain ⟨hcF, wF, hwF⟩ := rcStep_bin_keep nOut stF g (Or.inr hop) h2
        obtain ⟨hcT, wT, hwT⟩ := rcStep_bin_keep nOut stT g (Or.inr hop) h2T
        have hlast_eq : wx'.getD stF.2.length false = wy'.getD stF.2.length false := by
          rw [hget_last_x, hget_last_y]; congr 1; apply List.map_congr_left
          intro j hj; obtain ⟨w0, hw0⟩ := h2.2 j hj; exact hagreeF j w0 hw0
        apply ih hMrest wx' wy' stF' stT' hxlen' hylen' (by omega)
        · intro i
          by_cases hi : i < stF.2.length
          · rw [hrc_oldF i hi, hrc_oldT i hi]; exact hshape i
          · by_cases heq : i = stF.2.length
            · subst heq; rw [hwF, ← hlenFT, hwT]; simp
            · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
        · intro i w' hiw'
          by_cases hi : i < stF.2.length
          · rw [hrc_oldF i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeF i w' hiw'
          · by_cases heq : i = stF.2.length
            · subst heq; exact hlast_eq
            · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
        · intro i w' hiw'
          by_cases hi : i < stF.2.length
          · rw [hrc_oldT i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeT i w' hiw'
          · by_cases heq : i = stF.2.length
            · subst heq; exact hlast_eq
            · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
        · intro i b hF hT
          by_cases hi : i < stF.2.length
          · rw [hrc_oldF i hi] at hF; rw [hrc_oldT i hi] at hT
            rw [hget_old_x i hi, hget_old_y i hi]; exact hsameInl i b hF hT
          · by_cases heq : i = stF.2.length
            · subst heq; rw [hwF] at hF; cases hF
            · rw [List.getD_eq_default _ _ (by omega)] at hF
              cases hF
              exact ⟨List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)⟩
        · simp only [hbc_cons, hbin, ite_true] at hcostF; rw [← hstF'] at hcF; omega
        · simp only [hbc_cons, hbin, ite_true] at hcostT; rw [← hstT'] at hcT; omega
      · have hnot2T : ¬ (g.inputs.length = 2 ∧ ∀ j ∈ g.inputs, ∃ w', stT.2.getD j (Sum.inl false) = Sum.inr w') :=
          fun h2T => h2 ⟨h2T.1, fun j hj => (hshape_inr j).mpr (h2T.2 j hj)⟩
        have hcF := rcStep_bin_drop nOut stF g (Or.inr hop) hg.2 h2
        have hcT := rcStep_bin_drop nOut stT g (Or.inr hop) hg.2 hnot2T
        have hrestF : binaryCost (rest.foldl (rcStep nOut) stF').1 = binaryCost stF'.1 + binaryCost rest := by
          simp only [hbc_cons, hbin, ite_true] at hcostF; rw [← hstF'] at hcF; omega
        have hrestT : binaryCost (rest.foldl (rcStep nOut) stT').1 = binaryCost stT'.1 + binaryCost rest := by
          simp only [hbc_cons, hbin, ite_true] at hcostT; rw [← hstT'] at hcT; omega
        cases hlastF : stF'.2.getD stF.2.length (Sum.inl false) with
        | inl bf =>
          left
          refine rcFold_inr_agree nOut rest hMrest wx' wy' stF' hxlen' hylen' hrestF ?_
          intro i w' hiw'
          by_cases hi : i < stF.2.length
          · rw [hrc_oldF i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeF i w' hiw'
          · by_cases heq : i = stF.2.length
            · subst heq; rw [hlastF] at hiw'; cases hiw'
            · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
        | inr wF =>
          cases hlastT : stT'.2.getD stF.2.length (Sum.inl false) with
          | inl bt =>
            right
            refine rcFold_inr_agree nOut rest hMrest wx' wy' stT' (by omega) (by omega) hrestT ?_
            intro i w' hiw'
            by_cases hi : i < stF.2.length
            · rw [hrc_oldT i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeT i w' hiw'
            · by_cases heq : i = stF.2.length
              · subst heq; rw [hlastT] at hiw'; cases hiw'
              · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
          | inr wT =>
            left
            have hlast_eq : wx'.getD stF.2.length false = wy'.getD stF.2.length false := by
              rw [hget_last_x, hget_last_y]; congr 1; apply List.map_congr_left
              intro j hj
              cases hjF : stF.2.getD j (Sum.inl false) with
              | inr w0 => exact hagreeF j w0 hjF
              | inl bF =>
                obtain ⟨bT, hjT⟩ := (hshape j).mp ⟨bF, hjF⟩
                have hbF : bF = false := (rcStep_bin_inr_no_kill nOut stF g (Or.inr hop) wF hlastF j hj bF hjF).2 hop
                have hbT : bT = false := (rcStep_bin_inr_no_kill nOut stT g (Or.inr hop) wT (by rw [hlenFT]; exact hlastT) j hj bT hjT).2 hop
                subst hbF; subst hbT
                have hxy := hsameInl j false hjF hjT
                exact hxy.1.trans hxy.2.symm
            refine rcFold_inr_agree nOut rest hMrest wx' wy' stF' hxlen' hylen' hrestF ?_
            intro i w' hiw'
            by_cases hi : i < stF.2.length
            · rw [hrc_oldF i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeF i w' hiw'
            · by_cases heq : i = stF.2.length
              · subst heq; exact hlast_eq
              · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
    · have hbin : isBinary g = false := by simp [isBinary, hop]
      have hcF : binaryCost stF'.1 = binaryCost stF.1 := by
        rw [hstF']
        simp only [rcStep, hop]
        cases g.inputs with
        | nil => rfl
        | cons j _ =>
          dsimp only
          cases stF.2.getD j (Sum.inl false) with
          | inl _ => rfl
          | inr _ => dsimp only; rw [binaryCost_append_one]; simp [isBinary]
      have hcT : binaryCost stT'.1 = binaryCost stT.1 := by
        rw [hstT']
        simp only [rcStep, hop]
        cases g.inputs with
        | nil => rfl
        | cons j _ =>
          dsimp only
          cases stT.2.getD j (Sum.inl false) with
          | inl _ => rfl
          | inr _ => dsimp only; rw [binaryCost_append_one]; simp [isBinary]
      have hlast_cases :
          ((∃ b, stF'.2.getD stF.2.length (Sum.inl false) = Sum.inl b) ↔
           (∃ b, stT'.2.getD stF.2.length (Sum.inl false) = Sum.inl b)) ∧
          ((∃ w', stF'.2.getD stF.2.length (Sum.inl false) = Sum.inr w') →
            wx'.getD stF.2.length false = wy'.getD stF.2.length false) ∧
          (∀ b, stF'.2.getD stF.2.length (Sum.inl false) = Sum.inl b →
                stT'.2.getD stF.2.length (Sum.inl false) = Sum.inl b →
                wx'.getD stF.2.length false = b ∧ wy'.getD stF.2.length false = b) := by
        cases hgi : g.inputs with
        | nil =>
          have hlF : stF'.2.getD stF.2.length (Sum.inl false) = Sum.inl true := by
            rw [hstF']; simp only [rcStep, hop, hgi]
            rw [List.getD_eq_getElem _ _ (by simp)]; simp
          have hlT : stT'.2.getD stF.2.length (Sum.inl false) = Sum.inl true := by
            rw [hstT']; simp only [rcStep, hop, hgi]
            rw [← hlenFT, List.getD_eq_getElem _ _ (by simp)]; simp
          rw [hlF, hlT]
          refine ⟨(by simp), (fun ⟨_, h⟩ => by cases h), (fun b hb _ => ?_)⟩
          cases hb
          rw [hget_last_x, hget_last_y, hop, hgi]
          exact ⟨rfl, rfl⟩
        | cons j _ =>
          cases hjF : stF.2.getD j (Sum.inl false) with
          | inl bF =>
            obtain ⟨bT, hjT⟩ := (hshape j).mp ⟨bF, hjF⟩
            have hlF : stF'.2.getD stF.2.length (Sum.inl false) = Sum.inl (!bF) := by
              rw [hstF']; simp only [rcStep, hop, hgi, hjF]
              rw [List.getD_eq_getElem _ _ (by simp)]; simp
            have hlT : stT'.2.getD stF.2.length (Sum.inl false) = Sum.inl (!bT) := by
              rw [hstT']; simp only [rcStep, hop, hgi, hjT]
              rw [← hlenFT, List.getD_eq_getElem _ _ (by simp)]; simp
            rw [hlF, hlT]
            refine ⟨(by simp), (fun ⟨_, h⟩ => by cases h), (fun b hbF hbT => ?_)⟩
            have he1 : (!bF) = b := Sum.inl.inj hbF
            have he2 : (!bT) = b := Sum.inl.inj hbT
            have hbt : bF = bT := by
              have he : (!bF) = (!bT) := he1.trans he2.symm
              cases bF <;> cases bT <;> first | rfl | cases he
            subst hbt
            have hxy := hsameInl j bF hjF hjT
            rw [hget_last_x, hget_last_y, hop, hgi]
            simp only [GateOp.eval, List.map_cons, List.headD_cons, hxy.1, hxy.2, he1, and_self]
          | inr wF =>
            obtain ⟨wT, hjT⟩ := (hshape_inr j).mp ⟨wF, hjF⟩
            have hlF : stF'.2.getD stF.2.length (Sum.inl false) = Sum.inr (nOut + stF.1.length) := by
              rw [hstF']; simp only [rcStep, hop, hgi, hjF]
              rw [List.getD_eq_getElem _ _ (by simp)]; simp
            have hlT : stT'.2.getD stF.2.length (Sum.inl false) = Sum.inr (nOut + stT.1.length) := by
              rw [hstT']; simp only [rcStep, hop, hgi, hjT]
              rw [← hlenFT, List.getD_eq_getElem _ _ (by simp)]; simp
            rw [hlF, hlT]
            refine ⟨(by simp), (fun _ => ?_), (fun _ h _ => by cases h)⟩
            rw [hget_last_x, hget_last_y, hop, hgi]
            simp only [GateOp.eval, List.map_cons, List.headD_cons, hagreeF j wF hjF]
      apply ih hMrest wx' wy' stF' stT' hxlen' hylen' (by omega)
      · intro i
        by_cases hi : i < stF.2.length
        · rw [hrc_oldF i hi, hrc_oldT i hi]; exact hshape i
        · by_cases heq : i = stF.2.length
          · subst heq; exact hlast_cases.1
          · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      · intro i w' hiw'
        by_cases hi : i < stF.2.length
        · rw [hrc_oldF i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeF i w' hiw'
        · by_cases heq : i = stF.2.length
          · subst heq; exact hlast_cases.2.1 ⟨w', hiw'⟩
          · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
      · intro i w' hiw'
        by_cases hi : i < stF.2.length
        · rw [hrc_oldT i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeT i w' hiw'
        · by_cases heq : i = stF.2.length
          · subst heq
            have hF_inr : ∃ w0, stF'.2.getD stF.2.length (Sum.inl false) = Sum.inr w0 := by
              cases hF : stF'.2.getD stF.2.length (Sum.inl false) with
              | inr w0 => exact ⟨w0, rfl⟩
              | inl b0 =>
                exfalso; obtain ⟨b1, hb1⟩ := hlast_cases.1.mp ⟨b0, hF⟩
                rw [hiw'] at hb1; cases hb1
            exact hlast_cases.2.1 hF_inr
          · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
      · intro i b hF hT
        by_cases hi : i < stF.2.length
        · rw [hrc_oldF i hi] at hF; rw [hrc_oldT i hi] at hT
          rw [hget_old_x i hi, hget_old_y i hi]; exact hsameInl i b hF hT
        · by_cases heq : i = stF.2.length
          · subst heq; exact hlast_cases.2.2 b hF hT
          · rw [List.getD_eq_default _ _ (by omega)] at hF
            cases hF
            exact ⟨List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)⟩
      · simp only [hbc_cons, hbin, Bool.false_eq_true, ite_false, Nat.add_zero] at hcostF; omega
      · simp only [hbc_cons, hbin, Bool.false_eq_true, ite_false, Nat.add_zero] at hcostT; omega

lemma rcCircuit_binCost_two_elim (n k : ℕ) (hk : k < n) (gs : List Gate) (o : ℕ) (hM : ∀ g ∈ gs, legal g)
    (x1 x2 : List Bool) (hx1l : x1.length = n) (hx2l : x2.length = n)
    (hagree_xy : ∀ i < n, i ≠ k → x1.getD i false = x2.getD i false)
    (hdiff_xy : Circuit.eval ⟨gs, o⟩ x1 ≠ Circuit.eval ⟨gs, o⟩ x2)
    (z1 z2 : List Bool) (hz1l : z1.length = n) (hz2l : z2.length = n)
    (hz1k : z1.getD k false = false) (hz2k : z2.getD k false = false)
    (hdiff_zz : Circuit.eval ⟨gs, o⟩ z1 ≠ Circuit.eval ⟨gs, o⟩ z2)
    (w1 w2 : List Bool) (hw1l : w1.length = n) (hw2l : w2.length = n)
    (hw1k : w1.getD k false = true) (hw2k : w2.getD k false = true)
    (hdiff_ww : Circuit.eval ⟨gs, o⟩ w1 ≠ Circuit.eval ⟨gs, o⟩ w2) :
    ∃ val : Bool,
      let env0 : List (Bool ⊕ ℕ) := List.ofFn fun i : Fin n => if i.val = k then Sum.inl val else Sum.inr i.val
      binaryCost (rcCircuit n env0 gs o).1 + 2 ≤ binaryCost gs := by
  let envF : List (Bool ⊕ ℕ) := List.ofFn fun i : Fin n => if i.val = k then Sum.inl false else Sum.inr i.val
  let envT : List (Bool ⊕ ℕ) := List.ofFn fun i : Fin n => if i.val = k then Sum.inl true else Sum.inr i.val
  have hltF : binaryCost (rcCircuit n envF gs o).1 + 1 ≤ binaryCost gs :=
    rcCircuit_binCost_lt n k hk false gs o hM x1 x2 hx1l hx2l hagree_xy hdiff_xy z1 z2 hz1l hz2l hz1k hz2k hdiff_zz
  have hltT : binaryCost (rcCircuit n envT gs o).1 + 1 ≤ binaryCost gs :=
    rcCircuit_binCost_lt n k hk true gs o hM x1 x2 hx1l hx2l hagree_xy hdiff_xy w1 w2 hw1l hw2l hw1k hw2k hdiff_ww
  by_cases h2F : binaryCost (rcCircuit n envF gs o).1 + 2 ≤ binaryCost gs
  · exact ⟨false, h2F⟩
  by_cases h2T : binaryCost (rcCircuit n envT gs o).1 + 2 ≤ binaryCost gs
  · exact ⟨true, h2T⟩
  exfalso
  have hbc_rc : ∀ env : List (Bool ⊕ ℕ),
      binaryCost (rcCircuit n env gs o).1 = binaryCost (gs.foldl (rcStep n) ([], env)).1 := fun env => by
    dsimp only [rcCircuit]
    cases (gs.foldl (rcStep n) ([], env)).2.getD o (Sum.inl false) with
    | inr w' => rfl
    | inl b => cases b with
      | false => rfl
      | true => dsimp only; rw [binaryCost_append_one]; simp [isBinary]
  have hcostF : binaryCost (gs.foldl (rcStep n) ([], envF)).1 + 1 = binaryCost ([] : List Gate) + binaryCost gs := by
    have h0 : binaryCost ([] : List Gate) = 0 := rfl
    rw [← hbc_rc envF, h0, Nat.zero_add]; omega
  have hcostT : binaryCost (gs.foldl (rcStep n) ([], envT)).1 + 1 = binaryCost ([] : List Gate) + binaryCost gs := by
    have h0 : binaryCost ([] : List Gate) = 0 := rfl
    rw [← hbc_rc envT, h0, Nat.zero_add]; omega
  have henv_at : ∀ (val : Bool) (i : ℕ),
      (List.ofFn fun j : Fin n => if j.val = k then Sum.inl val else Sum.inr j.val).getD i (Sum.inl false) =
        if i < n then (if i = k then Sum.inl val else Sum.inr i) else Sum.inl false := fun val i => by
    by_cases hi : i < n
    · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]; simp [hi]
    · rw [List.getD_eq_default _ _ (by simp; omega)]; simp [hi]
  have hcontra := rcFold_two_elim_contra n gs hM x1 x2 ([], envF) ([], envT)
    (by simp [envF, hx1l]) (by simp [envF, hx2l]) (by simp [envF, envT])
    (by intro i; dsimp only; rw [henv_at false i, henv_at true i]; split_ifs <;> simp)
    (by intro i w' hiw'; dsimp only at hiw'; rw [henv_at false i] at hiw'
        by_cases hi : i < n
        · simp only [hi, ite_true] at hiw'
          by_cases hik : i = k
          · simp [hik] at hiw'
          · exact hagree_xy i hi hik
        · simp [hi] at hiw')
    (by intro i w' hiw'; dsimp only at hiw'; rw [henv_at true i] at hiw'
        by_cases hi : i < n
        · simp only [hi, ite_true] at hiw'
          by_cases hik : i = k
          · simp [hik] at hiw'
          · exact hagree_xy i hi hik
        · simp [hi] at hiw')
    (by intro i b hF hT; dsimp only at hF hT; rw [henv_at false i] at hF; rw [henv_at true i] at hT
        by_cases hi : i < n
        · simp only [hi, ite_true] at hF hT
          by_cases hik : i = k
          · simp only [hik, ite_true] at hF hT; cases hF; cases hT
          · simp [hik] at hF
        · simp only [hi, ite_false] at hF; cases hF
          exact ⟨List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)⟩)
    hcostF hcostT
  have hinit_val : ∀ (val : Bool) (z : List Bool), z.length = n → z.getD k false = val →
      ∀ i, match (([] : List Gate), List.ofFn fun j : Fin n => if j.val = k then Sum.inl val else Sum.inr j.val).2.getD i (Sum.inl false) with
        | Sum.inl b0 => z.getD i false = b0
        | Sum.inr w' => w' < n + ([] : List Gate).length ∧ z.getD i false = (([] : List Gate).foldl step z).getD w' false := by
    intro val z hzl hzk i
    dsimp only; rw [henv_at val i]
    by_cases hi : i < n
    · simp only [hi, ite_true]
      by_cases hik : i = k
      · subst hik; simp only [ite_true]; exact hzk
      · simp [hik, hi]
    · simp only [hi, ite_false]
      exact List.getD_eq_default z false (by omega)
  rcases hcontra with hF_ag | hT_ag
  · cases hm : (gs.foldl (rcStep n) ([], envF)).2.getD o (Sum.inl false) with
    | inr w' => exact hdiff_xy (hF_ag o w' hm)
    | inl b =>
      have hz1 := (rcFold_eval_inv n gs z1 hz1l hM z1 ([], envF) (by simp [envF, hz1l]) (hinit_val false z1 hz1l hz1k)).2 o
      have hz2 := (rcFold_eval_inv n gs z2 hz2l hM z2 ([], envF) (by simp [envF, hz2l]) (hinit_val false z2 hz2l hz2k)).2 o
      rw [hm] at hz1 hz2; dsimp only at hz1 hz2
      exact hdiff_zz (hz1.trans hz2.symm)
  · cases hm : (gs.foldl (rcStep n) ([], envT)).2.getD o (Sum.inl false) with
    | inr w' => exact hdiff_xy (hT_ag o w' hm)
    | inl b =>
      have hw1 := (rcFold_eval_inv n gs w1 hw1l hM w1 ([], envT) (by simp [envT, hw1l]) (hinit_val true w1 hw1l hw1k)).2 o
      have hw2 := (rcFold_eval_inv n gs w2 hw2l hM w2 ([], envT) (by simp [envT, hw2l]) (hinit_val true w2 hw2l hw2k)).2 o
      rw [hm] at hw1 hw2; dsimp only at hw1 hw2
      exact hdiff_ww (hw1.trans hw2.symm)

lemma val_read {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    (List.ofFn f).getD i.val false = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn]

def pinEnv (p : Fin 8) (v : Bool) : List (Bool ⊕ ℕ) :=
  List.ofFn fun i : Fin 8 => if i.val=p.val then Sum.inl v else Sum.inr i.val

lemma pin_eval (p : Fin 8) (v : Bool) (gs : List Gate) (o : ℕ) (hg : ∀ z ∈ gs, legal z) (x : Fin 8 → Bool) :
    let c := rcCircuit 8 (pinEnv p v) gs o
    Circuit.eval ⟨c.1,c.2⟩ (List.ofFn x) = Circuit.eval ⟨gs,o⟩ (List.ofFn (Function.update x p v)) := by
  intro c
  have hp := rcCircuit_props 8 8 (pinEnv p v) (by simp [pinEnv]) gs o hg
  apply hp.2.2 _ _ (by simp) (by simp)
  intro i hi
  unfold pinEnv
  rw [List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_ofFn]
  by_cases hh : i = p.val
  · subst i
    simp only [ite_true]
    rw [val_read, Function.update_self]
  · simp only [hh, ite_false]
    refine ⟨hi, ?_⟩
    rw [val_read (Function.update x p v) ⟨i,hi⟩,val_read x ⟨i,hi⟩]
    exact Function.update_of_ne (fun e => hh (congrArg Fin.val e)) _ _

lemma map_eval {n : ℕ} (π : Fin 8 → Fin n) (gs : List Gate) (o : ℕ) (hg : ∀ z ∈ gs, legal z) (x : Fin n → Bool) :
    let e : List (Bool ⊕ ℕ) := List.ofFn fun i : Fin 8 => Sum.inr (π i).val
    let c := rcCircuit n e gs o
    Circuit.eval ⟨c.1,c.2⟩ (List.ofFn x) = Circuit.eval ⟨gs,o⟩ (List.ofFn (x ∘ π)) := by
  intro e c
  have hp := rcCircuit_props 8 n e (by simp [e]) gs o hg
  apply hp.2.2 _ _ (by simp) (by simp)
  intro i hi
  rw [List.getD_eq_getElem e _ (by simpa [e] using hi)]
  dsimp only [e]
  rw [List.getElem_ofFn]
  refine ⟨(π ⟨i,hi⟩).isLt,?_⟩
  rw [val_read (x ∘ π) ⟨i,hi⟩,val_read x (π ⟨i,hi⟩)]
  rfl

def PFn := (Fin 8 → Bool) → Bool
def BL (f : PFn) (k : ℕ) := ∀ (gs : List Gate) (o : ℕ), (∀ z ∈ gs, legal z) →
  (∀ x : Fin 8 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = f x) → k ≤ binaryCost gs

def probe (r : ℕ) (i : Fin 8) : Bool := r.testBit i.val
def flipTest (f : PFn) (p : Fin 8) (r t : ℕ) : Prop :=
  (∀ i : Fin 8, i ≠ p → probe r i = probe t i) ∧ f (probe r) ≠ f (probe t)
def varyTest (f : PFn) (p : Fin 8) (v : Bool) (r t : ℕ) : Prop :=
  probe r p=v ∧ probe t p=v ∧ f (probe r) ≠ f (probe t)
lemma rawAgree (p : Fin 8) (r t : ℕ) (h : ∀ i : Fin 8, i ≠ p → probe r i = probe t i) :
    ∀ i < 8, i ≠ p.val → (List.ofFn (probe r)).getD i false = (List.ofFn (probe t)).getD i false := by
  intro i hi hne
  rw [val_read (probe r) ⟨i,hi⟩,val_read (probe t) ⟨i,hi⟩]
  exact h ⟨i,hi⟩ (fun e => hne (congrArg Fin.val e))
lemma rawVal (r : ℕ) (p : Fin 8) : (List.ofFn (probe r)).getD p.val false = probe r p := val_read _ _

lemma one {f g k} (p : Fin 8) (v : Bool) (r t u w : ℕ) (hd : flipTest f p r t)
    (hv : varyTest f p v u w) (eq : ∀ x, f (Function.update x p v) = g x) (child : BL g k) : BL f (k+1) := by
  intro gs o hg hc
  have sav := rcCircuit_binCost_lt 8 p.val p.isLt v gs o hg
    (List.ofFn (probe r)) (List.ofFn (probe t)) (by simp) (by simp) (rawAgree p r t hd.1)
    (by rw [hc,hc]; exact hd.2)
    (List.ofFn (probe u)) (List.ofFn (probe w)) (by simp) (by simp)
    ((rawVal u p).trans hv.1) ((rawVal w p).trans hv.2.1) (by rw [hc,hc]; exact hv.2.2)
  let c := rcCircuit 8 (pinEnv p v) gs o
  have ch := child c.1 c.2 (rcCircuit_props 8 8 (pinEnv p v) (by simp [pinEnv]) gs o hg).1
    (fun x => (pin_eval p v gs o hg x).trans ((hc _).trans (eq x)))
  change binaryCost c.1 + 1 ≤ binaryCost gs at sav
  omega

lemma two {f g₀ g₁ k} (p : Fin 8) (r t u w u' w' : ℕ) (hd : flipTest f p r t)
    (hv : varyTest f p false u w) (hw : varyTest f p true u' w')
    (e0 : ∀ x, f (Function.update x p false) = g₀ x) (e1 : ∀ x, f (Function.update x p true) = g₁ x)
    (child0 : BL g₀ k) (child1 : BL g₁ k) : BL f (k+2) := by
  intro gs o hg hc
  obtain ⟨v,sav⟩ := rcCircuit_binCost_two_elim 8 p.val p.isLt gs o hg
    (List.ofFn (probe r)) (List.ofFn (probe t)) (by simp) (by simp) (rawAgree p r t hd.1)
    (by rw [hc,hc]; exact hd.2)
    (List.ofFn (probe u)) (List.ofFn (probe w)) (by simp) (by simp)
    ((rawVal u p).trans hv.1) ((rawVal w p).trans hv.2.1) (by rw [hc,hc]; exact hv.2.2)
    (List.ofFn (probe u')) (List.ofFn (probe w')) (by simp) (by simp)
    ((rawVal u' p).trans hw.1) ((rawVal w' p).trans hw.2.1) (by rw [hc,hc]; exact hw.2.2)
  let c := rcCircuit 8 (pinEnv p v) gs o
  change binaryCost c.1 + 2 ≤ binaryCost gs at sav
  have ok := (rcCircuit_props 8 8 (pinEnv p v) (by simp [pinEnv]) gs o hg).1
  have he (x) := (pin_eval p v gs o hg x).trans (hc _)
  cases v
  · have ch := child0 _ _ ok (fun x => (he x).trans (e0 x))
    dsimp only [c] at sav
    omega
  · have ch := child1 _ _ ok (fun x => (he x).trans (e1 x))
    dsimp only [c] at sav
    omega

end RecCore
open RecCore
theorem fromLeafK4 (gs : List Gate) (o : ℕ) (hg : ∀ z ∈ gs, RecCore.legal z)
    (hc : ∀ x : Fin 4 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = LeafK4.F x) :
    7 ≤ RecCore.binaryCost gs := by
  have L := LeafK4.actualBound gs o hg hc
  have eg (ls : List Gate) : LeafK4.countBinary ls = RecCore.binaryCost ls := by
    induction ls with
    | nil => rfl
    | cons g l ih =>
      cases g with
      | mk op ins =>
        cases op <;> simp [LeafK4.countBinary,LeafK4.isNot,RecCore.binaryCost,RecCore.isBinary,List.filter_cons] at ih ⊢ <;> omega
  exact (eg gs) ▸ L
end PEqualNP.Outside.L_meta_121044_aux

namespace PEqualNP.Outside.L_meta_121044_aux.Upper
open PEqualNP.CircuitLowerBounds

private def edges : List ℕ :=
  [0, 4, 1, 4, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7,
    3, 7, 4, 7, 6, 7]

def target (x : Fin 8 → Bool) : Bool :=
  decide (∃ i < edges.length / 2,
    (List.ofFn x).getD (edges.getD (2 * i) 0) false = true ∧
    (List.ofFn x).getD (edges.getD (2 * i + 1) 0) false = true)

def witness : List Gate := [
  ⟨.or, [0, 1]⟩,
  ⟨.or, [8, 6]⟩,
  ⟨.or, [4, 7]⟩,
  ⟨.and, [9, 10]⟩,
  ⟨.or, [8, 4]⟩,
  ⟨.or, [12, 2]⟩,
  ⟨.or, [6, 7]⟩,
  ⟨.and, [13, 14]⟩,
  ⟨.or, [2, 3]⟩,
  ⟨.or, [5, 7]⟩,
  ⟨.and, [16, 17]⟩,
  ⟨.or, [11, 15]⟩,
  ⟨.or, [19, 18]⟩]

theorem witness_good :
    ∀ g ∈ witness, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  simp [witness]

theorem witness_length : witness.length = 13 := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem witness_correct :
    ∀ x : Fin 8 → Bool, Circuit.eval ⟨witness, 20⟩ (List.ofFn x) = target x := by
  decide +kernel

end PEqualNP.Outside.L_meta_121044_aux.Upper

namespace PEqualNP.Outside.L_meta_121044_aux

open PEqualNP.CircuitLowerBounds
open RecCore

def clique8 (x : Fin 8 → Bool) : Bool :=
  (x 0 && x 4) || (x 0 && x 6) || (x 0 && x 7) ||
  (x 4 && x 6) || (x 4 && x 7) || (x 6 && x 7)

def withoutFive (x : Fin 8 → Bool) : Bool := clique8 x || (x 3 && x 7)

def withFive (x : Fin 8 → Bool) : Bool := clique8 x || x 3

def tail8 (x : Fin 8 → Bool) : Bool := withoutFive x || (x 3 && x 5)

def withoutOne (x : Fin 8 → Bool) : Bool :=
  tail8 x || (x 2 && x 5) || (x 2 && x 6) || (x 2 && x 7)

def target8 (x : Fin 8 → Bool) : Bool :=
  withoutOne x || (x 1 && x 4) || (x 1 && x 6) || (x 1 && x 7)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem lowerClique8 : BL clique8 7 := by
  intro gs o hg hc
  let π : Fin 8 → Fin 4 := ![0, 0, 0, 0, 1, 0, 2, 3]
  let env : List (Bool ⊕ ℕ) := List.ofFn fun i : Fin 8 => Sum.inr (π i).val
  let c := rcCircuit 4 env gs o
  have props := rcCircuit_props 8 4 env (by simp [env]) gs o hg
  have eq : ∀ x : Fin 4 → Bool, clique8 (x ∘ π) = LeafK4.F x := by decide +kernel
  have child := fromLeafK4 c.1 c.2 props.1
    (fun x => (map_eval π gs o hg x).trans ((hc _).trans (eq x)))
  exact child.trans props.2.1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem lowerWithoutFive : BL withoutFive 8 := by
  exact one 3 false 128 136 0 17 (by unfold flipTest; decide +kernel)
    (by unfold varyTest; decide +kernel) (by decide +kernel) lowerClique8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem lowerWithFive : BL withFive 8 := by
  exact one 3 false 0 8 0 17 (by unfold flipTest; decide +kernel)
    (by unfold varyTest; decide +kernel) (by decide +kernel) lowerClique8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem lowerTail8 : BL tail8 10 := by
  exact two 5 8 40 0 17 32 49 (by unfold flipTest; decide +kernel)
    (by unfold varyTest; decide +kernel) (by unfold varyTest; decide +kernel)
    (by decide +kernel) (by decide +kernel) lowerWithoutFive lowerWithFive

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem lowerWithoutOne : BL withoutOne 11 := by
  exact one 2 false 32 36 0 17 (by unfold flipTest; decide +kernel)
    (by unfold varyTest; decide +kernel) (by decide +kernel) lowerTail8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem lowerTarget : BL target8 12 := by
  exact one 1 false 16 18 0 17 (by unfold flipTest; decide +kernel)
    (by unfold varyTest; decide +kernel) (by decide +kernel) lowerWithoutOne

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem target_matches (x : Fin 8 → Bool) : Upper.target x = target8 x := by
  revert x
  decide +kernel

end PEqualNP.Outside.L_meta_121044_aux

open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_meta_121044_aux in
theorem PEqualNP.Outside.L_meta_121044 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o fit _ computes
  change ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Upper.target x at computes
  change ∃ (gs : List Gate) (out : ℕ),
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
    gs.length ≤ gates.length ∧
    ∀ x : Fin 8 → Bool, Circuit.eval ⟨gs, out⟩ (List.ofFn x) = Upper.target x
  by_cases present : ∃ g ∈ gates, g.op = GateOp.not
  · have lower : 12 ≤ RecCore.binaryCost gates :=
      lowerTarget gates o fit (fun x => (computes x).trans (target_matches x))
    obtain ⟨g, hg, hn⟩ := present
    have paidEq : gates.countP RecCore.isBinary = RecCore.binaryCost gates :=
      List.countP_eq_length_filter
    have uncounted : gates.countP RecCore.isBinary < gates.length := by
      by_contra! h
      have eq := Nat.le_antisymm List.countP_le_length h
      have all := List.countP_eq_length.mp eq g hg
      simp [RecCore.isBinary, hn] at all
    have large : Upper.witness.length ≤ gates.length := by
      rw [Upper.witness_length]
      omega
    exact ⟨Upper.witness, 20, Upper.witness_good, large, Upper.witness_correct⟩
  · refine ⟨gates, o, ?_, le_rfl, computes⟩
    intro g hg
    obtain ⟨op, arity⟩ := fit g hg
    rcases op with ha | ho | hn
    · exact ⟨Or.inl ha, arity⟩
    · exact ⟨Or.inr ho, arity⟩
    · exact False.elim (present ⟨g, hg, hn⟩)
