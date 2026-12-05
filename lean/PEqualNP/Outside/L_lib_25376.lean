import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25376

open PEqualNP.UniformTemplate

private def toggle (f : ℕ → ℕ) (e : ℕ) : ℕ → ℕ :=
  fun j => if j = e then 1 - f j else f j

private def edgeParity (inc : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (v : ℕ) : ℕ :=
  (f (inc v 0) + f (inc v 1) + f (inc v 2) + f (inc v 3)) % 2

private theorem incidence_ends {nb ne : ℕ} {inc : ℕ → ℕ → ℕ}
    (hcard : ∀ e, e < ne →
      ((Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = e)).card = 2)
    {e d u i j : ℕ} (he : e < ne) (hd : d < nb) (hu : u < nb) (hdu : d ≠ u)
    (hi : i < 4) (hj : j < 4) (hdi : inc d i = e) (huj : inc u j = e) :
    ∀ v k, v < nb → k < 4 →
      (inc v k = e ↔ (v = d ∧ k = i) ∨ (v = u ∧ k = j)) := by
  let E := (Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = e)
  let P : Finset (ℕ × ℕ) := {(d, i), (u, j)}
  have hne : (d, i) ≠ (u, j) := fun h => hdu (congrArg Prod.fst h)
  have hp : P.card = 2 := Finset.card_pair hne
  have hPE : P ⊆ E := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · simp [E, Finset.mem_product, hd, hi, hdi]
    · simp [E, Finset.mem_product, hu, hj, huj]
  have hE : P = E := Finset.eq_of_subset_of_card_le hPE (by rw [hp]; exact (hcard e he).le)
  intro v k hv hk
  have hmem : (v, k) ∈ E ↔ inc v k = e := by
    simp [E, Finset.mem_product, hv, hk]
  rw [← hmem, ← hE]
  simp [P]

private theorem toggle_bit {f : ℕ → ℕ} (hf : ∀ k, f k < 2) (e : ℕ) (k : ℕ) :
    toggle f e k < 2 := by
  unfold toggle
  split <;> have := hf k <;> omega

private theorem edgeParity_toggle_at {inc : ℕ → ℕ → ℕ} {f : ℕ → ℕ} {v i e : ℕ}
    (hf : ∀ k, f k < 2) (hi : i < 4)
    (hocc : ∀ k, k < 4 → (inc v k = e ↔ k = i)) :
    edgeParity inc (toggle f e) v = 1 - edgeParity inc f v := by
  have h0 := hocc 0 (by decide)
  have h1 := hocc 1 (by decide)
  have h2 := hocc 2 (by decide)
  have h3 := hocc 3 (by decide)
  have hf0 := hf (inc v 0)
  have hf1 := hf (inc v 1)
  have hf2 := hf (inc v 2)
  have hf3 := hf (inc v 3)
  unfold edgeParity toggle
  interval_cases i <;> simp [h0, h1, h2, h3] <;> omega

private theorem edgeParity_toggle {nb : ℕ} {inc : ℕ → ℕ → ℕ} {f : ℕ → ℕ}
    {d u i j e v : ℕ} (hf : ∀ k, f k < 2) (hdu : d ≠ u) (hi : i < 4) (hj : j < 4)
    (hv : v < nb)
    (hocc : ∀ v k, v < nb → k < 4 →
      (inc v k = e ↔ (v = d ∧ k = i) ∨ (v = u ∧ k = j))) :
    edgeParity inc (toggle f e) v =
      if v = d ∨ v = u then 1 - edgeParity inc f v else edgeParity inc f v := by
  by_cases hvd : v = d
  · subst v
    rw [ite_eq_left (Or.inl rfl)]
    exact edgeParity_toggle_at hf hi (fun k hk => by simpa [hdu] using hocc d k hv hk)
  by_cases hvu : v = u
  · subst v
    rw [ite_eq_left (Or.inr rfl)]
    exact edgeParity_toggle_at hf hj (fun k hk => by simpa [hvd] using hocc u k hv hk)
  have havoids (k : ℕ) (hk : k < 4) : inc v k ≠ e := by
    simpa [hvd, hvu] using hocc v k hv hk
  simp [edgeParity, toggle, hvd, hvu, havoids 0 (by decide), havoids 1 (by decide),
    havoids 2 (by decide), havoids 3 (by decide)]

private theorem defect_move {nb : ℕ} {inc : ℕ → ℕ → ℕ} {f : ℕ → ℕ}
    {w0 d u i j e : ℕ} (hf : ∀ k, f k < 2) (hdu : d ≠ u) (hi : i < 4) (hj : j < 4)
    (hocc : ∀ v k, v < nb → k < 4 →
      (inc v k = e ↔ (v = d ∧ k = i) ∨ (v = u ∧ k = j)))
    (hpar : ∀ v, v < nb → edgeParity inc f v =
      ((if v = w0 then 1 else 0) + (if v = d then 1 else 0)) % 2) :
    ∀ v, v < nb → edgeParity inc (toggle f e) v =
      ((if v = w0 then 1 else 0) + (if v = u then 1 else 0)) % 2 := by
  intro v hv
  rw [edgeParity_toggle hf hdu hi hj hv hocc, hpar v hv]
  by_cases hvd : v = d <;> by_cases hvu : v = u <;> by_cases hvw : v = w0 <;>
    simp_all

private theorem find_unblocked (S : Finset ℕ) (r a : ℕ) (blocks : ℕ → ℕ → Prop)
    (hr : r ≤ S.card) (ha : 1 ≤ a) (har : a ≤ r)
    (hUnique : ∀ j, 1 ≤ j → j ≤ r → j ≠ a →
      ∀ u ∈ S, ∀ v ∈ S, blocks j u → blocks j v → u = v) :
    ∃ u ∈ S, ∀ j, 1 ≤ j → j ≤ r → j ≠ a → ¬ blocks j u := by
  classical
  let slots := (Finset.Icc 1 r).erase a
  let blockedBy (j : ℕ) : ℕ := if h : ∃ u ∈ S, blocks j u then Classical.choose h else 0
  have haMem : a ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨ha, har⟩
  have hSlots : slots.card = r - 1 := by
    simp [slots, Finset.card_erase_of_mem haMem]
  by_contra hUnblocked
  have hSubset : S ⊆ slots.image blockedBy := by
    intro u hu
    have hBlocked : ∃ j, 1 ≤ j ∧ j ≤ r ∧ j ≠ a ∧ blocks j u := by
      by_contra hNone
      exact hUnblocked ⟨u, hu, fun j hj hjr hja hb => hNone ⟨j, hj, hjr, hja, hb⟩⟩
    obtain ⟨j, hj, hjr, hja, hb⟩ := hBlocked
    have hExists : ∃ v ∈ S, blocks j v := ⟨u, hu, hb⟩
    apply Finset.mem_image.mpr
    refine ⟨j, Finset.mem_erase.mpr ⟨hja, Finset.mem_Icc.mpr ⟨hj, hjr⟩⟩, ?_⟩
    unfold blockedBy
    rw [dite_eq_left hExists]
    exact hUnique j hj hjr hja _ (Classical.choose_spec hExists).1 _ hu
      (Classical.choose_spec hExists).2 hb
  have hCard : S.card ≤ slots.card := (Finset.card_le_card hSubset).trans Finset.card_image_le
  omega

open scoped Classical in
private theorem find_escape {r nb ne d L : ℕ} {inc : ℕ → ℕ → ℕ}
    (hinc : ∀ v i, v < nb → i < 4 → inc v i < ne)
    (hcard : ∀ e, e < ne →
      ((Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = e)).card = 2)
    (hdeg : ∀ v, v < nb → r ≤ ((Finset.range nb).filter (fun u => u ≠ v ∧
      ∃ i, i < 4 ∧ ∃ j, j < 4 ∧ inc v i = inc u j)).card)
    (hd : d < nb) (coord : ℕ → ℕ) {a : ℕ} (ha : 1 ≤ a) (har : a ≤ r) :
    ∃ u i j, u < nb ∧ u ≠ d ∧ i < 4 ∧ j < 4 ∧ inc d i = inc u j ∧
      ∀ k, 1 ≤ k → k ≤ r → k ≠ a →
        (coord k < L → coord k / 2 ≠ inc d i) ∧
          (L ≤ coord k → (coord k - L) / 8 ≠ u) := by
  classical
  let S := (Finset.range nb).filter (fun u => u ≠ d ∧
    ∃ i, i < 4 ∧ ∃ j, j < 4 ∧ inc d i = inc u j)
  let blocks (k u : ℕ) : Prop :=
    (coord k < L ∧ ∃ i, i < 4 ∧ ∃ j, j < 4 ∧
      inc d i = coord k / 2 ∧ inc u j = coord k / 2) ∨
      (L ≤ coord k ∧ (coord k - L) / 8 = u)
  have hUnique (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ r) (_ : k ≠ a)
      (u : ℕ) (hu : u ∈ S) (v : ℕ) (hv : v ∈ S)
      (hbu : blocks k u) (hbv : blocks k v) : u = v := by
    simp only [S, Finset.mem_filter, Finset.mem_range] at hu hv
    rcases hu with ⟨hu, hud, _⟩
    rcases hv with ⟨hv, hvd, _⟩
    rcases hbu with ⟨hsmall, i, hi, j, hj, hdi, huj⟩ | ⟨hbig, heu⟩
    · rcases hbv with ⟨_, _, _, j', hj', _, hvj'⟩ | ⟨hbig, _⟩
      · have he : coord k / 2 < ne := hdi ▸ hinc d i hd hi
        have hends := incidence_ends hcard he hd hu hud.symm hi hj hdi huj
        rcases (hends v j' hv hj').mp hvj' with ⟨hvd', _⟩ | ⟨hvu, _⟩
        · exact (hvd hvd').elim
        · exact hvu.symm
      · omega
    · rcases hbv with ⟨hsmall, _⟩ | ⟨_, hev⟩
      · omega
      · exact heu.symm.trans hev
  obtain ⟨u, hu, hUnblocked⟩ := PEqualNP.Outside.L_lib_25376.find_unblocked S r a blocks (hdeg d hd) ha har hUnique
  simp only [S, Finset.mem_filter, Finset.mem_range] at hu
  obtain ⟨hu, hud, i, hi, j, hj, heq⟩ := hu
  refine ⟨u, i, j, hu, hud, hi, hj, heq, ?_⟩
  intro k hk hkr hka
  have hNoBlock := hUnblocked k hk hkr hka
  constructor
  · intro hsmall he
    exact hNoBlock (Or.inl ⟨hsmall, i, hi, j, hj, he.symm, heq.symm.trans he.symm⟩)
  · intro hbig hEq
    exact hNoBlock (Or.inr ⟨hbig, hEq⟩)

private def flip (a k : ℕ) : ℕ := (a + k) % 2

private theorem flip_lt (a k : ℕ) : flip a k < 2 := Nat.mod_lt _ (by decide)

private theorem flip_twice {a : ℕ} (ha : a < 2) (k : ℕ) : flip (flip a k) k = a := by
  unfold flip
  omega

private theorem flip_eq_iff {a b : ℕ} (ha : a < 2) (hb : b < 2) (k : ℕ) :
    flip a k = flip b k ↔ a = b := by
  constructor
  · intro h
    simpa only [flip_twice ha, flip_twice hb] using congrArg (fun x => flip x k) h
  · intro h
    rw [h]

private def block (L x : ℕ) : ℕ := (x - L) / 8
private def half (L x : ℕ) : ℕ := (x - L) / 4 % 2
private def bitA (L x : ℕ) : ℕ := (x - L) / 2 % 2
private def bitB (L x : ℕ) : ℕ := (x - L) % 2

private def transport (L : ℕ) (inc : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x < L then
    2 * (x / 2) + flip (x % 2) (f (x / 2))
  else
    L + 8 * block L x + 4 * half L x +
      2 * flip (bitA L x) (f (inc (block L x) (2 * half L x))) +
      flip (bitB L x) (f (inc (block L x) (2 * half L x + 1)))

private theorem transport_outer {L x : ℕ} (hx : x < L) (inc : ℕ → ℕ → ℕ) (f : ℕ → ℕ) :
    transport L inc f x = 2 * (x / 2) + flip (x % 2) (f (x / 2)) := by
  simp [transport, hx]

private theorem transport_inner {L x : ℕ} (hx : L ≤ x) (inc : ℕ → ℕ → ℕ) (f : ℕ → ℕ) :
    transport L inc f x = L + 8 * block L x + 4 * half L x +
      2 * flip (bitA L x) (f (inc (block L x) (2 * half L x))) +
      flip (bitB L x) (f (inc (block L x) (2 * half L x + 1))) := by
  simp [transport, Nat.not_lt.mpr hx]

private theorem outer_fields {ne x : ℕ} (hx : x < 2 * ne)
    (inc : ℕ → ℕ → ℕ) (f : ℕ → ℕ) :
    transport (2 * ne) inc f x < 2 * ne ∧
    transport (2 * ne) inc f x / 2 = x / 2 ∧
    transport (2 * ne) inc f x % 2 = flip (x % 2) (f (x / 2)) := by
  rw [transport_outer hx]
  have hbit := flip_lt (x % 2) (f (x / 2))
  omega

private theorem half_lt (L x : ℕ) : half L x < 2 := Nat.mod_lt _ (by decide)
private theorem bitA_lt (L x : ℕ) : bitA L x < 2 := Nat.mod_lt _ (by decide)
private theorem bitB_lt (L x : ℕ) : bitB L x < 2 := Nat.mod_lt _ (by decide)

private theorem inner_fields {L x : ℕ} (hx : L ≤ x)
    (inc : ℕ → ℕ → ℕ) (f : ℕ → ℕ) :
    L ≤ transport L inc f x ∧
    block L (transport L inc f x) = block L x ∧
    half L (transport L inc f x) = half L x ∧
    bitA L (transport L inc f x) = flip (bitA L x) (f (inc (block L x) (2 * half L x))) ∧
    bitB L (transport L inc f x) = flip (bitB L x) (f (inc (block L x) (2 * half L x + 1))) := by
  rw [transport_inner hx]
  have hhalf := half_lt L x
  have ha := flip_lt (bitA L x) (f (inc (block L x) (2 * half L x)))
  have hb := flip_lt (bitB L x) (f (inc (block L x) (2 * half L x + 1)))
  unfold block half bitA bitB at *
  omega

private theorem transport_lt {ne nb x : ℕ} (hx : x < 2 * ne + 8 * nb)
    (inc : ℕ → ℕ → ℕ) (f : ℕ → ℕ) :
    transport (2 * ne) inc f x < 2 * ne + 8 * nb := by
  by_cases h : x < 2 * ne
  · have hh := (outer_fields h inc f).1
    omega
  · obtain ⟨hL, hblk, _⟩ := inner_fields (Nat.le_of_not_gt h) inc f
    unfold block at hblk
    omega

private theorem transport_twice {ne : ℕ} (inc : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (x : ℕ) :
    transport (2 * ne) inc f (transport (2 * ne) inc f x) = x := by
  by_cases hx : x < 2 * ne
  · obtain ⟨hy, hq, hr⟩ := outer_fields hx inc f
    have hm : x % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [transport_outer hy, hq, hr, flip_twice hm]
    omega
  · have hx' : 2 * ne ≤ x := Nat.le_of_not_gt hx
    obtain ⟨hy, hv, hs, ha, hb⟩ := inner_fields hx' inc f
    rw [transport_inner hy, hv, hs, ha, hb, flip_twice (bitA_lt (2 * ne) x),
      flip_twice (bitB_lt (2 * ne) x)]
    unfold block half bitA bitB
    omega

private theorem transport_injective {ne : ℕ} (inc : ℕ → ℕ → ℕ) (f : ℕ → ℕ) :
    Function.Injective (transport (2 * ne) inc f) :=
  Function.Involutive.injective (fun x => transport_twice inc f x)

private theorem transport_agrees (L : ℕ) (inc : ℕ → ℕ → ℕ) (f g : ℕ → ℕ) (x : ℕ)
    (ho : x < L → f (x / 2) = g (x / 2))
    (hi : L ≤ x → f (inc (block L x) (2 * half L x)) = g (inc (block L x) (2 * half L x)) ∧
      f (inc (block L x) (2 * half L x + 1)) = g (inc (block L x) (2 * half L x + 1))) :
    transport L inc f x = transport L inc g x := by
  by_cases h : x < L
  · rw [transport_outer h, transport_outer h, ho h]
  · have h' : L ≤ x := Nat.le_of_not_gt h
    obtain ⟨ha, hb⟩ := hi h'
    rw [transport_inner h', transport_inner h', ha, hb]

private def portAdj (L : ℕ) (inc : ℕ → ℕ → ℕ) (x y : ℕ) : Prop :=
  (inc (block L y) (2 * half L y) = x / 2 ∧ x % 2 = bitA L y) ∨
  (inc (block L y) (2 * half L y + 1) = x / 2 ∧ x % 2 = bitB L y)

private def insideAdj (L : ℕ) (c : ℕ → ℕ) (x y : ℕ) : Prop :=
  (half L x = half L y ∧ bitB L x = bitB L y ∧ bitA L x ≠ bitA L y) ∨
  (half L x ≠ half L y ∧ (bitA L x + bitB L x + bitA L y + bitB L y + c (block L x)) % 2 = 1)

private def graphAdj (L nb : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ) (x y : ℕ) : Prop :=
  (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
  (x < L ∧ L ≤ y ∧ block L y < nb ∧ portAdj L inc x y) ∨
  (y < L ∧ L ≤ x ∧ block L x < nb ∧ portAdj L inc y x) ∨
  (L ≤ x ∧ L ≤ y ∧ block L x = block L y ∧ block L x < nb ∧ insideAdj L c x y)

private theorem port_flip (f : ℕ → ℕ) (u v : ℕ) {a b : ℕ} (ha : a < 2) (hb : b < 2) :
    (u = v ∧ flip a (f v) = flip b (f u)) ↔ (u = v ∧ a = b) := by
  by_cases h : u = v
  · subst v
    simp [flip_eq_iff ha hb]
  · simp [h]

private theorem transported_port {ne x y : ℕ} (hx : x < 2 * ne) (hy : 2 * ne ≤ y)
    (inc : ℕ → ℕ → ℕ) (f : ℕ → ℕ) :
    portAdj (2 * ne) inc (transport (2 * ne) inc f x) (transport (2 * ne) inc f y) ↔
    portAdj (2 * ne) inc x y := by
  obtain ⟨_, he, hbit⟩ := outer_fields hx inc f
  obtain ⟨_, hv, hs, ha, hb⟩ := inner_fields hy inc f
  have hm : x % 2 < 2 := Nat.mod_lt _ (by decide)
  simp only [portAdj, he, hbit, hv, hs, ha, hb]
  exact or_congr (port_flip f _ _ hm (bitA_lt _ _)) (port_flip f _ _ hm (bitB_lt _ _))

private def tweak (w0 : ℕ) (c : ℕ → ℕ) (v : ℕ) : ℕ :=
  c v + (if v = w0 then 1 else 0)

private theorem parity_from_ports (inc : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (v s t : ℕ)
    (hs : s < 2) (ht : t < 2) (hst : s ≠ t) :
    (f (inc v (2 * s)) + f (inc v (2 * s + 1)) +
      f (inc v (2 * t)) + f (inc v (2 * t + 1))) % 2 = edgeParity inc f v := by
  have hs' : s = 0 ∨ s = 1 := by omega
  have ht' : t = 0 ∨ t = 1 := by omega
  rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl
  · exact (hst rfl).elim
  · rfl
  · simp [edgeParity, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  · exact (hst rfl).elim

private theorem parity_after_flips (a b a' b' i j k l c t : ℕ)
    (ht : (i + j + k + l) % 2 = t % 2) :
    (flip a i + flip b j + flip a' k + flip b' l + (c + t)) % 2 =
      (a + b + a' + b' + c) % 2 := by
  unfold flip
  omega

private theorem transported_inside {L x y w0 : ℕ} (hx : L ≤ x) (hy : L ≤ y)
    (hxy : block L x = block L y) (inc : ℕ → ℕ → ℕ) (f c : ℕ → ℕ)
    (hpar : edgeParity inc f (block L x) = (if block L x = w0 then 1 else 0) % 2) :
    insideAdj L (tweak w0 c) (transport L inc f x) (transport L inc f y) ↔ insideAdj L c x y := by
  obtain ⟨_, vx, sx, ax, bx⟩ := inner_fields hx inc f
  obtain ⟨_, _, sy, ay, byy⟩ := inner_fields hy inc f
  simp only [insideAdj, vx, sx, ax, bx, sy, ay, byy, ← hxy]
  by_cases hs : half L x = half L y
  · simp [hs, flip_eq_iff (bitA_lt L x) (bitA_lt L y), flip_eq_iff (bitB_lt L x) (bitB_lt L y)]
  · have hport := parity_from_ports inc f (block L x) (half L x) (half L y)
        (half_lt L x) (half_lt L y) hs
    rw [hpar] at hport
    have heq := parity_after_flips (bitA L x) (bitB L x) (bitA L y) (bitB L y)
      (f (inc (block L x) (2 * half L x))) (f (inc (block L x) (2 * half L x + 1)))
      (f (inc (block L x) (2 * half L y))) (f (inc (block L x) (2 * half L y + 1)))
      (c (block L x)) (if block L x = w0 then 1 else 0) hport
    simp [hs, tweak, heq]

private def avoids (L d x : ℕ) : Prop := x < L ∨ block L x ≠ d

private theorem transport_avoids {ne d x : ℕ} (inc : ℕ → ℕ → ℕ) (f : ℕ → ℕ) :
    avoids (2 * ne) d (transport (2 * ne) inc f x) ↔ avoids (2 * ne) d x := by
  by_cases hx : x < 2 * ne
  · simp [avoids, hx, (outer_fields hx inc f).1]
  · obtain ⟨hy, hv, _⟩ := inner_fields (Nat.le_of_not_gt hx) inc f
    simp [avoids, hx, Nat.not_lt.mpr hy, hv]

private theorem transported_adj {ne nb x y w0 d : ℕ}
    (inc : ℕ → ℕ → ℕ) (f c : ℕ → ℕ)
    (hx : x < 2 * ne + 8 * nb) (_hy : y < 2 * ne + 8 * nb)
    (hax : avoids (2 * ne) d x)
    (hpar : ∀ v, v < nb → edgeParity inc f v =
      ((if v = w0 then 1 else 0) + (if v = d then 1 else 0)) % 2) :
    graphAdj (2 * ne) nb inc (tweak w0 c)
        (transport (2 * ne) inc f x) (transport (2 * ne) inc f y) ↔
      graphAdj (2 * ne) nb inc c x y := by
  by_cases xo : x < 2 * ne
  · obtain ⟨xm, xe, _⟩ := outer_fields xo inc f
    by_cases yo : y < 2 * ne
    · obtain ⟨ym, ye, _⟩ := outer_fields yo inc f
      have hne : (transport (2 * ne) inc f x ≠ transport (2 * ne) inc f y) ↔ x ≠ y :=
        not_congr (transport_injective inc f).eq_iff
      simp [graphAdj, xo, yo, xm, ym, Nat.not_le.mpr xo, Nat.not_le.mpr yo,
        Nat.not_le.mpr xm, Nat.not_le.mpr ym, xe, ye, hne]
    · have yi : 2 * ne ≤ y := Nat.le_of_not_gt yo
      obtain ⟨ym, yv, _⟩ := inner_fields yi inc f
      simp [graphAdj, xo, yo, xm, yi, ym, Nat.not_le.mpr xo, Nat.not_le.mpr xm,
        Nat.not_lt.mpr ym, yv, transported_port xo yi inc f]
  · have xi : 2 * ne ≤ x := Nat.le_of_not_gt xo
    obtain ⟨xm, xv, _⟩ := inner_fields xi inc f
    by_cases yo : y < 2 * ne
    · obtain ⟨ym, _, _⟩ := outer_fields yo inc f
      simp [graphAdj, xo, yo, xm, xi, ym, Nat.not_le.mpr yo, Nat.not_le.mpr ym,
        Nat.not_lt.mpr xm, xv, transported_port yo xi inc f]
    · have yi : 2 * ne ≤ y := Nat.le_of_not_gt yo
      obtain ⟨ym, yv, _⟩ := inner_fields yi inc f
      by_cases he : block (2 * ne) x = block (2 * ne) y
      · have hv : block (2 * ne) x < nb := by
          unfold block
          omega
        have hd : block (2 * ne) x ≠ d := by
          simpa [avoids, xo] using hax
        have hh := hpar _ hv
        have hh' : edgeParity inc f (block (2 * ne) x) = (if block (2 * ne) x = w0 then 1 else 0) % 2 := by
          simpa [hd] using hh
        simp [graphAdj, xo, yo, xi, yi, xm, ym, Nat.not_lt.mpr xm, Nat.not_lt.mpr ym,
          xv, yv, he, transported_inside xi yi he inc f c hh']
      · simp [graphAdj, xo, yo, xi, yi, xm, ym, Nat.not_lt.mpr xm, Nat.not_lt.mpr ym, xv, yv, he]

private theorem dig_lt {n t a : Nat} (hn : 0 < n) : dig n t a < n :=
  Nat.mod_lt _ hn

private theorem dig_zero (n a : Nat) : dig n 0 a = 0 := by
  simp [dig]

private theorem digit_pow_mul (n : Nat) {a : Nat} (ha : 1 ≤ a) :
    n ^ (a - 1) * n = n ^ a := by
  rw [← Nat.pow_add_one, show a - 1 + 1 = a by omega]

private theorem dig_as_mod {n t a : Nat} (ha : 1 ≤ a) :
    dig n t a = t % (n ^ a) / (n ^ (a - 1)) := by
  unfold dig
  rw [← digit_pow_mul n ha, Nat.mod_mul_right_div_self]

private theorem setDig_decompose {n t a v : Nat} (ha : 1 ≤ a) :
    setDig n t a v = t % (n ^ (a - 1)) + n ^ (a - 1) * v + n ^ a * (t / n ^ a) := by
  let place := n ^ (a - 1)
  have hpow : place * n = n ^ a := digit_pow_mul n ha
  have hdiv : dig n t a + n * (t / n ^ a) = t / place := by
    change t / place % n + n * (t / n ^ a) = t / place
    rw [← hpow, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]
  have ht : t % place + place * dig n t a + n ^ a * (t / n ^ a) = t := by
    calc
      _ = t % place + place * (dig n t a + n * (t / n ^ a)) := by
        simp only [← hpow, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
      _ = t := by rw [hdiv, Nat.mod_add_div]
  change t - dig n t a * place + v * place =
    t % place + place * v + n ^ a * (t / n ^ a)
  rw [Nat.mul_comm (dig n t a) place, Nat.mul_comm v place]
  omega

private theorem replacement_low_lt {n t a v : Nat} (ha : 1 ≤ a) (hv : v < n) :
    t % (n ^ (a - 1)) + n ^ (a - 1) * v < n ^ a := by
  let place := n ^ (a - 1)
  have hp : 0 < place := Nat.pow_pos (Nat.zero_lt_of_lt hv)
  calc
    t % place + place * v < place + place * v :=
      Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    _ = place * (v + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ place * n := Nat.mul_le_mul_left _ hv
    _ = n ^ a := digit_pow_mul n ha

private theorem setDig_low_mod {n t a v : Nat} (ha : 1 ≤ a) :
    setDig n t a v % (n ^ (a - 1)) = t % (n ^ (a - 1)) := by
  rw [setDig_decompose ha, ← digit_pow_mul n ha, Nat.mul_assoc,
    Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_mod]

private theorem setDig_high_div {n t a v : Nat} (ha : 1 ≤ a) (hv : v < n) :
    setDig n t a v / n ^ a = t / n ^ a := by
  rw [setDig_decompose ha, Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.zero_lt_of_lt hv)),
    Nat.div_eq_of_lt (replacement_low_lt ha hv), Nat.zero_add]

private theorem dig_set_self {n t a v : Nat} (ha : 1 ≤ a) (hv : v < n) :
    dig n (setDig n t a v) a = v := by
  have hp : 0 < n ^ (a - 1) := Nat.pow_pos (Nat.zero_lt_of_lt hv)
  rw [dig_as_mod ha, setDig_decompose ha, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (replacement_low_lt ha hv), Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt (Nat.mod_lt _ hp), Nat.zero_add]

private theorem dig_set_ne {n t a b v : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a ≠ b) (hv : v < n) : dig n (setDig n t a v) b = dig n t b := by
  rcases Nat.lt_or_gt_of_ne hab with hab | hba
  · unfold dig
    rw [show b - 1 = a + (b - 1 - a) by omega, Nat.pow_add]
    simp only [← Nat.div_div_eq_div_mul, setDig_high_div ha hv]
  · have hdvd : n ^ b ∣ n ^ (a - 1) := Nat.pow_dvd_pow n (by omega)
    simp only [dig_as_mod hb]
    rw [← Nat.mod_mod_of_dvd (setDig n t a v) hdvd,
      ← Nat.mod_mod_of_dvd t hdvd, setDig_low_mod ha]

private theorem setDig_lt {n t r a v : Nat} (ht : t < n ^ r) (ha : 1 ≤ a) (har : a ≤ r)
    (hv : v < n) : setDig n t a v < n ^ r := by
  have hp : 0 < n ^ a := Nat.pow_pos (Nat.zero_lt_of_lt hv)
  have hpow : n ^ (r - a) * n ^ a = n ^ r := by
    rw [← Nat.pow_add, show r - a + a = r by omega]
  rw [← hpow, ← Nat.div_lt_iff_lt_mul hp, setDig_high_div ha hv, Nat.div_lt_iff_lt_mul hp,
    hpow]
  exact ht

open scoped Classical in
private theorem prepare_response {r nb ne w0 d : ℕ} {inc : ℕ → ℕ → ℕ} {f : ℕ → ℕ}
    (hinc : ∀ v i, v < nb → i < 4 → inc v i < ne)
    (hcard : ∀ e, e < ne →
      ((Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = e)).card = 2)
    (hdeg : ∀ v, v < nb → r ≤ ((Finset.range nb).filter (fun u => u ≠ v ∧
      ∃ i, i < 4 ∧ ∃ j, j < 4 ∧ inc v i = inc u j)).card)
    (hd : d < nb) (hf : ∀ k, f k < 2)
    (hpar : ∀ v, v < nb → edgeParity inc f v =
      ((if v = w0 then 1 else 0) + (if v = d then 1 else 0)) % 2)
    (coord : ℕ → ℕ)
    (hcoord : ∀ k, 1 ≤ k → k ≤ r → coord k < 2 * ne + 8 * nb)
    (hSafe : ∀ k, 1 ≤ k → k ≤ r → avoids (2 * ne) d (coord k))
    {a z : ℕ} (ha : 1 ≤ a) (har : a ≤ r) :
    ∃ d' f', d' < nb ∧ (∀ k, f' k < 2) ∧
      (∀ v, v < nb → edgeParity inc f' v =
        ((if v = w0 then 1 else 0) + (if v = d' then 1 else 0)) % 2) ∧
      avoids (2 * ne) d' z ∧
      ∀ k, 1 ≤ k → k ≤ r → k ≠ a →
        avoids (2 * ne) d' (coord k) ∧
        transport (2 * ne) inc f' (coord k) = transport (2 * ne) inc f (coord k) := by
  classical
  by_cases hz : avoids (2 * ne) d z
  · refine ⟨d, f, hd, hf, hpar, hz, ?_⟩
    intro k hk hkr _
    exact ⟨hSafe k hk hkr, rfl⟩
  · have hzd : block (2 * ne) z = d := by
      by_contra hn
      exact hz (Or.inr hn)
    obtain ⟨u, i, j, hu, hud, hi, hj, heq, hkeep⟩ :=
      find_escape (L := 2 * ne) hinc hcard hdeg hd coord ha har
    have hends := incidence_ends hcard (hinc d i hd hi) hd hu hud.symm hi hj rfl heq.symm
    refine ⟨u, toggle f (inc d i), hu, toggle_bit hf _, defect_move hf hud.symm hi hj hends hpar,
      ?_, ?_⟩
    · exact Or.inr (fun hzu => hud (hzu.symm.trans hzd))
    · intro k hk hkr hka
      obtain ⟨hout, hin⟩ := hkeep k hk hkr hka
      constructor
      · by_cases hsmall : coord k < 2 * ne
        · exact Or.inl hsmall
        · exact Or.inr (hin (Nat.le_of_not_gt hsmall))
      · apply transport_agrees
        · intro hL
          simp [toggle, hout hL]
        · intro hL
          have hxBound : block (2 * ne) (coord k) < nb := by
            unfold block
            have := hcoord k hk hkr
            omega
          have hxD := (hSafe k hk hkr).resolve_left (Nat.not_lt_of_ge hL)
          have hxU : block (2 * ne) (coord k) ≠ u := hin hL
          have hhalf := half_lt (2 * ne) (coord k)
          have hUnchanged (p : ℕ) (hp : p < 4) :
              inc (block (2 * ne) (coord k)) p ≠ inc d i := by
            intro hEdge
            rcases (hends _ _ hxBound hp).mp hEdge with ⟨hvD, _⟩ | ⟨hvU, _⟩
            · exact hxD hvD
            · exact hxU hvU
          have hp0 := hUnchanged (2 * half (2 * ne) (coord k)) (by omega)
          have hp1 := hUnchanged (2 * half (2 * ne) (coord k) + 1) (by omega)
          simp [toggle, hp0, hp1]

end PEqualNP.Outside.L_lib_25376

open PEqualNP.Outside.L_lib_25376 PEqualNP.UniformTemplate in
open scoped Classical in
theorem PEqualNP.Outside.L_lib_25376 : (∀ (r nb ne w0 m m' : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ), 1 ≤ r → w0 < nb →
  (∀ v i : ℕ, v < nb → i < 4 → inc v i < ne) →
  (∀ j : ℕ, j < ne → ((Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j)).card = 2) →
  (∀ v : ℕ, v < nb → r ≤ ((Finset.range nb).filter (fun u => u ≠ v ∧ ∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc v i = inc u i')).card) →
  let L := 2 * ne
  let A : (ℕ → ℕ) → ℕ → ℕ → Prop := fun c x y =>
    (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
    (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
    (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
    (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
      (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
       ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))
  (∀ x y : ℕ, x < L + 8 * nb → y < L + 8 * nb → (PEqualNP.UniformTemplate.adj m x y = true ↔ A c x y)) →
  (∀ x y : ℕ, x < L + 8 * nb → y < L + 8 * nb → (PEqualNP.UniformTemplate.adj m' x y = true ↔ A (fun v => c v + (if v = w0 then 1 else 0)) x y)) →
  ∃ Z : ℕ → ℕ → Prop,
    (∀ s t : ℕ, Z s t → s < (L + 8 * nb) ^ r ∧ t < (L + 8 * nb) ^ r) ∧
    (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      ((PEqualNP.UniformTemplate.dig (L + 8 * nb) s a = PEqualNP.UniformTemplate.dig (L + 8 * nb) s b ↔ PEqualNP.UniformTemplate.dig (L + 8 * nb) t a = PEqualNP.UniformTemplate.dig (L + 8 * nb) t b) ∧
       PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig (L + 8 * nb) s a) (PEqualNP.UniformTemplate.dig (L + 8 * nb) s b) = PEqualNP.UniformTemplate.adj m' (PEqualNP.UniformTemplate.dig (L + 8 * nb) t a) (PEqualNP.UniformTemplate.dig (L + 8 * nb) t b))) ∧
    (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < (L + 8 * nb) → ∃ w : ℕ, w < (L + 8 * nb) ∧ Z (PEqualNP.UniformTemplate.setDig (L + 8 * nb) s a v) (PEqualNP.UniformTemplate.setDig (L + 8 * nb) t a w)) ∧
    (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < (L + 8 * nb) → ∃ v : ℕ, v < (L + 8 * nb) ∧ Z (PEqualNP.UniformTemplate.setDig (L + 8 * nb) s a v) (PEqualNP.UniformTemplate.setDig (L + 8 * nb) t a w)) ∧
    (∃ s t : ℕ, Z s t)) := by
  intro r nb ne w0 m m' inc c _hr hw hinc hcard hdeg
  dsimp only
  intro hm hm'
  let L := 2 * ne
  let N := L + 8 * nb
  have hL : 0 < L := by
    have he := hinc w0 0 hw (by decide)
    dsimp [L]
    omega
  have hN : 0 < N := by
    dsimp [N]
    omega
  have hA : ∀ x y, x < N → y < N → (adj m x y = true ↔ graphAdj L nb inc c x y) := hm
  have hA' : ∀ x y, x < N → y < N →
      (adj m' x y = true ↔ graphAdj L nb inc (tweak w0 c) x y) := hm'
  let Z : ℕ → ℕ → Prop := fun s t =>
    s < N ^ r ∧ t < N ^ r ∧
    ∃ f : ℕ → ℕ, ∃ d : ℕ, d < nb ∧ (∀ j, f j < 2) ∧
      (∀ v, v < nb → edgeParity inc f v =
        ((if v = w0 then 1 else 0) + (if v = d then 1 else 0)) % 2) ∧
      ∀ k, 1 ≤ k → k ≤ r →
        avoids L d (dig N s k) ∧ dig N t k = transport L inc f (dig N s k)
  refine ⟨Z, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t h
    exact ⟨h.1, h.2.1⟩
  · intro s t hz a b ha har hb hbr
    obtain ⟨_, _, f, _, _, _, hp, pos⟩ := hz
    obtain ⟨has, ham⟩ := pos a ha har
    obtain ⟨_, hbm⟩ := pos b hb hbr
    constructor
    · rw [ham, hbm]
      exact (transport_injective inc f).eq_iff.symm
    · rw [ham, hbm]
      have hx : dig N s a < N := dig_lt hN
      have hy : dig N s b < N := dig_lt hN
      have tx : transport L inc f (dig N s a) < N := transport_lt hx inc f
      have ty : transport L inc f (dig N s b) < N := transport_lt hy inc f
      have h₁ := hA _ _ hx hy
      have h₂ := hA' _ _ tx ty
      have h₃ := transported_adj inc f c hx hy has hp
      exact Bool.eq_iff_iff.mpr (h₁.trans (h₃.symm.trans h₂.symm))
  · intro s t hz a v ha har hv
    obtain ⟨hs, ht, f, _, hd, hf, hp, pos⟩ := hz
    obtain ⟨u, g, hu, hg, hpg, hsafe, hkeep⟩ :=
      prepare_response (w0 := w0) (a := a) (z := v) hinc hcard (by
        intro u hu
        apply (hdeg u hu).trans
        apply Finset.card_le_card
        intro q hq
        simpa only [Finset.mem_filter] using hq) hd hf hp (dig N s)
        (fun _ _ _ => dig_lt hN) (fun k hk hkr => (pos k hk hkr).1) ha har
    let w := transport L inc g v
    have hw' : w < N := transport_lt hv inc g
    refine ⟨w, hw', setDig_lt hs ha har hv, setDig_lt ht ha har hw', g, u, hu, hg, hpg, ?_⟩
    intro k hk hkr
    by_cases hka : k = a
    · subst k
      rw [dig_set_self ha hv, dig_set_self ha hw']
      exact ⟨hsafe, rfl⟩
    · have hak : a ≠ k := fun he => hka he.symm
      rw [dig_set_ne ha hk hak hv, dig_set_ne ha hk hak hw']
      obtain ⟨hk', he⟩ := hkeep k hk hkr hka
      exact ⟨hk', (pos k hk hkr).2.trans he.symm⟩
  · intro s t hz a w ha har hw'
    obtain ⟨hs, ht, f, _, hd, hf, hp, pos⟩ := hz
    obtain ⟨u, g, hu, hg, hpg, hsafe, hkeep⟩ :=
      prepare_response (w0 := w0) (a := a) (z := w) hinc hcard (by
        intro u hu
        apply (hdeg u hu).trans
        apply Finset.card_le_card
        intro q hq
        simpa only [Finset.mem_filter] using hq) hd hf hp (dig N s)
        (fun _ _ _ => dig_lt hN) (fun k hk hkr => (pos k hk hkr).1) ha har
    let v := transport L inc g w
    have hv : v < N := transport_lt hw' inc g
    refine ⟨v, hv, setDig_lt hs ha har hv, setDig_lt ht ha har hw', g, u, hu, hg, hpg, ?_⟩
    intro k hk hkr
    by_cases hka : k = a
    · subst k
      rw [dig_set_self ha hv, dig_set_self ha hw']
      exact ⟨(transport_avoids inc g).2 hsafe, (transport_twice inc g w).symm⟩
    · have hak : a ≠ k := fun he => hka he.symm
      rw [dig_set_ne ha hk hak hv, dig_set_ne ha hk hak hw']
      obtain ⟨hk', he⟩ := hkeep k hk hkr hka
      exact ⟨hk', (pos k hk hkr).2.trans he.symm⟩
  · refine ⟨0, 0, Nat.pow_pos hN, Nat.pow_pos hN, fun _ => 0, w0, hw,
      by intro; exact Nat.zero_lt_succ 1, ?_, ?_⟩
    · intro v _
      by_cases h : v = w0 <;> simp [edgeParity, h]
    · intro k _ _
      simp only [dig_zero]
      exact ⟨Or.inl hL, by simp [transport_outer hL, PEqualNP.Outside.L_lib_25376.flip]⟩
