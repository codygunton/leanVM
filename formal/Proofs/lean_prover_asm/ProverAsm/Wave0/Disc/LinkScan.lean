import ProverAsm.Wave0.Disc.ScanCert
import ProverAsm.Wave0.Disc.Search
import ProverAsm.Wave0.Cert.Tabs

/-!
# From the scans' lists on keys to the facts the search needs

- `isGotK`: whether a key is a slot label's. `gotOf_keys`: the slots among the operands, on keys.
- `gots_of`: the order in which the search finds the slots, from a fold on keys.
- `refs_of`: the table references agree with the layout, from the image's label tree.
- `byCode_of`: scanned code names a table, from a place in the lists.
-/

namespace Wave0.Disc

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open Wave0.Cert

/-! ## Slot labels by key -/

theorem enc_append : ∀ a b : List UInt8, encBytes (a ++ b) = encBytes a + 257 ^ a.length * encBytes b
  | [], b => by simp [encBytes]
  | x :: a, b => by
    rw [List.cons_append, encBytes, encBytes, enc_append a b, List.length_cons, Nat.pow_succ, Nat.mul_add]
    rw [← Nat.mul_assoc 257, Nat.mul_comm 257 (257 ^ a.length)]
    omega

theorem enc_lt : ∀ a : List UInt8, encBytes a < 257 ^ a.length
  | [] => by simp [encBytes]
  | x :: a => by
    have h := enc_lt a
    have hx := x.toNat_lt
    rw [encBytes, List.length_cons, Nat.pow_succ]
    omega

def sepK : Nat := labelKey "@GOTPCREL"

/-- The key without some of its lowest digits is the separator's. -/
def endsK : Nat → Nat → Bool
  | 0, k => Nat.beq k sepK
  | n + 1, k => Nat.beq k sepK || endsK n (k / 257)

theorem endsK_of : ∀ (n m : Nat), n ≤ m → ∀ k, k / 257 ^ n = sepK → endsK m k = true
  | 0, m, _, k, h => by
    rw [Nat.pow_zero, Nat.div_one] at h
    subst h
    cases m <;> simp [endsK]
  | n + 1, 0, h, _, _ => absurd h (Nat.not_succ_le_zero n)
  | n + 1, m + 1, h, k, e => by
    rw [endsK, Bool.or_eq_true]
    refine .inr (endsK_of n m (Nat.le_of_succ_le_succ h) (k / 257) ?_)
    rw [Nat.div_div_eq_div_mul, ← e, Nat.pow_succ, Nat.mul_comm]

theorem enc_len : ∀ a : List UInt8, 257 ^ a.length ≤ 257 * encBytes a + 1
  | [] => by simp
  | x :: a => by
    have h := enc_len a
    rw [encBytes, List.length_cons, Nat.pow_succ]
    omega

/-- A slot's label ends as one by key. -/
theorem ends_label {s : Label} {m : Nat} (h : labelKey (gotLabel s) < 257 ^ m) : endsK (m + 1) (labelKey (gotLabel s)) = true := by
  have hs : (gotLabel s).toByteArray.data.toList = s.toByteArray.data.toList ++ "@GOTPCREL".toByteArray.data.toList := by
    unfold gotLabel
    rw [String.toByteArray_append, ByteArray.data_append, Array.toList_append]
  unfold labelKey at h ⊢
  rw [hs] at h ⊢
  have hn : s.toByteArray.data.toList.length ≤ m + 1 := by
    have h1 := enc_len s.toByteArray.data.toList
    have h2 : encBytes s.toByteArray.data.toList < 257 ^ m := Nat.lt_of_le_of_lt (by rw [enc_append]; exact Nat.le_add_right _ _) h
    have h3 : 257 ^ s.toByteArray.data.toList.length < 257 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide)).mp h3)
  refine endsK_of _ _ hn _ ?_
  rw [enc_append, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (enc_lt _), Nat.zero_add]
  rfl

abbrev KL := List (Nat × Nat)

/-- The key is one of the slots' `gk`, or it is no slot label's. -/
def slotK (gk : List Nat) (k : Nat) : Bool := elemK k gk || (Nat.blt k (257 ^ 600) && !endsK 601 k)

/-- A slot by its label's key. -/
def slotKey (p : Label × Nat) : Nat × Nat := (labelKey (gotLabel p.1), p.2)

theorem gotLabel_inj {s t : Label} (h : labelKey (gotLabel s) = labelKey (gotLabel t)) : s = t := by
  have := labelKey_inj h
  unfold gotLabel at this
  exact String.append_left_inj _ |>.mp this

theorem slotKey_inj {p q : Label × Nat} (h : slotKey p = slotKey q) : p = q :=
  Prod.ext (gotLabel_inj (congrArg Prod.fst h)) (show (slotKey p).2 = (slotKey q).2 from congrArg Prod.snd h)

/-- **The slots among the operands, on keys.** -/
theorem gotOf_keys {names : List Label} {gk : List Nat} (hg : names.map (fun s => labelKey (gotLabel s)) = gk)
    (hn : ∀ s ∈ names, '@' ∉ s.toList) : ∀ {G : Refs}, (∀ q ∈ G.map byKey, slotK gk q.1 = true) →
      (gotOf G).map slotKey = (G.map byKey).filter fun q => elemK q.1 gk
  | [], _ => rfl
  | p :: G, h => by
    have ih := gotOf_keys hg hn (G := G) fun q hq => h q (List.mem_cons_of_mem _ hq)
    have h1 : slotK gk (labelKey p.1) = true := h (byKey p) List.mem_cons_self
    unfold gotOf at ih ⊢
    rw [List.map_cons, List.filter_cons]
    cases e : elemK (labelKey p.1) gk with
    | true =>
      have hm := elemK_iff.mp e
      rw [← hg] at hm
      obtain ⟨s, hs, hk⟩ := List.mem_map.mp hm
      have hl : p.1 = gotLabel s := (labelKey_inj hk).symm
      have hg : gotSymOf? p.1 = some s := by rw [hl]; exact gotSym_label (hn s hs)
      rw [List.filterMap_cons_some (b := (s, p.2)) (by rw [hg]; rfl), List.map_cons, ih]
      have : elemK (byKey p).1 gk = true := e
      rw [ite_eq_left this]
      exact congrArg (· :: _) (Prod.ext hk rfl)
    | false =>
      have hg : gotSymOf? p.1 = none := by
        cases e' : gotSymOf? p.1 with
        | none => rfl
        | some s =>
          exfalso
          have hl : p.1 = gotLabel s := by
            apply String.toList_inj.mp
            rw [gotSym_some e']
            unfold gotLabel
            rw [String.toList_append]
            rfl
          simp only [slotK, e, Bool.false_or, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h1
          rw [hl] at h1
          have := ends_label h1.1
          rw [h1.2] at this
          cases this
      rw [List.filterMap_cons_none (by rw [hg]; rfl), ih]
      have : ¬ elemK (byKey p).1 gk = true := by rw [Bool.not_eq_true]; exact e
      rw [ite_eq_right this]

/-- The search's fold on slots, on keys. -/
theorem fold_keys' : ∀ (l m : Refs), (l.foldl addNew m).map slotKey = (l.map slotKey).foldl addNew (m.map slotKey)
  | [], _ => rfl
  | p :: l, m => by
    rw [List.foldl_cons, fold_keys' l, List.map_cons, List.foldl_cons]
    congr 1
    have e : (m.map slotKey).find? (fun q => q.1 == (slotKey p).1) = (m.find? (fun q => q.1 == p.1)).map slotKey := by
      rw [List.find?_map]
      congr 1
      refine congrArg (fun f => m.find? f) (funext fun q => ?_)
      rw [Bool.eq_iff_iff, beq_iff_eq]
      simp only [Function.comp_apply, beq_iff_eq]
      exact ⟨fun h => gotLabel_inj h, fun h => by unfold slotKey; rw [h]⟩
    unfold addNew
    rw [e, Option.isNone_map]
    split <;> rfl

/-! ## The scans of a list of functions -/

/-- Each function's scan, with its lists on keys. -/
def Scs (elf : File) : List Fns → List (KL × KL) → Prop
  | [], [] => True
  | x :: xs, l :: ls => ScanAt elf x.1.2 x.1.1.2 x.2 l.1 l.2 ∧ Scs elf xs ls
  | _, _ => False

theorem Scs.append {elf : File} : ∀ {xs ys : List Fns} {ls ms : List (KL × KL)}, Scs elf xs ls → Scs elf ys ms →
    Scs elf (xs ++ ys) (ls ++ ms)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h, h' => ⟨h.1, h.2.append h'⟩
  | [], _, _ :: _, _, h, _ => h.elim
  | _ :: _, _, [], _, h, _ => h.elim

/-- The slots and the table references that the scan of `x` returns. -/
def slotsOf (elf : File) (x : Fns) : Refs := match scanX64Func elf x.1.2 x.1.1.2 with | .ok (_, _, g, _) => g | .error _ => []
def tablesOf (elf : File) (x : Fns) : Refs := match scanX64Func elf x.1.2 x.1.1.2 with | .ok (_, _, _, t) => t | .error _ => []

theorem scanAt_facts {elf : File} {x : Fns} {l : KL × KL} (h : ScanAt elf x.1.2 x.1.1.2 x.2 l.1 l.2) :
    (∃ c, scanX64Func elf x.1.2 x.1.1.2 = .ok (x.2, c, slotsOf elf x, tablesOf elf x)) ∧
    (∃ G : Refs, slotsOf elf x = gotOf G.reverse ∧ G.map byKey = l.1) ∧ (tablesOf elf x).map byKey = l.2.reverse := by
  obtain ⟨c, G, R, h, hG, hR⟩ := h
  unfold slotsOf tablesOf
  rw [h]
  exact ⟨⟨c, rfl⟩, ⟨G, rfl, hG⟩, by rw [List.map_reverse, hR]⟩

theorem Scs.scans {elf : File} : ∀ {xs : List Fns} {ls : List (KL × KL)}, Scs elf xs ls → ∀ x ∈ xs,
    ∃ c, scanX64Func elf x.1.2 x.1.1.2 = .ok (x.2, c, slotsOf elf x, tablesOf elf x)
  | [], [], _, _, hx => absurd hx List.not_mem_nil
  | _ :: _, _ :: _, h, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (scanAt_facts h.1).1
    · exact h.2.scans y hy
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

/-- The slots of all functions in the order of the search, on keys. -/
def slotRun (gk : List Nat) (ls : List (KL × KL)) : KL := ls.flatMap fun l => l.1.reverse.filter fun q => elemK q.1 gk

theorem Scs.slots {elf : File} {names : List Label} {gk : List Nat} (hg : names.map (fun s => labelKey (gotLabel s)) = gk)
    (hn : ∀ s ∈ names, '@' ∉ s.toList) : ∀ {xs : List Fns} {ls : List (KL × KL)}, Scs elf xs ls →
      (∀ l ∈ ls, ∀ q ∈ l.1, slotK gk q.1 = true) → (xs.flatMap (slotsOf elf)).map slotKey = slotRun gk ls
  | [], [], _, _ => rfl
  | x :: xs, l :: ls, h, hs => by
    obtain ⟨-, ⟨G, h1, h2⟩, -⟩ := scanAt_facts h.1
    have ih := h.2.slots hg hn fun m hm => hs m (List.mem_cons_of_mem _ hm)
    unfold slotRun at ih ⊢
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih, h1,
      gotOf_keys hg hn (by rw [List.map_reverse, h2]; exact fun q hq => hs l List.mem_cons_self q (List.mem_reverse.mp hq)),
      List.map_reverse, h2]
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

/-- **The search finds the slots of `got` in this order.** -/
theorem Scs.gots {elf : File} {xs : List Fns} {ls : List (KL × KL)} (h : Scs elf xs ls) {got : Refs} {gk : List Nat} {lit : KL}
    (h1 : got.map slotKey = lit) (h2 : lit.map (·.1) = gk) (hn : ∀ p ∈ got, '@' ∉ p.1.toList)
    (hs : ∀ l ∈ ls, ∀ q ∈ l.1, slotK gk q.1 = true) (hf : (slotRun gk ls).foldl addNew [] = lit.reverse) :
    (xs.flatMap (slotsOf elf)).foldl addNew [] = got.reverse := by
  have hg : (got.map (·.1)).map (fun s => labelKey (gotLabel s)) = gk := by
    rw [← h2, ← h1, List.map_map, List.map_map]
    rfl
  have hr := h.slots hg (fun s hs => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact hn p hp) hs
  refine List.map_injective_iff.mpr (fun _ _ => slotKey_inj) ?_
  rw [fold_keys', hr, List.map_reverse, h1]
  exact hf

/-- The reference agrees with the label tree. -/
def refK (T : KTree) (q : Nat × Nat) : Bool :=
  match T.get q.1 with
  | some (_, a) => Nat.beq a q.2
  | none => true

theorem Scs.refs {elf : File} {T : KTree} {tb : Refs} (ht : ∀ p ∈ tb, lkT T p.1 = some p.2) :
    ∀ {xs : List Fns} {ls : List (KL × KL)}, Scs elf xs ls → (∀ l ∈ ls, ∀ q ∈ l.2, refK T q = true) →
      ∀ x ∈ xs, Agree tb (tablesOf elf x)
  | [], [], _, _, _, hx => absurd hx List.not_mem_nil
  | x :: xs, l :: ls, h, hs, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · intro p hp a ha
      have h1 := hs l List.mem_cons_self (byKey p) (List.mem_reverse.mp (by
        rw [← (scanAt_facts h.1).2.2]
        exact List.mem_map_of_mem hp))
      have h2 : (T.get (labelKey p.1)).map (·.2) = some a := ht _ ha
      obtain ⟨⟨i, b⟩, h3, h4⟩ := Option.map_eq_some_iff.mp h2
      unfold refK at h1
      rw [show (byKey p).1 = labelKey p.1 from rfl, h3] at h1
      rw [← h4]
      exact (Nat.eq_of_beq_eq_true h1).symm
    · exact h.2.refs ht (fun m hm => hs m (List.mem_cons_of_mem _ hm)) y hy
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

/-- The reference `p` of the function `j` has the key `k`. -/
def namedK (ls : List (KL × KL)) (k j p : Nat) : Bool :=
  match ls[j]? with
  | some l => match l.2[p]? with
    | some q => Nat.beq q.1 k
    | none => false
  | none => false

theorem Scs.named {elf : File} {l : Label} : ∀ {xs : List Fns} {ls : List (KL × KL)} {j p : Nat}, Scs elf xs ls →
    namedK ls (labelKey l) j p = true → ∃ x ∈ xs, Has (tablesOf elf x) l
  | [], [], _, _, _, h => by simp [namedK] at h
  | x :: xs, m :: ls, 0, p, h, hk => by
    unfold namedK at hk
    rw [List.getElem?_cons_zero] at hk
    dsimp only at hk
    split at hk
    · rename_i q hq
      have hm : q ∈ (tablesOf elf x).map byKey := by
        rw [(scanAt_facts h.1).2.2]
        exact List.mem_reverse.mpr (List.mem_of_getElem? hq)
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      have hl : r.1 = l := labelKey_inj (Nat.eq_of_beq_eq_true hk)
      exact ⟨x, List.mem_cons_self, r.2, by rw [← hl]; exact hr⟩
    · cases hk
  | x :: xs, m :: ls, j + 1, p, h, hk => by
    have hk' : namedK ls (labelKey l) j p = true := by
      unfold namedK at hk ⊢
      rwa [List.getElem?_cons_succ] at hk
    obtain ⟨y, hy, hh⟩ := h.2.named hk'
    exact ⟨y, List.mem_cons_of_mem _ hy, hh⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

end Wave0.Disc
