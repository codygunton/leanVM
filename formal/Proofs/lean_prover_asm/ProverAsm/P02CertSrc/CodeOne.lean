module

public import ProverAsm.P02CertSrc.CodeUse
import ProverAsm.Heavy

/-!
# `SecCode` leaves no choice

- `SecCode.isMain_sizes`: a function without a thread-local access, whose raw sizes `szs` in the layout fit it (`instrSizesFit`, main's own test): main's matcher returns
  `szs` itself, which is what `verifyX64ElfBytes` compares.
- `SecCode.sum`: the length of the range is the sum of the layout's sizes.
- `SecCode.bytes_index`: for any number of accesses, the bytes at each of them are the linker's, at the place that the layout's sizes give.
- **`SecCode.one`: with one access there is only one way to read the clause.** The clause is an inductive predicate, so a reader may ask whether it leaves a choice. For a program
`A ++ accessPair l ++ B` with no other access it does not: main's matcher accepts the bytes before the 12, and those after them, and the 12 are the linker's.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

public section

variable {f : File} {adr : Label → Option Nat} {bs : ByteArray} {va : Nat}

private theorem no_lea {l : Label} (hl : l.endsWith "@TLSLD" = true) {ds : Program} (h : noIndex ds = true) (j : Nat) : ds[j]? ≠ (accessPair l)[0]? := fun hj ↦ by
  have h0 := List.all_eq_true.mp h _ (List.mem_of_getElem? hj)
  have h1 : (!([l] : List Label).any (·.endsWith "@TLSLD")) = true := h0
  rw [List.any_cons, hl] at h1
  cases h1

private theorem at_add {α : Type} (A B : List α) (i : Nat) : (A ++ B)[A.length + i]? = B[i]? := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem split_one {A B ds es : Program} {l l' : Label} (hA : noIndex A = true) (hB : noIndex B = true) (hl' : l'.endsWith "@TLSLD" = true)
    (e : ds ++ accessPair l' ++ es = A ++ accessPair l ++ B) : ds = A ∧ es = B := by
  have h : (ds ++ (accessPair l' ++ es))[ds.length + 0]? = (accessPair l')[0]? := at_add _ _ _
  rw [← List.append_assoc, e, List.append_assoc, Nat.add_zero] at h
  have hn : ds.length = A.length := by
    by_cases hc : ds.length < A.length
    · rw [List.getElem?_append_left hc] at h
      exact (no_lea hl' hA _ h).elim
    · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hc)
      rw [hi, at_add] at h
      match i, h with
      | 0, _ => exact hi
      | 1, h => cases h
      | i + 2, h => exact (no_lea hl' hB i h).elim
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨e1, e2⟩ := List.append_inj e hn
  exact ⟨e1, (List.append_inj e2 rfl).2⟩

/-- **A function with one thread-local access has one reading**: each place and each size is fixed by the layout. -/
theorem SecCode.one {s : FlatSec Instr ConstExpr} (h : SecCode f adr s) {A B : Program} {l : Label} (e : s.prog = A ++ accessPair l ++ B)
    (hl : l.endsWith "@TLSLD" = true) (hA : noIndex A = true) (hB : noIndex B = true) {bs : ByteArray} (hs : f.vaddrToSlice s.vaddr s.byteLen = some bs)
    {ns ms : List Nat} {n : Nat} (hn : ownSizes A (s.dirSizes.take A.length) = ns) (hm : ownSizes B (s.dirSizes.drop (A.length + 2)) = ms) (hk : ns.sum = n) :
    matchX64Program (bs.extract 0 n) s.vaddr A adr = .ok ns ∧ (bs.extract n (n + 12)).data.toList = relaxedBytes ∧
      matchX64Program (bs.extract (n + 12) (n + 12 + ms.sum)) (s.vaddr + (n + 12)) B adr = .ok ms := by
  obtain ⟨-, -, bs', q, h3, h4, -, h6⟩ := h
  obtain rfl := Option.some.inj (h3.symm.trans hs)
  generalize s.prog = p at h4 e h6
  generalize s.dirSizes = z at h6 hn hm
  have plain : ∀ {off : Nat} {ds : Program} {ns : List Nat}, CodeAt bs' s.vaddr adr off ds ns → noIndex ds = true →
      matchX64Program (bs'.extract off (off + ns.sum)) (s.vaddr + off) ds adr = .ok ns := fun h hi ↦ by
    cases h with
    | main _ h => exact h
    | pair _ hl _ _ => rw [noIndex_pair hl] at hi; cases hi
  cases h4 with
  | main hi _ => rw [e, noIndex_pair hl] at hi; cases hi
  | @pair _ ds es ns' ms' l' q1 q2 q3 q4 =>
    obtain ⟨rfl, rfl⟩ := split_one hA hB q2 e
    have hz : z = instrSizeList ds ns' ++ 7 :: 5 :: instrSizeList es ms' := by
      rw [← h6, List.append_assoc, q1.fits.1]
      rfl
    have e1 : ns' = ns := by
      rw [← hn, hz, List.take_left' (len_sizes _ _), q1.fits.2]
    have e2 : ms' = ms := by
      rw [← hm, hz, ← List.drop_drop, List.drop_left' (len_sizes _ _)]
      exact q4.fits.2.symm
    subst e1 e2 hk
    have r1 := plain q1 hA
    have r2 := plain q4 hB
    rw [Nat.zero_add] at r1 r2 q3
    exact ⟨r1, q3, r2⟩

/-! ## The sizes -/

/-- The layout's sizes give back the matcher's. -/
theorem SecCode.sum {s : FlatSec Instr ConstExpr} (h : SecCode f adr s) : (ownSizes s.prog s.dirSizes).sum = s.byteLen := by
  obtain ⟨-, -, bs, ns, -, h1, h2, h3⟩ := h
  rw [← h3, h1.fits.2, h2]

private theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- Each size is positive, and there is one for each instruction and alignment. -/
private theorem go_sizes (lk : Label → Option Nat) (ae : Label → Bool) : ∀ (ds : Program) (off idx : Nat) (acc res : List Nat),
    matchX64Program.go bs va lk ae off idx acc ds = .ok res → ∃ tail, res = acc.reverse ++ tail ∧ (ds.filter sizedByLayout).length = tail.length ∧ ∀ n ∈ tail, 0 < n
  | [], off, idx, acc, res, h => by
    rw [matchX64Program.go.eq_def] at h
    simp only at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨[], by simp [h], rfl, fun n hn ↦ by cases hn⟩
    · cases h
  | d :: ds, off, idx, acc, res, h => by
    rw [matchX64Program.go.eq_def] at h
    simp only at h
    split at h
    · next heq => cases heq
    · next l ds' heq =>
      cases heq
      exact go_sizes lk ae ds off (idx + 1) acc res h
    · next a ds' heq =>
      cases heq
      split at h
      · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
      · split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
        · next hz =>
          obtain ⟨tail, hres, h1, h2⟩ := go_sizes lk ae ds _ (idx + 1) _ res h
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hz
          refine ⟨_ :: tail, by rw [hres, List.reverse_cons, List.append_assoc]; rfl, congrArg (· + 1) h1, fun n hn ↦ ?_⟩
          rcases List.mem_cons.mp hn with rfl | hn
          · exact Nat.pos_of_ne_zero hz.1
          · exact h2 n hn
    · next e ds' heq =>
      cases heq
      obtain ⟨⟨dec, len⟩, hdec, h⟩ := bind_ok h
      simp only at h
      split at h
      · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
      · next hz =>
        split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
        · obtain ⟨tail, hres, h1, h2⟩ := go_sizes lk ae ds (off + len) (idx + 1) (len :: acc) res h
          rw [beq_iff_eq] at hz
          refine ⟨len :: tail, by rw [hres, List.reverse_cons, List.append_assoc]; rfl, congrArg (· + 1) h1, fun n hn ↦ ?_⟩
          rcases List.mem_cons.mp hn with rfl | hn
          · exact Nat.pos_of_ne_zero hz
          · exact h2 n hn
    · cases h

private theorem sizes_inj : ∀ {ds : Program} {as bs : List Nat}, (ds.filter sizedByLayout).length = as.length → (∀ n ∈ as, 0 < n) →
    (ds.filter sizedByLayout).length = bs.length → (∀ n ∈ bs, 0 < n) → instrSizeList ds as = instrSizeList ds bs → as = bs
  | [], as, bs, h1, _, h2, _, _ => by
    rw [List.length_eq_zero_iff.mp h1.symm, List.length_eq_zero_iff.mp h2.symm]
  | d :: ds, as, bs, h1, p1, h2, p2, e => by
    cases hd : sizedByLayout d with
    | false =>
      have u : ∀ t : List Nat, instrSizeList (d :: ds) t = 1 :: instrSizeList ds t := fun t ↦ by cases t <;> simp [instrSizeList, hd]
      rw [List.filter_cons, hd] at h1 h2
      rw [u, u] at e
      exact sizes_inj h1 p1 h2 p2 (List.cons.inj e).2
    | true =>
      rw [List.filter_cons, hd] at h1 h2
      cases as with
      | nil => cases h1
      | cons a as => cases bs with
        | nil => cases h2
        | cons b bs =>
          have u : ∀ n t, instrSizeList (d :: ds) (n :: t) = max 1 n :: instrSizeList ds t := fun n t ↦ by simp [instrSizeList, hd]
          rw [u, u] at e
          obtain ⟨e1, e2⟩ := List.cons.inj e
          have a1 := p1 a List.mem_cons_self
          have b1 := p2 b List.mem_cons_self
          obtain rfl : a = b := by omega
          rw [sizes_inj (Nat.succ.inj h1) (fun n hn ↦ p1 n (List.mem_cons_of_mem _ hn)) (Nat.succ.inj h2) (fun n hn ↦ p2 n (List.mem_cons_of_mem _ hn)) e2]

/-- **Main's test of a function, with main's comparison of the raw sizes.** -/
theorem SecCode.isMain_sizes {va k : Nat} {ds : Program} {szs : List Nat} (h : SecCode f adr ⟨va, ds, instrSizeList ds szs, k⟩) (hi : noIndex ds = true)
    (hz : instrSizesFit ds szs = true) : ∃ bs, f.vaddrToSlice va k = some bs ∧ matchX64Program bs va ds adr = .ok szs := by
  obtain ⟨-, -, bs, ns, h1, h2, -, h3⟩ := h.isMain hi
  refine ⟨bs, h1, ?_⟩
  obtain ⟨tail, e, q1, q2⟩ := go_sizes adr _ ds 0 0 [] ns h2
  obtain rfl : ns = tail := by simpa using e
  simp only [instrSizesFit, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hz
  rw [← sizes_inj q1 q2 hz.1 hz.2 h3]
  exact h2

/-! ## The bytes at each access -/

theorem CodeAt.bytes_index {l : Label} (hl : l.endsWith "@TLSLD" = true) {off : Nat} {ds : Program} {ns : List Nat} (h : CodeAt bs va adr off ds ns) :
    ∀ {j : Nat}, ds[j]? = (accessPair l)[0]? → ∀ {o : Nat}, o = off + (ownSizes (ds.take j) ((instrSizeList ds ns).take j)).sum →
      (bs.extract o (o + 12)).data.toList = relaxedBytes := by
  induction h with
  | main hi _ => exact fun hj ↦ (no_lea hl hi _ hj).elim
  | @pair off ds es ns ms l' h1 _ hb h2 ih1 ih2 =>
    intro j hj o ho
    have hz : instrSizeList (ds ++ accessPair l' ++ es) (ns ++ 7 :: 5 :: ms) = instrSizeList ds ns ++ 7 :: 5 :: instrSizeList es ms := by
      rw [List.append_assoc, h1.fits.1]
      rfl
    have hlen := len_sizes ds ns
    rw [hz] at ho
    rw [List.append_assoc] at hj ho
    by_cases hc : j < ds.length
    · rw [List.getElem?_append_left hc] at hj
      rw [List.take_append_of_le_length (Nat.le_of_lt hc), List.take_append_of_le_length (by omega)] at ho
      exact ih1 hj ho
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hc)
      rw [at_add] at hj
      rw [List.take_length_add_append, ← hlen, List.take_length_add_append, ownSizes_append _ _ _ _ hlen, h1.fits.2, List.sum_append] at ho
      match i, hj with
      | 0, _ =>
        obtain rfl : o = off + ns.sum := by simpa [ownSizes] using ho
        exact hb
      | 1, hj => cases hj
      | i + 2, hj =>
        refine ih2 hj ?_
        rw [ho, show (accessPair l' ++ es).take (i + 2) = accessPair l' ++ es.take i from rfl, show (7 :: 5 :: instrSizeList es ms).take (i + 2) =
          7 :: 5 :: (instrSizeList es ms).take i from rfl, show ∀ a : List Nat, ownSizes (accessPair l' ++ es.take i) (7 :: 5 :: a) = 7 :: 5 :: ownSizes (es.take i) a from
          fun _ ↦ rfl, List.sum_cons, List.sum_cons]
        omega

/-- **The bytes at each thread-local access are the linker's**, whatever their number: `o` is the sum of the layout's sizes before it. -/
theorem SecCode.bytes_index {s : FlatSec Instr ConstExpr} (h : SecCode f adr s) {l : Label} (hl : l.endsWith "@TLSLD" = true) {j : Nat}
    (hj : s.prog[j]? = (accessPair l)[0]?) {bs : ByteArray} (hs : f.vaddrToSlice s.vaddr s.byteLen = some bs) {o : Nat}
    (ho : (ownSizes (s.prog.take j) (s.dirSizes.take j)).sum = o) : (bs.extract o (o + 12)).data.toList = relaxedBytes := by
  obtain ⟨-, -, bs', ns, h1, h2, -, h3⟩ := h
  obtain rfl := Option.some.inj (h1.symm.trans hs)
  exact h2.bytes_index hl hj (by rw [h3, Nat.zero_add, ho])

end

#guard_axioms SecCode.isMain_sizes
#guard_axioms SecCode.sum
#guard_axioms SecCode.bytes_index
#guard_axioms SecCode.one

end ProverAsm.Runtime.X64
