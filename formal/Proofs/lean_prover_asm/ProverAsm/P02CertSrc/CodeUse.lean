module

public import ProverAsm.P02CertSrc.CodeMain
import ProverAsm.Heavy

/-!
# what `SecCode` gives

`SecCode.size_index`: an instruction `leaq l(%rip), %rdi` with a `tls_index` `l` is followed by the call of `__tls_get_addr`, and the two have 7 and 5 bytes.
`SecCode.inSegment`: the section is in one segment that can be executed and not written.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

public section

variable {f : File} {adr : Label → Option Nat} {bs : ByteArray} {va : Nat}

private theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem unsized (l : Label) (ds : Program) (t : List Nat) : instrSizeList (.label l :: ds) t = 1 :: instrSizeList ds t := by
  cases t <;> rfl

private theorem sized (d : Directive) (hd : sizedByLayout d = true) (ds : Program) (s : Nat) (t : List Nat) :
    instrSizeList (d :: ds) (s :: t) = max 1 s :: instrSizeList ds t := by
  rw [instrSizeList, ite_eq_left hd]

/-- The sizes of the instructions and the alignments, from one size for each directive. -/
@[expose] def ownSizes : Program → List Nat → List Nat
  | .label _ :: ds, _ :: ns => ownSizes ds ns
  | _ :: ds, n :: ns => n :: ownSizes ds ns
  | _, _ => []

private theorem own_sized (d : Directive) (hd : sizedByLayout d = true) (ds : Program) (n : Nat) (ns : List Nat) :
    ownSizes (d :: ds) (n :: ns) = n :: ownSizes ds ns := by
  cases d with
  | label l => cases hd
  | _ => rfl

/-- The sizes `ns` are used up by `ds`, and the layout's list has them. -/
@[expose] def Fits (ds : Program) (ns : List Nat) : Prop :=
  (∀ es ms, instrSizeList (ds ++ es) (ns ++ ms) = instrSizeList ds ns ++ instrSizeList es ms) ∧ ownSizes ds (instrSizeList ds ns) = ns

theorem ownSizes_append : ∀ (ds es : Program) (as bs : List Nat), as.length = ds.length → ownSizes (ds ++ es) (as ++ bs) = ownSizes ds as ++ ownSizes es bs
  | [], _, [], _, _ => rfl
  | d :: ds, es, a :: as, bs, h => by
    have ih := ownSizes_append ds es as bs (Nat.succ.inj h)
    cases d <;> simp [ownSizes, ih]

private theorem go_fits (lk : Label → Option Nat) (ae : Label → Bool) : ∀ (ds : Program) (off idx : Nat) (acc res : List Nat),
    matchX64Program.go bs va lk ae off idx acc ds = .ok res → ∃ tail, res = acc.reverse ++ tail ∧ Fits ds tail
  | [], off, idx, acc, res, h => by
    rw [matchX64Program.go.eq_def] at h
    simp only at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨[], by simp [h], fun es ms ↦ rfl, rfl⟩
    · cases h
  | d :: ds, off, idx, acc, res, h => by
    rw [matchX64Program.go.eq_def] at h
    simp only at h
    split at h
    · next heq => cases heq
    · next l ds' heq =>
      cases heq
      obtain ⟨tail, hres, hq, hs⟩ := go_fits lk ae ds off (idx + 1) acc res h
      exact ⟨tail, hres, fun es ms ↦ by rw [List.cons_append, unsized, unsized, hq, List.cons_append], by rw [unsized]; exact hs⟩
    · next a ds' heq =>
      cases heq
      split at h
      · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
      · split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
        · next hz =>
          obtain ⟨tail, hres, hq, hs⟩ := go_fits lk ae ds _ (idx + 1) _ res h
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hz
          exact ⟨(a - (va + off) % a) % a :: tail, by simp [hres], fun es ms ↦ by
            rw [List.cons_append, List.cons_append, sized _ rfl, sized _ rfl, hq, List.cons_append], by
            rw [sized _ rfl, own_sized _ rfl, hs, Nat.max_eq_right (Nat.pos_of_ne_zero hz.1)]⟩
    · next e ds' heq =>
      cases heq
      obtain ⟨⟨dec, len⟩, hdec, h⟩ := bind_ok h
      simp only at h
      split at h
      · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
      · next hz =>
        split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
        · rw [beq_iff_eq] at hz
          obtain ⟨tail, hres, hq, hs⟩ := go_fits lk ae ds (off + len) (idx + 1) (len :: acc) res h
          exact ⟨len :: tail, by simp [hres], fun es ms ↦ by
            rw [List.cons_append, List.cons_append, sized _ rfl, sized _ rfl, hq, List.cons_append], by
            rw [sized _ rfl, own_sized _ rfl, hs, Nat.max_eq_right (Nat.pos_of_ne_zero hz)]⟩
    · cases h

private theorem match_fits {ds : Program} {ns : List Nat} {ae : Label → Bool} (h : matchX64Program bs va ds adr ae = .ok ns) : Fits ds ns := by
  obtain ⟨tail, hres, hq⟩ := go_fits adr ae ds 0 0 [] ns h
  rw [List.reverse_nil, List.nil_append] at hres
  exact hres ▸ hq

private theorem sizes_pair (l : Label) (es : Program) (ms : List Nat) :
    instrSizeList (accessPair l ++ es) (7 :: 5 :: ms) = 7 :: 5 :: instrSizeList es ms := by
  unfold accessPair
  rw [List.cons_append, List.cons_append, List.nil_append, sized _ rfl, sized _ rfl]
  rfl

theorem len_sizes : ∀ (ds : Program) (ns : List Nat), (instrSizeList ds ns).length = ds.length
  | [], _ => rfl
  | d :: ds, [] => by rw [instrSizeList, List.length_cons, len_sizes ds, List.length_cons]
  | d :: ds, n :: ns => by
    rw [instrSizeList]
    split <;> rw [List.length_cons, len_sizes ds, List.length_cons]

theorem CodeAt.fits {off : Nat} {ds : Program} {ns : List Nat} (h : CodeAt bs va adr off ds ns) : Fits ds ns := by
  induction h with
  | main _ h => exact match_fits h
  | @pair off ds es ns ms l _ _ _ _ ih1 ih2 =>
    refine ⟨fun es' ms' ↦ ?_, ?_⟩
    rw [List.append_assoc ds, List.append_assoc ds, List.append_assoc ns, ih1.1, ih1.1, List.cons_append, List.cons_append, List.append_assoc (accessPair l),
      sizes_pair, sizes_pair, ih2.1, List.append_assoc]
    · rfl
    · rw [List.append_assoc ds, ih1.1, sizes_pair, ownSizes_append _ _ _ _ (len_sizes _ _), ih1.2, show ownSizes (accessPair l ++ es) (7 :: 5 :: instrSizeList es ms) =
        7 :: 5 :: ownSizes es (instrSizeList es ms) from rfl, ih2.2]

/-- **An access is a relaxed one**: its call comes next, and the sizes are 7 and 5. -/
theorem CodeAt.at_index {l : Label} (hl : l.endsWith "@TLSLD" = true) {off : Nat} {ds : Program} {ns : List Nat} (h : CodeAt bs va adr off ds ns) :
    ∀ {j : Nat}, ds[j]? = (accessPair l)[0]? → ds[j + 1]? = (accessPair l)[1]? ∧ (instrSizeList ds ns)[j]? = some 7 ∧
      (instrSizeList ds ns)[j + 1]? = some 5 := by
  induction h with
  | @main off ds ns hi _ =>
    intro j hj
    have h0 := List.all_eq_true.mp hi _ (List.mem_of_getElem? hj)
    have h1 : (!([l] : List Label).any (·.endsWith "@TLSLD")) = true := h0
    rw [List.any_cons, hl] at h1
    cases h1
  | @pair off ds es ns ms l' h1 _ _ _ ih1 ih2 =>
    intro j hj
    have hz : instrSizeList (ds ++ accessPair l' ++ es) (ns ++ 7 :: 5 :: ms) = instrSizeList ds ns ++ 7 :: 5 :: instrSizeList es ms := by
      rw [List.append_assoc, h1.fits.1, sizes_pair]
    have hlen := len_sizes ds ns
    rw [hz]
    rw [List.append_assoc] at hj ⊢
    by_cases hc : j < ds.length
    · rw [List.getElem?_append_left hc] at hj
      obtain ⟨q1, q2, q3⟩ := ih1 hj
      have hc' : j + 1 < ds.length := (List.getElem?_eq_some_iff.mp q1).1
      exact ⟨by rwa [List.getElem?_append_left hc'], by rwa [List.getElem?_append_left (by omega)], by rwa [List.getElem?_append_left (by omega)]⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hc)
      have e : ∀ {α : Type} (A B : List α) (n i : Nat), A.length = n → (A ++ B)[n + i]? = B[i]? := fun A B n i h ↦ by
        subst h
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      rw [e _ _ _ _ rfl] at hj
      rw [Nat.add_assoc, e _ _ _ _ rfl, e _ _ _ _ hlen, e _ _ _ _ hlen]
      match i, hj with
      | 0, _ => exact ⟨rfl, rfl, rfl⟩
      | 1, hj => cases hj
      | i + 2, hj => exact ih2 hj

/-- **The sizes of a thread-local access**, in the layout. -/
theorem SecCode.size_index {s : FlatSec Instr ConstExpr} (h : SecCode f adr s) {l : Label} (hl : l.endsWith "@TLSLD" = true) {j : Nat}
    (hj : s.prog[j]? = (accessPair l)[0]?) : s.prog[j + 1]? = (accessPair l)[1]? ∧ s.dirSizes[j]? = some 7 ∧ s.dirSizes[j + 1]? = some 5 := by
  obtain ⟨-, -, _, _, -, h1, -, h2⟩ := h
  rw [← h2]
  exact h1.at_index hl hj

theorem SecCode.inSegment {s : FlatSec Instr ConstExpr} (h : SecCode f adr s) : (f.findLoadSegment s.vaddr s.byteLen).isSome = true := by
  have h := h.1
  unfold File.isExecNonWritable File.vaddrFlags at h
  cases e : f.findLoadSegment s.vaddr s.byteLen with
  | none => rw [e] at h; cases h
  | some p => rfl

end

#guard_axioms SecCode.size_index
#guard_axioms SecCode.inSegment

end ProverAsm.Runtime.X64
