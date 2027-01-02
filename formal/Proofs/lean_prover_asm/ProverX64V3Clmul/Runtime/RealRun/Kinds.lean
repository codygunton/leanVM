module

public import ProverX64V3Clmul.Runtime.RealRun.Fast
public import Bridge.ProverAsm.Statement.Runtime
public import Bridge.ProverAsm.Statement.Keccak.Contracts

/-!
# The checks of words, tables, slots and whole preconditions

Each check `xB` has the lemma `x_of`: the check's `true` gives the premise of the stop's Kraken state. The checks read registers by `Stop.reg` and memory by
`byteAt`, never the memory map.

- `wordAtB`: `WordAt`; `slotBoundB`: `SlotBound`, the GOT slot holds the function's address; `gotAtB`: `GotAt`.
- `bufAtB`: `BufAt`; `tableAtB`, `tablesAtB`: `TableAt`, `TablesAt`; `apartTablesB`: `ApartTables`.
- `memcpyPreB`, `memsetPreB`, `keccakFPreB`: the preconditions of `memcpy`, `memset` and `keccak_f`.
- `instrAtB`: the directive `k` of the program; `gotCall`: a call through the GOT slot of a function.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Keccak

@[expose] public section

/-- The little-endian number in the `n` recorded bytes from `a`. -/
def wordVal (s : Stop) (a : BitVec 64) (n : Nat) : Nat :=
  let rs := s.dataRegions
  ((List.range n).map fun i ↦ ((byteAt rs (a + BitVec.ofNat 64 i).toNat).getD 0).toNat * 256 ^ i).sum

/-- `WordAt` at the stop. -/
def wordAtB (s : Stop) (a : BitVec 64) (n v : Nat) : Bool := mappedAtB s a n && decide (wordVal s a n = v)

/-- `BufAt` at the stop. -/
def bufAtB (s : Stop) (n : Nat) (a : BitVec 64) (len : Nat) : Bool :=
  mappedAtB s a len && noWrapB a len && apartB a len (s.reg .rsp - BitVec.ofNat 64 n) (n + 8)

section
variable [Kraken.Labels]

/-- `SlotBound` at the stop. -/
def slotBoundB (s : Stop) (l : Label) : Bool := wordAtB s (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat

/-- `TableAt` at the stop. -/
def tableAtB (s : Stop) (n : Nat) (t : Label × List UInt8) : Bool :=
  bytesB s (Kraken.label! t.1).toBitVec t.2 && decide ((Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0) &&
    bufAtB s n (Kraken.label! t.1).toBitVec t.2.length

/-- `TablesAt` at the stop. -/
def tablesAtB (s : Stop) (n : Nat) (ts : List (Label × List UInt8)) : Bool := ts.all (tableAtB s n)

/-- `ApartTables`. -/
def apartTablesB (a : BitVec 64) (len : Nat) (ts : List (Label × List UInt8)) : Bool :=
  ts.all fun t ↦ apartB a len (Kraken.label! t.1).toBitVec t.2.length

/-- `GotAt` at the stop. -/
def gotAtB (s : Stop) (n : Nat) (areas : List (BitVec 64 × Nat)) (symbols : List Label) : Bool :=
  (symbols.all fun l ↦ bytesB s (gotAddr l) (Int.toBytes 8 (Kraken.Labels.label! l).toBitVec.toInt) && noWrapB (gotAddr l) 8 &&
    apartB (gotAddr l) 8 (s.reg .rsp - BitVec.ofNat 64 n) (n + 8) && areas.all fun a ↦ apartB (gotAddr l) 8 a.1 a.2) &&
  decide (symbols.Pairwise fun l l' ↦ apartB (gotAddr l) 8 (gotAddr l') 8 = true)

/-- `KeccakFPre` at the stop. -/
def keccakFPreB (s : Stop) : Bool :=
  dfB s && stackB s keccakFStack && tablesAtB s keccakFStack keccakFTables && bufAtB s keccakFStack (s.reg .rdi) 200 &&
    apartTablesB (s.reg .rdi) 200 keccakFTables

end

/-- `MemcpyPre` at the stop. -/
def memcpyPreB (s : Stop) : Bool :=
  let d := s.reg .rdi; let r := s.reg .rsi; let n := (s.reg .rdx).toNat
  stackB s 0 && mappedAtB s d n && mappedAtB s r n && noWrapB d n && noWrapB r n && apartB d n r n && apartB d n (s.reg .rsp) 8

/-- `MemsetPre` at the stop. -/
def memsetPreB (s : Stop) : Bool :=
  let d := s.reg .rdi; let n := (s.reg .rdx).toNat
  stackB s 0 && mappedAtB s d n && noWrapB d n && apartB d n (s.reg .rsp) 8

/-- `callq *l@GOTPCREL(%rip)`. -/
def gotCall (l : Label) : Directive :=
  .instr (.regular .W64 .W64 (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel l)) .after_current_instruction, none⟩)))

/-- The program's directive `k` is `d`. -/
def instrAtB [Host] (k : Nat) (d : Directive) : Bool := decide (Host.prog[k]? = some d)

/-- The stop is before the program's directive `k`. -/
def pcB [Host] (s : Stop) (k : Nat) : Bool := decide (Int64.ofNat s.pc = Host.addrOf k)

/-- **The recorded `a` is what a call from `s` gives**: it is at `callee`, RSP is 8 lower and has the return address `ret`, and all other registers are those of `s`. -/
def pushedB (s a : Stop) (callee ret : Int64) : Bool :=
  decide (Int64.ofNat a.pc = callee) && decide (a.reg .rsp = s.reg .rsp - 8#64) && wordAtB a (a.reg .rsp) 8 ret.toBitVec.toNat && a.df == s.df &&
    [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15].all fun r ↦ decide (a.reg r = s.reg r)

end

public section

theorem fits_of_mapped {s : Stop} {a : BitVec 64} {n : Nat} (h : mappedAtB s a n = true) : fits s.dataRegions = true := by
  simp only [mappedAtB, Bool.and_eq_true] at h
  exact h.1

theorem wordOf_data {s : Stop} (hf : fits s.dataRegions = true) (a : BitVec 64) (n : Nat) : wordOf s.data.dmem a n = wordVal s a n := by
  unfold wordOf wordVal
  congr 1
  apply List.map_congr_left
  intro i _
  rw [Stop.dmem_data, toMem_get? hf]

theorem wordAt_of {s : Stop} {a : BitVec 64} {n v : Nat} (h : wordAtB s a n v = true) : WordAt s.data.dmem a n v := by
  simp only [wordAtB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨mappedAt_of h.1, (wordOf_data (fits_of_mapped h.1) a n).trans h.2⟩

theorem bufAt_of {s : Stop} {n : Nat} {a : BitVec 64} {len : Nat} (h : bufAtB s n a len = true) : BufAt s.data n a len := by
  simp only [bufAtB, Bool.and_eq_true] at h
  exact ⟨mappedAt_of h.1.1, noWrap_of h.1.2, by rw [stackOf, Stop.rsp_data]; exact apart_of h.2⟩

section
variable [Kraken.Labels]

theorem slotBound_of {s : Stop} {l : Label} (h : slotBoundB s l = true) : SlotBound s.data l := wordAt_of h

theorem tableAt_of {s : Stop} {n : Nat} {t : Label × List UInt8} (h : tableAtB s n t = true) : TableAt s.data n t := by
  simp only [tableAtB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨bytes_of h.1.1, h.1.2⟩, bufAt_of h.2⟩

theorem tablesAt_of {s : Stop} {n : Nat} {ts : List (Label × List UInt8)} (h : tablesAtB s n ts = true) : TablesAt s.data n ts :=
  fun t ht ↦ tableAt_of (List.all_eq_true.mp h t ht)

theorem apartTables_of {a : BitVec 64} {len : Nat} {ts : List (Label × List UInt8)} (h : apartTablesB a len ts = true) : ApartTables a len ts :=
  fun t ht ↦ apart_of (List.all_eq_true.mp h t ht)

theorem gotAt_of {s : Stop} {n : Nat} {areas : List (BitVec 64 × Nat)} {symbols : List Label} (h : gotAtB s n areas symbols = true) :
    GotAt s.data n areas symbols := by
  simp only [gotAtB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun l hl ↦ ?_, h.2.imp apart_of⟩
  have h1 := h.1 l hl
  exact ⟨bytes_of h1.1.1.1, noWrap_of h1.1.1.2, by rw [Stop.rsp_data]; exact apart_of h1.1.2, fun a ha ↦ apart_of (h1.2 a ha)⟩

/-- **The check of `keccak_f`'s precondition.** -/
theorem keccakFPre_of {s : Stop} (h : keccakFPreB s = true) : KeccakFPre s.data := by
  simp only [keccakFPreB, Bool.and_eq_true] at h
  exact ⟨df_of h.1.1.1.1, stack_of h.1.1.1.2, tablesAt_of h.1.1.2, bufAt_of h.1.2, apartTables_of h.2⟩

end

/-- **The check of `memcpy`'s precondition.** -/
theorem memcpyPre_of {s : Stop} (h : memcpyPreB s = true) : MemcpyPre s.data := by
  simp only [memcpyPreB, Bool.and_eq_true] at h
  exact ⟨stack_of h.1.1.1.1.1.1, mappedAt_of h.1.1.1.1.1.2, mappedAt_of h.1.1.1.1.2, noWrap_of h.1.1.1.2, noWrap_of h.1.1.2, apart_of h.1.2,
    by rw [Stop.rsp_data]; exact apart_of h.2⟩

/-- **The check of `memset`'s precondition.** -/
theorem memsetPre_of {s : Stop} (h : memsetPreB s = true) : MemsetPre s.data := by
  simp only [memsetPreB, Bool.and_eq_true] at h
  exact ⟨stack_of h.1.1.1, mappedAt_of h.1.1.2, noWrap_of h.1.2, by rw [Stop.rsp_data]; exact apart_of h.2⟩

theorem instrAt_of [Host] {k : Nat} {d : Directive} (h : instrAtB k d = true) : Host.prog[k]? = some d := of_decide_eq_true h

end

end ProverX64V3Clmul.Runtime.RealRun
