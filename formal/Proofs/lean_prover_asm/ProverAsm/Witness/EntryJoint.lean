module

public import ProverAsm.Runtime.LibcWitness.Together
public import Bridge.ProverAsm.Statement.Prove

/-!
# `EntryPre` holds: one entry state meets all its conjuncts together

`entryPre_joint`: on the witness host (`ProverAsm.Runtime.LibcWitness.host`, the witness's C library
and rustc's `memcpy` and `memset`), for every stack budget `S`, every worker stack `Sw`, every
`frames` with `S + frames ≤ 2^30` and every unit, one entry state `st` meets every conjunct of
`ProverAsm.Statement.EntryPre S Sw (S + frames) unit` at once: the input `x0` (one `XOR`
instruction, no hints, no streams) at RDI, the output's struct at RSI with an empty buffer, the
stack of `S + frames` bytes below RSP with the return address `0` at RSP, RSP `8` modulo `16`
(`0x80000008`), the direction flag clear, the runtime's contracts (`RuntimeContracts`, from
`contracts_hold` at every budget) with its precondition `RtPre` at `S` (the runtime `wrt` in the
state `σ0` of `rtPre_inhabited`, owning the heap, nothing live), the input, the output's struct, the
buffer, the stack and the runtime's memory apart, and no byte of the hole mapped. The state extends
`EntryAbi.abiState`'s two conjuncts (RSP `8` modulo `16`, the direction flag clear) to all of
`EntryPre`.

The memory `mem n` is the memory of `rtPre_inhabited`'s state (`m0`: the heap, the statics, the GOT)
with the input's and the output's bytes (`objByte`) from `objA` and the stack's `n + 8` zero bytes
below `rsp0 + 8`. The witness needs no relation between `S` and `Sw`: the witness's contracts hold
at every budget.

**The budget parameters, an arithmetic example.** `exS = 65536`, `exSw = 2031616` and
`exFrames = 1048576` meet `exS ≤ exSw` and `exS + exFrames ≤ 2^64 - 8` (`example_budget`), and
`entryPre_example` instantiates the witness at them. This is an arithmetic consistency example of
the abstract parameters `S`, `Sw` and `frames` of `Theorems`; there is no claim that a real C
library or deployment meets it. (Illustration only, from the pinned `prover-x86v3clmul.s`: the
entry's own frame is 912 bytes; std's default thread stack is 2 MiB, line 238892; the resolved
non-recursive call chains of `leanvm_prover_prove` need 75,792 bytes.) The bound on the entries'
frames stays open (E4, `docs/ai/prover-fv/drafts/e4-frames-open.md`: 27 recursive call cycles and
83 unresolved indirect calls).

**Stack availability.** The end statements discharge the runtime's stack through the existing
contracts, not through constants of a C library: every runtime call gets `S` bytes below its RSP
(`RtPre`, `StackOk` at `S`, inside the entry's `S + frames`), and a dispatch's jobs get `S'` bytes
under `drain`'s contract, which `RuntimeContracts` gives at every `S'` with `S ≤ S' ≤ Sw`
(`RuntimeContracts.contracts`, `ProverAsm/Runtime/Mono.lean`). So the composition needs the job's
budget `S'` (the job's frames above `S`) below `Sw`, and the entry's frames down to every runtime
call or dispatch below `frames`.

**Evidence: dev evidence (native axioms).** The witness host decides its layout with
`heavy_decide` (`LibcWitness/Host.lean`), which the default build runs as `native_decide`, so these
theorems depend on its auxiliary axioms, which `#guard_axioms` below admits in that mode. The
kernel-mode build (`lake-build.py --kernel-checks`) does not pass yet: `host_all`
(`LibcWitness/Host.lean`) does not reduce in the kernel, as `mkX64Host`'s body is not exposed
outside `Bridge/Elf/X64/BinaryBridge.lean`. Until it does, this witness is not kernel-checked.
-/

@[expose] public section

namespace ProverAsm.Witness.EntryJoint

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open LeanVM.Prover.Exec LeanVM.Protocol.KeccakHash ProverAsm.Statement

/-! ## The entry state -/

/-- The input's struct, its 24 words: the instruction area at `objA + 0x100`, one instruction, the
rest zero. -/
def ws0 : List Nat := [0x38000100, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

/-- The objects' base: the input's struct, its instruction area at `0x100`, the output's struct at
`0x200`. -/
abbrev objA : BitVec 64 := 0x38000000#64

/-- RSP at entry. -/
abbrev rsp0 : BitVec 64 := 0x80000008#64

/-- Byte `k` of the objects: the words `ws0`, little-endian, then zeros. -/
def objByte (k : Nat) : UInt8 := UInt8.ofNat (ws0.getD (k / 8) 0 / 256 ^ (k % 8) % 256)

/-- The stack's lowest byte for `n` bytes below RSP. -/
abbrev stackLo (n : Nat) : BitVec 64 := rsp0 - BitVec.ofNat 64 n

/-- The entry's memory: `m0`'s, the objects' `0x220` bytes and the stack's `n + 8` zero bytes. -/
def mem (n : Nat) : DataMem :=
  Runtime.writeBytes (Runtime.writeBytes Runtime.LibcWitness.m0.dmem objA objByte 0x220)
    (stackLo n) (fun _ ↦ 0) (n + 8)

/-- **The entry state**: the input's struct at RDI, the output's at RSI, RSP `0x80000008`, the
direction flag at its default (clear). -/
def st (n : Nat) : MachineData where
  regs := { rsp := 0x80000008, rdi := 0x38000000, rsi := 0x38000200 }
  dmem := mem n

/-- The input: one `XOR` of the cells at offset `g^0`, no hints, no streams, a zero public input,
rate word `0`. -/
def x0 : Input where
  prog := ⟨0, Nat.zero_le _, fun _ ↦ .xor 1 1 1⟩
  adv := ⟨0, [], []⟩
  input := ⟨fun _ ↦ 0⟩
  rho := 0

/-- The input's bytes: the struct and the instruction area. -/
def R0 (p : BitVec 64) : Prop := InRange objA 0x200 p

/-! ## The memory -/

theorem rspOf_st (n : Nat) : rspOf (st n) = rsp0 := rfl

theorem rsp_toNat (n : Nat) : (rspOf (st n)).toNat = 0x80000008 := rfl

theorem inRange_iff {a q : BitVec 64} {n : Nat} (h : a.toNat + n ≤ 2 ^ 64) :
    InRange a n q ↔ a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + n := by
  unfold InRange
  rw [BitVec.toNat_sub]
  have := q.isLt
  have := a.isLt
  constructor <;> intro h' <;> omega

theorem mem_get (n : Nat) (hn : n ≤ 2 ^ 30) (p : BitVec 64) : (mem n).get? p =
    if 0x80000008 - n ≤ p.toNat ∧ p.toNat < 0x80000010 then some 0
    else if 0x38000000 ≤ p.toNat ∧ p.toNat < 0x38000220 then some (objByte (p.toNat - 0x38000000))
    else Runtime.LibcWitness.m0.dmem.get? p := by
  unfold mem
  rw [Runtime.get?_writeBytes _ _ _ _ _ (by omega), Runtime.get?_writeBytes _ _ _ _ _ (by decide)]
  by_cases h1 : 0x80000008 - n ≤ p.toNat ∧ p.toNat < 0x80000010
  · have : (p - stackLo n).toNat < n + 8 := by simp only [stackLo, rsp0]; bv_omega
    rw [ite_eq_left this, ite_eq_left h1]
  · have : ¬ (p - stackLo n).toNat < n + 8 := by simp only [stackLo, rsp0]; bv_omega
    rw [ite_eq_right this, ite_eq_right h1]
    by_cases h2 : 0x38000000 ≤ p.toNat ∧ p.toNat < 0x38000220
    · have e : (p - objA).toNat = p.toNat - 0x38000000 := by simp only [objA]; bv_omega
      rw [e, ite_eq_left (show p.toNat - 0x38000000 < 0x220 by omega), ite_eq_left h2]
    · have : ¬ (p - objA).toNat < 0x220 := by simp only [objA]; bv_omega
      rw [ite_eq_right this, ite_eq_right h2]

/-- Outside the stack and the objects, the memory is `m0`'s. -/
theorem mem_get_base {n : Nat} (hn : n ≤ 2 ^ 30) {p : BitVec 64}
    (h : p.toNat < 0x38000000 ∨ (0x38000220 ≤ p.toNat ∧ p.toNat < 0x40000008) ∨
      0x80000010 ≤ p.toNat) :
    (mem n).get? p = Runtime.LibcWitness.m0.dmem.get? p := by
  rw [mem_get n hn,
    ite_eq_right (show ¬ (0x80000008 - n ≤ p.toNat ∧ p.toNat < 0x80000010) by omega),
    ite_eq_right (show ¬ (0x38000000 ≤ p.toNat ∧ p.toNat < 0x38000220) by omega)]

theorem mem_get_stack {n : Nat} (hn : n ≤ 2 ^ 30) {p : BitVec 64} (h1 : 0x80000008 - n ≤ p.toNat)
    (h2 : p.toNat < 0x80000010) : (mem n).get? p = some 0 := by
  rw [mem_get n hn, ite_eq_left ⟨h1, h2⟩]

theorem mem_get_obj {n : Nat} (hn : n ≤ 2 ^ 30) {k : Nat} (hk : k < 0x220) :
    (mem n).get? (objA + BitVec.ofNat 64 k) = some (objByte k) := by
  have e : (objA + BitVec.ofNat 64 k).toNat = 0x38000000 + k := by simp only [objA]; bv_omega
  rw [mem_get n hn, e,
    ite_eq_right (show ¬ (0x80000008 - n ≤ 0x38000000 + k ∧ 0x38000000 + k < 0x80000010) by omega),
    ite_eq_left (show 0x38000000 ≤ 0x38000000 + k ∧ 0x38000000 + k < 0x38000220 by omega),
    Nat.add_sub_cancel_left]

theorem objByte_word {i j : Nat} (hj : j < 8) :
    objByte (8 * i + j) = UInt8.ofNat (ws0.getD i 0 / 256 ^ j % 256) := by
  unfold objByte
  rw [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]

theorem addr3 (a : BitVec 64) (x y z : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y + BitVec.ofNat 64 z =
      a + BitVec.ofNat 64 (x + y + z) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add]
  simp only [BitVec.add_assoc]

/-- **Words among the objects**: the words `ws` from byte `o` of the objects, in `R`, when they are
`ws0`'s from word `o / 8`. -/
theorem wordsAt_obj {n : Nat} (hn : n ≤ 2 ^ 30) (R : BitVec 64 → Prop) (o : Nat) (ws : List Nat)
    (ho : o % 8 = 0) (hlen : o + 8 * ws.length ≤ 0x220)
    (hw : ∀ i (h : i < ws.length), ws[i] = ws0.getD (o / 8 + i) 0)
    (hws : ∀ i (h : i < ws.length), ws[i] < 256 ^ 8)
    (hR : ∀ k, o ≤ k → k < o + 8 * ws.length → R (objA + BitVec.ofNat 64 k)) :
    WordsAt R (mem n) (objA + BitVec.ofNat 64 o) ws := by
  have e : (objA + BitVec.ofNat 64 o).toNat = 0x38000000 + o := by simp only [objA]; bv_omega
  refine ⟨by rw [e]; omega, fun i hi => ⟨hws i hi, fun j hj => ?_, fun j hj => ?_⟩⟩
  · have hj' : j < 8 := by simpa [leBytes] using hj
    show (mem n).get? (objA + BitVec.ofNat 64 o + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) = _
    rw [addr3, mem_get_obj hn (by omega), show o + 8 * i + j = 8 * (o / 8 + i) + j by omega,
      objByte_word hj', ← hw i hi]
    simp [leBytes]
  · have hj' : j < 8 := by simpa [leBytes] using hj
    show R (objA + BitVec.ofNat 64 o + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j)
    rw [addr3]
    exact hR _ (by omega) (by omega)

theorem r0_obj {k : Nat} (hk : k < 0x200) : R0 (objA + BitVec.ofNat 64 k) := by
  unfold R0 InRange
  have e : (objA + BitVec.ofNat 64 k - objA).toNat = k := by simp only [objA]; bv_omega
  rw [e]
  exact hk

theorem r0_iff (p : BitVec 64) : R0 p ↔ 0x38000000 ≤ p.toNat ∧ p.toNat < 0x38000200 :=
  inRange_iff (a := objA) (by decide)

theorem out_iff (p : BitVec 64) : InRange (objA + BitVec.ofNat 64 0x200) 32 p ↔
    0x38000200 ≤ p.toNat ∧ p.toNat < 0x38000220 :=
  inRange_iff (a := objA + BitVec.ofNat 64 0x200) (by decide)

theorem stack_iff {n : Nat} (hn : n ≤ 2 ^ 30) (p : BitVec 64) :
    InRange (rspOf (st n) - BitVec.ofNat 64 n) (n + 8) p ↔
      0x80000008 - n ≤ p.toNat ∧ p.toNat < 0x80000010 := by
  have e : (rspOf (st n) - BitVec.ofNat 64 n).toNat = 0x80000008 - n := by
    rw [rspOf_st]; simp only [rsp0]; bv_omega
  rw [inRange_iff (by rw [e]; omega), e]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

theorem buf_not {unit : Nat} (p : BitVec 64) : ¬ InRange 0#64 (unit * 0) p := by
  unfold InRange
  rw [Nat.mul_zero]
  exact Nat.not_lt_zero _

/-! ## The conjuncts -/

theorem inputAt (n : Nat) (hn : n ≤ 2 ^ 30) : InputAt R0 (mem n) objA x0 := by
  refine ⟨by decide, by decide, by decide,
    ⟨[zeros 12], [], [], [], [], [], []⟩, 0x38000100, 0, 0, 0, 0, 0, 0, 0, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨by simp [x0], fun i h h' => ?_⟩, ⟨[], List.Perm.refl _, .nil,
      ⟨rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩, rfl⟩,
      fun s h => absurd h List.not_mem_nil, ⟨rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩,
      rfl, rfl⟩
    have : i = 0 := by simp at h; omega
    subst this
    exact ⟨0, 0, 0, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, rfl⟩
  · have := wordsAt_obj hn R0 0 ws0 rfl (by decide) (by decide) (by decide)
      (fun k _ hk => r0_obj (by simp [ws0] at hk; omega))
    rw [show objA + BitVec.ofNat 64 0 = objA from rfl] at this
    exact this
  · refine ⟨by decide, fun _ => ⟨by decide, by decide, ?_⟩⟩
    rw [show BitVec.ofNat 64 0x38000100 = objA + BitVec.ofNat 64 0x100 from rfl]
    exact wordsAt_obj hn R0 0x100 (List.flatten [zeros 12]) rfl (by decide) (by decide) (by decide)
      (fun k _ hk => r0_obj (by simp [zeros] at hk; omega))
  · exact ⟨by decide, fun h => (h rfl).elim⟩
  · exact ⟨by decide, fun h => (h rfl).elim⟩
  · exact ⟨by decide, fun h => (h rfl).elim⟩
  · exact ⟨by decide, fun h => (h rfl).elim⟩
  · exact ⟨by decide, fun h => (h rfl).elim⟩
  · exact ⟨by decide, fun h => (h rfl).elim⟩
  · exact ⟨by decide, fun h => (h rfl).elim⟩

theorem outputAt (n unit : Nat) (hn : n ≤ 2 ^ 30) :
    OutputAt (mem n) (objA + BitVec.ofNat 64 0x200) 0#64 0 unit := by
  refine ⟨by decide, by decide, ?_, fun i hi => ?_, fun h => (h rfl).elim⟩
  · exact wordsAt_obj hn (fun _ ↦ True) 0x200 [(0#64 : BitVec 64).toNat, 0] rfl (by decide)
      (by decide) (by decide) (fun _ _ _ => trivial)
  · show ((mem n).get? (objA + BitVec.ofNat 64 0x200 + BitVec.ofNat 64 16 + BitVec.ofNat 64 i)).isSome
    rw [addr3, mem_get_obj hn (by omega)]
    rfl

theorem stackOk (n : Nat) (hn : n ≤ 2 ^ 30) {S : Nat} (hS : S ≤ n) : StackOk (st n) S := by
  refine ⟨by rw [rsp_toNat]; omega, by rw [rsp_toNat]; omega, fun i hi => ?_⟩
  have e : (rspOf (st n) - BitVec.ofNat 64 S + BitVec.ofNat 64 i).toNat = 0x80000008 - S + i := by
    rw [rspOf_st]; simp only [rsp0]; bv_omega
  show ((mem n).get? _).isSome
  rw [mem_get_stack hn (by rw [e]; omega) (by rw [e]; omega)]
  rfl

/-- `m0`'s memory: no byte above `0x40000008` is mapped. -/
theorem m0_none {p : BitVec 64} (h : 0x40000008 ≤ p.toNat) :
    (Runtime.LibcWitness.m0.dmem.get? p) = none := by
  show (Runtime.LibcWitness.memOf Runtime.LibcWitness.rsvByte Runtime.LibcWitness.heapByte).get? p = none
  rw [Runtime.LibcWitness.memOf_get]
  have h1 : ¬ (p - Runtime.LibcWitness.stk).toNat < 24 := by
    simp only [Runtime.LibcWitness.stk]; bv_omega
  have h2 : ¬ (p - Runtime.LibcWitness.gotW).toNat < 104 := by
    simp only [Runtime.LibcWitness.gotW]; bv_omega
  have h3 : ¬ (p - Runtime.LibcWitness.topoW).toNat < 0x1808 := by
    simp only [Runtime.LibcWitness.topoW]; bv_omega
  have h4 : ¬ (p - Runtime.LibcWitness.bumpW).toNat < 0x10000000 := by
    simp only [Runtime.LibcWitness.bumpW, Runtime.LibcWitness.bumpAddr]; bv_omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

/-- Every byte of `m0`'s memory is still mapped. -/
theorem kept {n : Nat} (hn : n ≤ 2 ^ 30) : Kept Runtime.LibcWitness.m0.dmem (mem n) := by
  intro p hp
  rw [mem_get n hn]
  by_cases h1 : 0x80000008 - n ≤ p.toNat ∧ p.toNat < 0x80000010
  · rw [ite_eq_left h1]; rfl
  · rw [ite_eq_right h1]
    by_cases h2 : 0x38000000 ≤ p.toNat ∧ p.toNat < 0x38000220
    · rw [ite_eq_left h2]; rfl
    · rw [ite_eq_right h2]; exact hp

/-- The runtime's ownership: the heap. -/
theorem own_iff (p : BitVec 64) :
    Runtime.LibcWitness.σ0.own p ↔ 0x10000000 ≤ p.toNat ∧ p.toNat < 0x20000000 := Iff.rfl

theorem rtPre (n : Nat) (hn : n ≤ 2 ^ 30) {S : Nat} (hS : S ≤ n) :
    Runtime.RtPre Runtime.LibcWitness.wrt S Runtime.LibcWitness.σ0 (st n) := by
  obtain ⟨-, hinv, hla, -, hg, -⟩ := Runtime.LibcWitness.rtPre_inhabited
  have hgot : ∀ l ∈ Runtime.runtimeSyms, ∀ i < 8,
      (mem n).get? (gotAddr l + BitVec.ofNat 64 i) =
        Runtime.LibcWitness.m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := by
    intro l hl i hi
    have := Runtime.LibcWitness.gotAddr_bounds hl hi
    exact mem_get_base hn (by omega)
  refine ⟨stackOk n hn hS,
    Runtime.LibcWitness.wrt.inv_frame _ _ _ hinv fun p hp => mem_get_base hn (by
      rw [own_iff] at hp; omega),
    Runtime.LibcWitness.LiveApart.kept hla (kept hn), fun p hp ho => ?_,
    Runtime.LibcWitness.GotSlots.frame hg hgot, fun l hl i hi hs => ?_⟩
  · rw [own_iff] at ho
    change (p - (rspOf (st n) - BitVec.ofNat 64 S)).toNat < S + 8 at hp
    rw [rspOf_st] at hp
    simp only [rsp0] at hp
    bv_omega
  · have := Runtime.LibcWitness.gotAddr_bounds hl hi
    change (_ - (rspOf (st n) - BitVec.ofNat 64 S)).toNat < S + 8 at hs
    rw [rspOf_st] at hs
    simp only [rsp0] at hs
    bv_omega

theorem runtimeContracts (S Sw : Nat) :
    Runtime.RuntimeContracts Runtime.LibcWitness.wrt S Sw
      (BitVec.ofNat 64 Runtime.LibcWitness.tlsBase) 0 0 := by
  refine ⟨Runtime.LibcWitness.contracts_hold S 0 0, fun S' _ _ => ?_, fun S' => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd, -⟩ :=
      Runtime.LibcWitness.contracts_hold S' 0 0
    exact hd
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ho⟩ :=
      Runtime.LibcWitness.contracts_hold S' 0 0
    exact ho

/-- The return address `0`'s bytes. -/
theorem wordBytes_zero : ∀ i (h : i < (wordBytes (UInt64.ofBitVec (0 : Int64).toBitVec)).length),
    (wordBytes (UInt64.ofBitVec (0 : Int64).toBitVec))[i] = 0 := by decide

theorem wordBytes_length : (wordBytes (UInt64.ofBitVec (0 : Int64).toBitVec)).length = 8 := by
  decide

/-! ## The witness -/

/-- **`EntryPre` holds**: for every `S`, `Sw`, `frames` with `S + frames ≤ 2^30` and every unit,
the entry state `st (S + frames)` meets all of `EntryPre`'s conjuncts on the witness host. -/
theorem entryPre_joint (S Sw frames unit : Nat) (h : S + frames ≤ 2 ^ 30) :
    ∃ (x : Input) (R own : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (m : MachineData)
      (retAddr : Int64),
      @EntryPre Runtime.LibcWitness.host S Sw (S + frames) unit x R own buf cap m retAddr := by
  have hn := h
  refine ⟨x0, R0, Runtime.LibcWitness.σ0.own, 0#64, 0, st (S + frames), 0, ?_⟩
  refine ⟨inputAt _ hn, outputAt _ unit hn, stackOk _ hn (Nat.le_refl _),
    by simp only [rsp_toNat],
    rfl, fun i hi => ?_, ⟨Runtime.LibcWitness.wrt, Runtime.LibcWitness.σ0,
      BitVec.ofNat 64 Runtime.LibcWitness.tlsBase, 0, 0, runtimeContracts S Sw,
      rtPre _ hn (Nat.le_add_right _ _), rfl⟩, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hq => ?_⟩
  · have hi' : i < 8 := by rw [wordBytes_length] at hi; exact hi
    rw [wordBytes_zero i hi, rspOf_st]
    exact mem_get_stack hn (by simp only [rsp0]; bv_omega) (by simp only [rsp0]; bv_omega)
  · have h0 := (r0_iff p).mp hp
    refine ⟨fun h' => ?_, buf_not p, fun h' => ?_, fun h' => ?_⟩
    · have := (out_iff p).mp h'; omega
    · have := (stack_iff hn p).mp h'; omega
    · have := (own_iff p).mp h'; omega
  · have h0 := (out_iff p).mp hp
    refine ⟨buf_not p, fun h' => ?_, fun h' => ?_⟩
    · have := (stack_iff hn p).mp h'; omega
    · have := (own_iff p).mp h'; omega
  · exact absurd hp (buf_not p)
  · obtain ⟨h1, h2⟩ := hq
    show ((mem (S + frames)).get? p).isNone
    rw [mem_get_base hn (by omega), m0_none (by omega)]
    rfl

/-! ## The budget parameters, an arithmetic example

No claim that a real C library or deployment meets these values: they show only that the abstract
parameters `S`, `Sw` and `frames` of `Theorems` can take values with `S ≤ Sw` and a feasible stack
`S + frames ≤ 2^64 - 8`, at which `EntryPre` holds. -/

/-- The example's runtime budget `S`. -/
def exS : Nat := 65536

/-- The example's worker stack `Sw`. -/
def exSw : Nat := 2031616

/-- The example's entry frames `frames`: a budget, its proof open (E4). -/
def exFrames : Nat := 1048576

theorem example_budget : exS ≤ exSw ∧ exS + exFrames ≤ 2 ^ 64 - 8 := by decide

/-- `EntryPre` at the example's values, for `prove` (unit `1`) and `execute` (unit `8`). -/
theorem entryPre_example (unit : Nat) :
    ∃ (x : Input) (R own : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (m : MachineData)
      (retAddr : Int64),
      @EntryPre Runtime.LibcWitness.host exS exSw (exS + exFrames) unit x R own buf cap m
        retAddr :=
  entryPre_joint exS exSw exFrames unit (by decide)

#guard_axioms entryPre_joint
#guard_axioms example_budget
#guard_axioms entryPre_example

end ProverAsm.Witness.EntryJoint

end
