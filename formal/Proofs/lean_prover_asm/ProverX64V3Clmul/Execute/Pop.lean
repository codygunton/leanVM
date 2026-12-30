module

public import ProverX64V3Clmul.Execute.Word
public import ProverAsm.Runtime.LibcWitness.Heap
public import Elf.X64.Sym.Cfg.Acc
public import Bridge.ProverX64V3Clmul.Code.Execute.StreamPop
public meta import Bridge.ProverX64V3Clmul.Code.Execute.StreamPop
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Stream::pop` (x86-64)

`<cpu::execute::Stream>::pop(&mut self, len)`, ingested as `ProverX64V3Clmul.Execute.StreamPop`:
the next entry of a witness stream, of `len` values. The `Stream` at RSI is 40 bytes: its name
(`&str`, 16 bytes), its entries (`Option<&[Vec<F192>]>`, the slice's pointer at `16`, null for
`None`, and its length at `24`) and the next entry's index at `32`. The result at RDI is a
`Result<&[F192], Fault>`: `Ok` is the word `-1` in its first 4 bytes (the niche of `Fault`'s tag),
the slice's pointer at `8` and length at `16`. `len` is EDX. An entry is a `Vec<F192>`, 24 bytes:
capacity, pointer, length.

The contract is the success path, which is the one the executor takes on a valid input: the stream
has entries, an entry at its index, and that entry has `len` values (`PopPre`). Its other paths
build a `Fault::Witness` message through `alloc::fmt::format`, and the walk shows them unreachable
from the precondition. `pop_spec`: the result is `Ok` of the entry's buffer and length, and the
index advances (`PopPost`).
-/

namespace ProverX64V3Clmul.Execute.Pop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.Execute.StreamPop ProverX64V3Clmul.Execute.Word
open ProverAsm.Runtime.LibcWitness (wordAt_of_byteOf load_of_wordAt wordOf_lt)

@[expose] public section

/-- The function's frame: two pushes and 280 bytes of locals. -/
def popFrame : Nat := 296

/-- The stream's entries: the slice's pointer. -/
def entriesOf (m : MachineData) : BitVec 64 :=
  BitVec.ofNat 64 (wordOf m.dmem (reg m .rsi + 16#64) 8)

/-- The stream's next entry's index. -/
def nextOf (m : MachineData) : Nat := wordOf m.dmem (reg m .rsi + 32#64) 8

/-- The next entry's `Vec`: `24 · next` bytes into the entries. -/
def entryOf (m : MachineData) : BitVec 64 := entriesOf m + BitVec.ofNat 64 (24 * nextOf m)

/-- **`Stream::pop`'s precondition, its success path**: the stack of the frame and the return
address; the result's 24 bytes, the stream's 40 and the next entry's `Vec` data memory that does
not wrap, the result and the stream apart from each other, from the frame and from the entry; the
stream has entries (`entries ≠ 0`), an entry at its index (`next < entries.len()`), and the entry
has `len` values. -/
structure PopPre (m : MachineData) : Prop where
  stack : StackOk m popFrame
  out : Mapped m.dmem (reg m .rdi) 24
  outNoWrap : NoWrap (reg m .rdi) 24
  self : Mapped m.dmem (reg m .rsi) 40
  selfNoWrap : NoWrap (reg m .rsi) 40
  entry : Mapped m.dmem (entryOf m) 24
  entryNoWrap : NoWrap (entryOf m) 24
  outFrame : Apart (reg m .rdi) 24 (stackBelow m popFrame) (popFrame + 8)
  selfFrame : Apart (reg m .rsi) 40 (stackBelow m popFrame) (popFrame + 8)
  outSelf : Apart (reg m .rdi) 24 (reg m .rsi) 40
  entryFrame : Apart (entryOf m) 24 (stackBelow m popFrame) (popFrame + 8)
  outEntry : Apart (reg m .rdi) 24 (entryOf m) 24
  selfEntry : Apart (reg m .rsi) 40 (entryOf m) 24
  some : entriesOf m ≠ 0
  next : nextOf m < wordOf m.dmem (reg m .rsi + 24#64) 8
  len : wordOf m.dmem (entryOf m + 16#64) 8 = (reg m .rdx).toNat % 2 ^ 32

/-- **`Stream::pop`'s postcondition**: the result `Ok` (its first 4 bytes the word `-1`) of the
entry's buffer and length, the index one more; memory otherwise the same but the frame; the
callee-saved registers kept; the direction flag as at the call. -/
def PopPost (m m' : MachineData) : Prop :=
  WordAt m'.dmem (reg m .rdi) 4 (2 ^ 32 - 1) ∧
    WordAt m'.dmem (reg m .rdi + 8#64) 8 (wordOf m.dmem (entryOf m + 8#64) 8) ∧
    WordAt m'.dmem (reg m .rdi + 16#64) 8 (wordOf m.dmem (entryOf m + 16#64) 8) ∧
    WordAt m'.dmem (reg m .rsi + 32#64) 8 ((nextOf m + 1) % 2 ^ 64) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange (stackBelow m popFrame) popFrame p ∨
      InRange (reg m .rdi) 24 p ∨ InRange (reg m .rsi + 32#64) 8 p) ∧
    Saved m m' ∧ m'.df = m.df

/-- The next entry's `Vec`, as the code computes it. -/
def entryA : Sym :=
  .bin .add .W64 (.load 2 16 8)
    (.bin .mul .W64 (.bin .add .W64 (.load 2 32 8) (.bin .mul .W64 (.load 2 32 8) (.lit 2))) (.lit 8))

/-- The entry: region 0 the frame and the return address, 1 the result, 2 the stream, 3 the next
entry's `Vec`, read-only. -/
def popS : SState :=
  initRo [3] [304, 24, 40, 24] [(.rsp, .ptr 0 296), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)] [] []
    [(entryA, 3, 0)]

end

set_option Elab.async false

sym_walk wPop := run code (jumpTable code) [] 0 popS

public section

/-! ## The walk's leaves -/

/-- The success leaf's writes: the result, the index, and the frame. -/
theorem pop_mem : wPop.S3.mem =
    [⟨1, 0, 4, .lit 4294967295⟩, ⟨1, 16, 8, .load 3 16 8⟩, ⟨1, 8, 8, .load 3 8 8⟩,
      ⟨2, 32, 8, .bin .add .W64 (.load 2 32 8) (.lit 1)⟩, ⟨0, 96, 8, .load 2 8 8⟩,
      ⟨0, 88, 8, .load 2 0 8⟩, ⟨0, 20, 4, .un .trunc .W32 (.reg .rdx)⟩,
      ⟨0, 280, 8, .reg .rbx⟩, ⟨0, 288, 8, .reg .r14⟩] := by decide +kernel
theorem pop_rsp : wPop.S3.reg .rsp = some (.ptr 0 ((popFrame + 8 : Nat) : Int)) := by
  decide +kernel
theorem pop_keeps : keeps popS wPop.S3 = true := by decide +kernel

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- `x + 2 x`, times 8: `24 x`. -/
theorem entry_off (n : Nat) :
    BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 n)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8) =
      BitVec.ofNat 64 (24 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show 24 * n = (n + n * 2) * 8 by omega, BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_mul]

omit [Kraken.Labels] in
/-- The `n` bytes of a value `x < 256 ^ n` written little-endian are its word. -/
theorem wordAt_of_write {d : DataMem} {a x : BitVec 64} {n : Nat}
    (h : BytesAt d a ((List.range n).map (byteOf x))) (hx : x.toNat < 256 ^ n) :
    WordAt d a n x.toNat :=
  wordAt_of_digits hx fun i hi ↦ by
    have := h i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this, ProverAsm.Runtime.LibcWitness.byteOf_eq]

/-- A load of 8 bytes, as a number: the word there. -/
theorem toNat_load {env : Env} {r off : Nat} :
    (env.load r off 8).toNat = wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) 8 := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt _ _)]

end

/-! ## The contract -/

section
variable [Host] {k : Nat}

/-- **`Stream::pop`'s run on its success path**, every step within `Rd` and `Wr`: these hold the frame, the result
and the stream, and `Rd` the next entry's `Vec`. -/
theorem pop_acc (hp : Placed code k) {Rd Wr : BitVec 64 → Prop} {m : MachineData} (h : PopPre m)
    (hs : ∀ q, scratchRet m popFrame q ∨ InRange (reg m .rdi) 24 q ∨ InRange (reg m .rsi) 40 q → Rd q ∧ Wr q)
    (he : ∀ q, InRange (entryOf m) 24 q → Rd q) :
    Eventually (step1Acc Rd Wr Host.exe)
      (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PopPost m st.data)
      ⟨m, Kraken.label! entryLabel⟩ := by
  rw [hp.label entry_at, show entryOffset = 0 by decide +kernel]
  let env : Env := { frameEnv m m popFrame [(reg m .rdi, 24), (reg m .rsi, 40), (entryOf m, 24)]
    with roRegions := [3] }
  have hwf : env.WFRo := by
    refine (Env.wf_of (env := env) ⟨⟨h.stack.2.2, frame_noWrap h.stack⟩, ⟨h.out, h.outNoWrap⟩,
      ⟨h.self, h.selfNoWrap⟩, ⟨h.entry, h.entryNoWrap⟩, trivial⟩ ?_).toWFRo
    simp only [env, frameEnv, Env.ofMachine, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_imp_iff,
      implies_true]
    exact ⟨⟨h.outFrame.symm, h.selfFrame.symm, h.entryFrame.symm⟩, ⟨h.outSelf, h.outEntry⟩,
      h.selfEntry⟩
  have hb2 : env.base 2 = reg m .rsi := rfl
  have hent : env.load 2 16 8 = entriesOf m := ProverX64V3Clmul.Pool.load_eq_wordOf env 2 16
  have hnext : env.load 2 32 8 = BitVec.ofNat 64 (nextOf m) :=
    ProverX64V3Clmul.Pool.load_eq_wordOf env 2 32
  have hlen : env.load 2 24 8 = BitVec.ofNat 64 (wordOf m.dmem (reg m .rsi + 24#64) 8) :=
    ProverX64V3Clmul.Pool.load_eq_wordOf env 2 24
  have hm0 : Match env popS m := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ trivial trivial
      ⟨?_, trivial⟩
    · exact ((frame_rsp (m0 := m) (m := m) popFrame 0).trans (BitVec.add_zero _)).symm
    · exact (add_ofInt_zero' _).symm
    · exact (add_ofInt_zero' _).symm
    · show _ = entryOf m + _
      simp only [entryA, Sym.eval]
      rw [hent, hnext, entry_off, add64_eval, add_ofInt_zero']
      rfl
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i) ∧ (r ∉ env.roRegions → Wr (b + BitVec.ofNat 64 i)) := by
    intro r b n hr i hi
    have hin := Cfg.inRange_base_add (b := b) hi
    rcases r with _ | _ | _ | _ | r
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
      exact (hs _ (.inl hin)).imp id fun h _ ↦ h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
      exact (hs _ (.inr (.inl hin))).imp id fun h _ ↦ h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
      exact (hs _ (.inr (.inr hin))).imp id fun h _ ↦ h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
      exact ⟨he _ hin, fun h ↦ absurd (List.mem_singleton_self 3) h⟩
    · exact absurd hr (by simp [env, frameEnv, Env.ofMachine])
  refine walk_thenAcc hp wPop hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ (fun r b n hr i hi ↦ (hreg r b n hr i hi).1)
    (fun r b n hr hro i hi ↦ (hreg r b n hr i hi).2 hro) rfl hm0 ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- No entries.
    rintro st ⟨-, ⟨hc, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval, hent, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      BitVec.and_self, beq_iff_eq] at hc
    exact h.some hc
  · -- Past the entries.
    rintro st ⟨-, ⟨hc, -, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, toNat_load,
      Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hc
    exact hc h.next
  · -- An entry of another length.
    rintro st ⟨-, ⟨hc, -, -, -⟩, -⟩
    exfalso
    have htr : (Sym.un .trunc .W32 (.reg .rdx)).eval env =
        BitVec.ofNat 64 ((reg m .rdx).toNat % 2 ^ 32) := by
      apply BitVec.eq_of_toNat_eq
      simp only [Sym.eval, UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Width.bits]
      rfl
    simp only [SBool.eval, CmpOp.apply, low_W64, htr, Bool.not_eq_eq_eq_not, Bool.not_true,
      beq_eq_false_iff_ne] at hc
    apply hc
    show env.load 3 16 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    exact congrArg (BitVec.ofNat 64) h.len
  · rintro st ⟨hm, -, hpc⟩
    obtain ⟨hret, hrsp⟩ := ret_done h.stack hm pop_rsp hpc
    have hw : ∀ o n (v : Sym), ∀ (r : Nat) (b : BitVec 64) (sz : Nat), env.regions[r]? = some (b, sz) →
        o + n ≤ sz → (∀ i < n, findWrite r (o + i) wPop.S3.mem = some (v, i)) →
        BytesAt st.data.dmem (b + BitVec.ofNat 64 o) ((List.range n).map (byteOf (v.eval env))) :=
      fun o n v r b sz hb hle hf ↦ hm.bytesAt_write hb hle hf
    refine .done _ ⟨hret, hrsp, ?_, ?_, ?_, ?_, ?_, saved_ro hm0 hm hwf rfl pop_keeps,
      hm.df.trans hm0.df.symm⟩
    · have := hw 0 4 (.lit 4294967295) 1 (reg m .rdi) 24 rfl (by decide) fun i hi ↦ by
        rw [pop_mem]; interval_cases i <;> rfl
      rw [add_ofNat_zero'] at this
      exact wordAt_of_write this (by simp only [Sym.eval, BitVec.toNat_ofNat]; decide)
    · have := hw 8 8 (.load 3 8 8) 1 (reg m .rdi) 24 rfl (by decide) fun i hi ↦ by
        rw [pop_mem]; interval_cases i <;> rfl
      have hv := wordAt_of_byteOf this
      rwa [Sym.eval, toNat_load] at hv
    · have := hw 16 8 (.load 3 16 8) 1 (reg m .rdi) 24 rfl (by decide) fun i hi ↦ by
        rw [pop_mem]; interval_cases i <;> rfl
      have hv := wordAt_of_byteOf this
      rwa [Sym.eval, toNat_load] at hv
    · have := hw 32 8 (.bin .add .W64 (.load 2 32 8) (.lit 1)) 2 (reg m .rsi) 40 rfl (by decide)
        fun i hi ↦ by rw [pop_mem]; interval_cases i <;> rfl
      have hv := wordAt_of_byteOf this
      rwa [Sym.eval, Sym.eval, Sym.eval, add64_eval, BitVec.toNat_add, toNat_load,
        BitVec.toNat_ofNat] at hv
    · intro p hp
      refine hm.get?_mem0_ro hwf fun hwr ↦ hp ?_
      obtain ⟨w, hwm, b, sz, hb, h1, h2⟩ := hwr
      have hfr := frame_noWrap h.stack
      rw [show popFrame = 296 from rfl] at hfr ⊢
      have hsn := h.selfNoWrap
      unfold NoWrap at hfr hsn
      rw [pop_mem] at hwm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwm
      rcases hwm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [env, frameEnv, Env.ofMachine, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb <;>
        obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
      · exact .inr (.inl ((inRange_iff h.outNoWrap).2 ⟨by omega, by omega⟩))
      · exact .inr (.inl ((inRange_iff h.outNoWrap).2 ⟨by omega, by omega⟩))
      · exact .inr (.inl ((inRange_iff h.outNoWrap).2 ⟨by omega, by omega⟩))
      · refine .inr (.inr ((inRange_iff ?_).2 ⟨?_, ?_⟩)) <;>
          rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
            toNat_add_ofNat _ _ (by omega)] <;> omega
      all_goals
        unfold popFrame at h1 h2
        exact .inl ((inRange_iff (by omega)).2 ⟨by omega, by omega⟩)

/-- **`Stream::pop` meets its contract** on its success path. -/
theorem pop_spec (hp : Placed code k) : Spec (Kraken.label! entryLabel) PopPre PopPost := fun _ h ↦
  (pop_acc hp (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) h (fun _ _ ↦ ⟨trivial, trivial⟩) fun _ _ ↦ trivial).step1

end

end

/-- info: 'ProverX64V3Clmul.Execute.Pop.pop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pop_spec

end ProverX64V3Clmul.Execute.Pop
