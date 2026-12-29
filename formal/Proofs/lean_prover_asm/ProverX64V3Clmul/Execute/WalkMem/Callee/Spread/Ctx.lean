module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StepCalls

/-!
# `Mem::spread` (x86-64): the run's context and invariant

`SCtx`: the call (`m0`, its runtime `σ0`, the `Mem` `x0` in the headers `hm0`, `TABLE`'s blocks
`tb0`, the word `v`, the stack `S` of the callees, `T = S + 352` of the call). The frame is at `F`,
`352` below the entry's RSP.

`SInv c s tmp m`: the run from `m0` to `m` is a `BStep` from the `Mem`'s blocks to the `Mem` `s.x`'s
blocks and the blocks `tmp` of `spread`'s own (its stack, the moved `Vec`, the error's), its writes
on the stack, in the `Mem`'s bytes and in the result; the `Mem` held, its program and pc kept;
`tmp` live, apart from the `Mem`'s regions, from each other and from `TABLE`.

`Src c p`: a byte a run may hand out: the runtime's, unmapped or a block's of the `Mem` at the start,
off the stack. A byte of a block held is one (`SInv.src`); what the call reads besides (its stack, `v`,
the sites, the constants, `TABLE`) is none, so stays apart from the blocks.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame apart_of_pairwise not_inRange_of_apart' isNone_of_kept
  not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.SegWalk (base_off handed_byte not_own_of_live inRange_of_lt)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow babyTable)

@[expose] public section

/-- **The call of `Mem::spread`**: its entry `m0`, the runtime `σ0`, the `Mem` `x0` in `hm0`,
`TABLE`'s blocks `tb0`, the word `v`; `S` bytes of stack for its callees. -/
structure SCtx where
  rt : Runtime
  S : Nat
  σ0 : RtState
  m0 : MachineData
  hm0 : MemHdrs
  x0 : Mem GPow
  tb0 : Option GPowHdr
  v : LeanVM.Parameters.E

namespace SCtx

/-- The call's stack. -/
abbrev T (c : SCtx) : Nat := c.S + 352

/-- The frame's base, `352` below the entry's RSP. -/
def F (c : SCtx) : BitVec 64 := rspOf c.m0 - 352#64

/-- The `Mem`. -/
def ma (c : SCtx) : BitVec 64 := reg c.m0 .rsi

/-- The word. -/
def vp (c : SCtx) : BitVec 64 := reg c.m0 .rcx

/-- The result. -/
def out (c : SCtx) : BitVec 64 := reg c.m0 .rdi

/-- The `Mem`'s blocks at the start. -/
def B0 (c : SCtx) : List Region := c.hm0.blocks c.x0

/-- The body's writes besides the blocks and `TABLE`: its stack, the `Mem`'s bytes and the
result. -/
def W (c : SCtx) (p : BitVec 64) : Prop :=
  scratch c.m0 c.T p ∨ InRange c.ma memBytes p ∨ InRange c.out SegWalk.errBytes p

/-- **A byte a run may hand out**: the runtime's, unmapped or a block's of the `Mem` at the start,
off the stack. -/
def Src (c : SCtx) (p : BitVec 64) : Prop :=
  (c.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.B0 p) ∧ ¬ scratchRet c.m0 c.T p

/-- The call's precondition. -/
def Pre [Kraken.Labels] (c : SCtx) : Prop :=
  MemCallPre c.rt c.T c.σ0 c.ma c.hm0 c.x0 c.tb0 c.m0 ∧
    ErrArgs c.σ0 c.T c.ma c.hm0 c.x0 c.tb0 c.v c.m0

end SCtx

/-- The `Mem`'s state in a run: the runtime, the headers, the `Mem`, `TABLE`'s blocks. -/
structure St where
  σ : RtState
  hm : MemHdrs
  x : Mem GPow
  tb : Option GPowHdr

/-- **The run from the call to `m`**: a `BStep` to the `Mem`'s blocks and `tmp`; the `Mem` held,
its program and pc kept, its empty table at the static group; `tmp` live, not empty, apart from
the `Mem`'s regions, from each other and from `TABLE`; the direction flag clear; the `Mem`'s table of
`g`'s powers the call's. -/
structure SInv [Kraken.Labels] (c : SCtx) (s : St) (tmp : List Region) (m : MachineData) : Prop where
  step : BStep c.rt c.T c.σ0 c.B0 c.tb0 c.W s.σ (s.hm.blocks s.x ++ tmp) s.tb c.m0 m
  held : MemHeld s.σ m.dmem c.ma s.hm s.x s.tb
  kept : MemKept c.ma c.m0 m
  mask : s.hm.t.mask = 0 → c.hm0.t.mask = 0 ∧ s.hm.ctrl = c.hm0.ctrl
  tmpLive : ∀ b ∈ tmp, b ∈ s.σ.live ∧ 0 < b.2 ∧ ∀ r ∈ memRegions c.ma s.hm s.x, Apart b.1 b.2 r.1 r.2
  tmpApart : tmp.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2
  tmpTable : OffTable s.tb tmp
  df : m.df = false
  g : s.x.g = c.x0.g

end

public section

variable [Kraken.Labels] {c : SCtx} {s : St} {tmp : List Region} {m : MachineData}

/-- A byte of a block held is one a run may hand out. -/
theorem SInv.src (h : SInv c s tmp m) (hP : c.Pre) {b : Region} (hb : b ∈ s.hm.blocks s.x ++ tmp)
    {p : BitVec 64} (hp : InRange b.1 b.2 p) : c.Src p := by
  rcases h.step.handed b hb with hb0 | hd
  · refine ⟨.inr (.inr ⟨b, hb0, hp⟩), fun hs ↦ ?_⟩
    have hap := hP.1.stack b (List.mem_cons_of_mem _ hb0)
    have hnw : NoWrap b.1 b.2 := hP.1.held.disj.1 b (List.mem_cons_of_mem _ hb0)
    exact not_inRange_of_apart' hnw (Calib.frame_noWrap hP.1.rt.1) hap hp hs
  · exact ⟨(handed_byte hd hp).1, (handed_byte hd hp).2.2⟩

/-- A byte the runtime owns during a run was one a run may hand out, or the stack's. -/
theorem SInv.own (h : SInv c s tmp m) {p : BitVec 64} (hp : s.σ.own p) :
    c.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.B0 p :=
  h.step.own hp

/-- **A byte nobody may hand out, nor write, keeps its value.** -/
theorem SInv.same (h : SInv c s tmp m) {p : BitVec 64} (ho : ¬ c.σ0.own p)
    (hm : (c.m0.dmem.get? p).isSome) (hB : ¬ InRegions c.B0 p) (hT : ¬ TableMem s.tb p)
    (hW : ¬ c.W p) : m.dmem.get? p = c.m0.dmem.get? p :=
  h.step.frame.2.2.2.1 p fun h' ↦ by
    rcases h' with h' | (h' | h' | h') | h' | h'
    · exact ho h'
    · exact hB h'
    · exact hT h'
    · exact hW h'
    · exact hB h'
    · exact not_isNone_of_isSome hm h'

omit [Kraken.Labels] in
/-- A byte of the stack is not one a run hands out. -/
theorem src_not_stack {p : BitVec 64} (hp : scratchRet c.m0 c.T p) : ¬ c.Src p := fun h ↦ h.2 hp

omit [Kraken.Labels] in
/-- A mapped byte, not the runtime's nor a block's of the `Mem` at the start, is not one a run hands
out. -/
theorem src_not_ext {p : BitVec 64} (ho : ¬ c.σ0.own p) (hm : (c.m0.dmem.get? p).isSome)
    (hB : ¬ InRegions c.B0 p) : ¬ c.Src p := fun h ↦ by
  rcases h.1 with h | h | h
  · exact ho h
  · exact not_isNone_of_isSome hm h
  · exact hB h

/-- **Apart from what a run hands out**: a range of which no byte is one is apart from a block
held. -/
theorem SInv.apart (h : SInv c s tmp m) (hP : c.Pre) {b : Region} (hb : b ∈ s.hm.blocks s.x ++ tmp)
    (hpos : 0 < b.2) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (hext : ∀ i < n, ¬ c.Src (a + BitVec.ofNat 64 i)) : Apart a n b.1 b.2 := by
  have hbl : b ∈ s.σ.live := by
    have := h.step.live b
    exact this.2 (.inr (List.mem_append_left _ hb))
  have hbnw : NoWrap b.1 b.2 := (h.step.frame.2.2.1.2.2 b hbl).2.1
  exact apart_symm (ProverX64V3Clmul.Hints.apart_of_notIn hpos hn hbnw fun i hi hin ↦
    hext i hi (h.src hP hb hin))

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
