module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.Cb
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# C1.03:normInverse

`Deployment.C1.Target.normInverse`: the inverse through the norm. `c1` is algebra on limbs (`normQuotient`): `c · k⁻¹` is `c` times the product of the two Frobenius images of `k`, scaled by the `F64` inverse of the norm. It says nothing of the machine; its four equations define the ghosts `m`, `i`, `t`, `q`.
`c2` (`normQuotientRun`) is the run of the segment walk's `MUL` handler from directive 8641 to 8805. The row stops at its first arrival (`mul`), and checks what a record shows of its premises.

**This row is partial**: the premises on the walk's context `c : OpCtx` (`HIn`, `OpPre`, `ArithFrame`, `SameRanges`, `InvPre`, `Ne`) need the walk's model of the segment's memory (`SegMem`, the row tables, the handler's locals) read from the record, a decoder that no check has yet; they stay `.todo`. `ρ : RunCfg` is the model's choice of access sets: its premises are `free: ρ`.

The variables: `k`, `c`, `ρ` and the rest are the model's (free), but for the placement `k` of the segment function (the host's):

- `k : F192`: the model's ghost
- `c : F192`: the model's ghost
- `m : F192`: the model's ghost
- `t : F192`: the model's ghost
- `q : F192`: the model's ghost
- `i : BitVec 64`: the model's ghost
- `ρ : RunCfg`: the model's ghost
- `k : ℕ`: the model's ghost
- `c : OpCtx`: the model's ghost
- `aa : ℕ`: the model's ghost
- `ab : ℕ`: the model's ghost
- `ac : ℕ`: the model's ghost
- `s : SegMem GPow`: the model's ghost
- `ha : Bool`: the model's ghost
- `vk : E`: the model's ghost
- `vc : E`: the model's ghost
- `m : MachineData`: the model's ghost

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

- c1:q.toE = c.toE * k.toE⁻¹
- c2:Eventually ρ.tr (fun st => st.pc = addrOf (k + 8805) ∧ BPutPre c aa ab ac s (cellT ha aa ab) (vc * vk⁻¹) st.data ∨ ρ.Stp st) { data := m, pc := addrOf (k + 8641) }
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- The symbol of the segment walk, where the `MUL` handler is. -/
def segmentSym : String := "_RINvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute4walkNtNtB4_8segments7SegmentEB6_"

/-- The stop: the handler's entry. -/
def mulStop : String := s!"{segmentSym}@8641"

def rowC1_03_normInverse : Row where
  id := "C1.03:normInverse"
  thm := "Deployment.C1.Target.normInverse"
  work := ["C1.03:normInverse"]
  stops := [{ id := mulStop, sym := some segmentSym, directive := some 8641 }]
  premises := [
      -- `c1:eq_m` [plain]: m = mul k.frobenius k.frobenius.frobenius
      .notChecked "c1:eq_m" "free: m (the equation defines it; the ghosts of c1 are the model's)",
      -- `c1:eq_i` [plain]: i = inv64 (mul k m).c0
      .notChecked "c1:eq_i" "free: i (the equation defines it; the ghosts of c1 are the model's)",
      -- `c1:eq_t` [plain]: t = mulBase m i
      .notChecked "c1:eq_t" "free: t (the equation defines it; the ghosts of c1 are the model's)",
      -- `c1:eq_q` [plain]: q = mul c t
      .notChecked "c1:eq_q" "free: q (the equation defines it; the ghosts of c1 are the model's)",
      -- `c2:Ok` [contract]: ρ.Ok
      -- `c2:Ok.stop` [plain]: ∀ (st : MachineState), AtAllocFailure st → AbortStop st → ρ.Stp st
      .notChecked "c2:Ok.stop" "free: ρ (the run's access sets, the model's choice)",
      -- `c2:Ok.run` [contract]: ∀ (s : MachineState) (P : Post), Eventually (step1Acc (ρ.Rd s.data.dmem) (ρ.Wr s.data.dmem) exe) P s → Eventually ρ.tr P s
      .notChecked "c2:Ok.run" "a contract over all states",
      -- `c2:Ok.own` [plain]: ∀ (d : DataMem) (q : BitVec 64), ρ.RB q → ρ.Rd d q
      .notChecked "c2:Ok.own" "free: ρ (the run's access sets, the model's choice)",
      -- `c2:Ok.ownW` [plain]: ∀ (d : DataMem) (q : BitVec 64), ρ.WB q → ρ.Wr d q
      .notChecked "c2:Ok.ownW" "free: ρ (the run's access sets, the model's choice)",
      -- `c2:Ok.stk` [plain]: ∀ (d : DataMem) (q : BitVec 64), ρ.Stk q → ρ.Rd d q ∧ ρ.Wr d q
      .notChecked "c2:Ok.stk" "free: ρ (the run's access sets, the model's choice)",
      -- `c2:Ok.live` [plain]: ∀ (σ : RtState) (d : DataMem), ρ.rt.Inv σ d → LiveApart σ d → ∀ (q : BitVec 64), InWords σ.live q → ρ.Rd d q ∧ (¬ρ.Frozen d q → ρ.Wr d q)
      .notChecked "c2:Ok.live" "free: ρ (the run's access sets, the model's choice)",
      -- `c2:Ok.got` [plain]: ∀ (d : DataMem), ∀ l ∈ runtimeSyms, l ≠ "__tls_get_addr" → ∀ (q : BitVec 64), InRange (gotAddr l) 8 q → ρ.Rd d q
      .notChecked "c2:Ok.got" "free: ρ (the run's access sets, the model's choice)",
      -- `c2:Ok.malloc` [contract]: ∀ (S : ℕ), ρ.rt.budget ≤ S → ∀ (σ : RtState), ρ.Fn S (label! "malloc") (fun m => RtPre ρ.rt S σ m ∧ 0 < (reg m rdi).toNat ∧ m.df =
      --   false) fun m m' => (∃ σ', Allocated ρ.rt S σ σ' m m' (reg m' rax) (reg m rdi).toNat (MallocAligned (reg m Reg64. …
      .notChecked "c2:Ok.malloc" "a contract over all states",
      -- `c2:Ok.calloc` [contract]: ∀ (S : ℕ), ρ.rt.budget ≤ S → ∀ (σ : RtState), ρ.Fn S (label! "calloc") (fun m => RtPre ρ.rt S σ m ∧ 0 < (reg m rdi).toNat * (reg m
      --   rsi).toNat ∧ m.df = false) fun m m' => CallocPost ρ.rt S σ m m' ∧ m'.df = false
      .notChecked "c2:Ok.calloc" "a contract over all states",
      -- `c2:Ok.realloc` [contract]: ∀ (S : ℕ), ρ.rt.budget ≤ S → ∀ (σ : RtState) (n0 : ℕ), ρ.Fn S (label! "realloc") (fun m => RtPre ρ.rt S σ m ∧ (reg m rdi, n0) ∈ σ.live
      --   ∧ (∀ i < n0, ¬scratchRet m S (reg m rdi + ofNat 64 i)) ∧ 0 < (reg m rsi).toNat ∧ m.df = false ∧ ∀ (q : BitVec 64), InRa …
      .notChecked "c2:Ok.realloc" "a contract over all states",
      -- `c2:Ok.free` [contract]: ∀ (S : ℕ), ρ.rt.budget ≤ S → ∀ (σ : RtState) (n : ℕ), ρ.Fn S (label! "free") (fun m => RtPre ρ.rt S σ m ∧ (reg m rdi, n) ∈ σ.live ∧ (∀ i <
      --   n, ¬scratchRet m S (reg m rdi + ofNat 64 i)) ∧ m.df = false ∧ ∀ (q : BitVec 64), InRange (reg m rdi) n q → ¬ρ.Froze …
      .notChecked "c2:Ok.free" "a contract over all states",
      -- `c2:Ok.memcpy` [contract]: ∀ (S : ℕ), ρ.rt.budget ≤ S → ρ.Fn S (label! "memcpy") (fun m => (MemcpyPre m ∧ StackOk m S ∧ m.df = false) ∧ (∀ (q : BitVec 64), InRange
      --   (reg m rsi) (reg m rdx).toNat q → ρ.Rd m.dmem q) ∧ ∀ (q : BitVec 64), InRange (reg m rdi) (reg m rdx).toNat q →  …
      .notChecked "c2:Ok.memcpy" "a contract over all states",
      -- `c2:Ok.memmove` [contract]: ∀ (S : ℕ), ρ.rt.budget ≤ S → ρ.Fn S (label! "memmove") (fun m => (MemmovePre S m ∧ m.df = false) ∧ (∀ (q : BitVec 64), InRange (reg m
      --   rsi) (reg m rdx).toNat q → ρ.Rd m.dmem q) ∧ ∀ (q : BitVec 64), InRange (reg m rdi) (reg m rdx).toNat q → ρ.Wr m.dmem q) fun m m …
      .notChecked "c2:Ok.memmove" "a contract over all states",
      -- `c2:Ok.memset` [contract]: ∀ (S : ℕ), ρ.rt.budget ≤ S → ρ.Fn S (label! "memset") (fun m => (MemsetPre m ∧ StackOk m S ∧ m.df = false) ∧ ∀ (q : BitVec 64), InRange
      --   (reg m rdi) (reg m rdx).toNat q → ρ.Wr m.dmem q) fun m m' => UpToScratch S MemsetPost m m' ∧ m'.df = false
      .notChecked "c2:Ok.memset" "a contract over all states",
      -- `c2:HIn` [plain]: HIn ρ c.toHCtx
        -- `c2:HIn.toHBytes` [plain]: HBytes ρ c.toHCtx
        -- `c2:HIn.room` [plain]: Room ρ c.s 1 1
      .notChecked "c2:HIn.toHBytes" "open: needs the walk's context c decoded from the record (HBytes, Room over the segment memory): no check yet",
      .notChecked "c2:HIn.room" "open: needs the walk's context c decoded from the record (HBytes, Room over the segment memory): no check yet",
      -- `c2:Placed` [plain]: Placed code k
        -- `c2:Placed.IsInfixAt` [plain]: IsInfixAt prog k
        -- `c2:Placed.forall` [plain]: ∀ (j : ℕ) (h : j < length), labelFirst k j code[j]
      placedAt "c2:Placed" mulStop ProverX64V3Clmul.Execute.SegmentsSegment.code,
      -- `c2:InvE` [contract]: InvE ρ
      .notChecked "c2:InvE" "a contract over all states",
      -- `c2:le` [plain]: invStack ≤ c.S
      .notChecked "c2:le" "free: c.S (the handler's callee stack, the model's choice)",
      -- `c2:OpPre` [plain]: OpPre c
        -- `c2:OpPre.toHCore` [plain]: HCore c.toHCtx
        -- `c2:OpPre.regs` [plain]: OpRegs c
        -- `c2:OpPre.opLocals` [plain]: OpLocals c.m0.dmem c.R c.pc c.fp c.cnt
        -- `c2:OpPre.rows` [plain]: RowsAt c.σ c.m0.dmem c.R c.s.seg c.rs
        -- `c2:OpPre.pending` [plain]: c.s.seg.pending = #[] ∧ c.s.seg.nbump = 0
        -- `c2:OpPre.rowsSeg` [plain]: ∀ b ∈ rowBlocks c.rs, ∀ r ∈ c.regs, Apart b.1 b.2 r.1 r.2
        -- `c2:OpPre.rowsEmpty` [plain]: ∀ b ∈ rowBlocks c.rs, ∀ e ∈ emptyCtrls c.h, Apart b.1 b.2 e 16
        -- `c2:OpPre.rowsTable` [plain]: OffTable c.tb (rowBlocks c.rs)
        -- `c2:OpPre.rowsStack` [plain]: ∀ b ∈ rowBlocks c.rs, Apart b.1 b.2 (c.R - 8#64 - ofNat 64 c.S) (c.S + 16)
      .notChecked "c2:OpPre.toHCore" "open: needs the walk's context c decoded from the record (HCore, the op's registers and locals, RowsAt, the row blocks): no check yet",
      .notChecked "c2:OpPre.regs" "open: needs the walk's context c decoded from the record (HCore, the op's registers and locals, RowsAt, the row blocks): no check yet",
      .notChecked "c2:OpPre.opLocals" "open: needs the walk's context c decoded from the record (HCore, the op's registers and locals, RowsAt, the row blocks): no check yet",
      .notChecked "c2:OpPre.rows" "open: needs the walk's context c decoded from the record (HCore, the op's registers and locals, RowsAt, the row blocks): no check yet",
      .notChecked "c2:OpPre.pending" "open: needs the walk's context c decoded from the record (HCore, the op's registers and locals, RowsAt, the row blocks): no check yet",
      .notChecked "c2:OpPre.rowsSeg" "open: needs the walk's context c decoded from the record (HCore, the op's registers and locals, RowsAt, the row blocks): no check yet",
      .notChecked "c2:OpPre.rowsEmpty" "open: needs the walk's context c decoded from the record (HCore, the op's registers and locals, RowsAt, the row blocks): no check yet",
      .notChecked "c2:OpPre.rowsTable" "open: needs the walk's context c decoded from the record (HCore, the op's registers and locals, RowsAt, the row blocks): no check yet",
      .notChecked "c2:OpPre.rowsStack" "open: needs the walk's context c decoded from the record (HCore, the op's registers and locals, RowsAt, the row blocks): no check yet",
      -- `c2:ArithFrame` [plain]: ArithFrame c
        -- `c2:ArithFrame.WordAt` [plain]: WordAt c.m0.dmem (c.R + 176#64) 8 (c.sa + 48#64).toNat
        -- `c2:ArithFrame.WordAt#2` [plain]: WordAt c.m0.dmem (c.R + 488#64) 8 (c.sa + 24#64).toNat
        -- `c2:ArithFrame.WordAt#3` [plain]: WordAt c.m0.dmem (c.R + 88#64) 8 c.prog
      .notChecked "c2:ArithFrame.WordAt" "open: needs c.R, c.sa, c.prog read at the handler's frame: no check yet",
      .notChecked "c2:ArithFrame.WordAt#2" "open: needs c.R, c.sa, c.prog read at the handler's frame: no check yet",
      .notChecked "c2:ArithFrame.WordAt#3" "open: needs c.R, c.sa, c.prog read at the handler's frame: no check yet",
      -- `c2:SameRanges` [plain]: c.s.SameRanges s
        -- `c2:SameRanges.own` [plain]: s.seg.own = c.s.seg.own
        -- `c2:SameRanges.next` [plain]: s.seg.next = c.s.seg.next
        -- `c2:SameRanges.parLo` [plain]: s.seg.parLo = c.s.seg.parLo
      .notChecked "c2:SameRanges.own" "open: needs the segment model's ranges decoded from the record: no check yet",
      .notChecked "c2:SameRanges.next" "open: needs the segment model's ranges decoded from the record: no check yet",
      .notChecked "c2:SameRanges.parLo" "open: needs the segment model's ranges decoded from the record: no check yet",
      -- `c2:Ne` [plain]: vk ≠ 0
      .notChecked "c2:Ne" "open: needs vk read from r13, the word at R+144 and r14, and the check that it is not zero: no check yet",
      -- `c2:InvPre` [plain]: InvPre c aa ab ac s ha vk vc m
        -- `c2:InvPre.toMulMid` [plain]: MulMid c aa ab ac s m
        -- `c2:InvPre.k0` [plain]: reg m r13 = vk.c0.lane.toBitVec
        -- `c2:InvPre.k1` [plain]: WordAt m.dmem (c.R + 144#64) 8 vk.c1.lane.toNat
        -- `c2:InvPre.k2` [plain]: reg m r14 = vk.c2.lane.toBitVec
        -- `c2:InvPre.vcW` [plain]: WordAt m.dmem (c.R + 160#64) 8 vc.c0.lane.toNat ∧ WordAt m.dmem (c.R + 168#64) 8 vc.c1.lane.toNat ∧ WordAt m.dmem (c.R + 472#64) 8
        --   vc.c2.lane.toNat
        -- `c2:InvPre.code` [plain]: ∃ b, WordAt m.dmem (c.R + 64#64) 1 b ∧ (b = 2 ↔ ha = true)
      .notChecked "c2:InvPre.toMulMid" "open: needs MulMid (the multiply's state) and vk, vc read at the handler's frame: no check yet",
      .notChecked "c2:InvPre.k0" "open: needs MulMid (the multiply's state) and vk, vc read at the handler's frame: no check yet",
      .notChecked "c2:InvPre.k1" "open: needs MulMid (the multiply's state) and vk, vc read at the handler's frame: no check yet",
      .notChecked "c2:InvPre.k2" "open: needs MulMid (the multiply's state) and vk, vc read at the handler's frame: no check yet",
      .notChecked "c2:InvPre.vcW" "open: needs MulMid (the multiply's state) and vk, vc read at the handler's frame: no check yet",
      .notChecked "c2:InvPre.code" "open: needs MulMid (the multiply's state) and vk, vc read at the handler's frame: no check yet"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
