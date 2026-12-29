module

public import ProverAsm.Layout.FillJob.Tramp.Task
public import ProverAsm.Witness.X64.Tramp.Run.Facts

/-!
# The fills' trampolines: the block piece's precondition

At the block's piece (`c67`, RSP the frame's base plus `8`) the piece's precondition holds (`Ok.blockPre`): the
frame's layout (`StdFrame`, the slots every trampoline's `FrameAt` names), the fill's invariant of the memory now
(`fillInv_transfer`, the claims' reads as at the entry), the padding block in the buffer, the piece's stack on the
claim's.

- `Ok.invNow`: the fill's invariant at every cut, whose reads are the entry's.
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Statement.Commit (off UsizeAt KsAt)
open ProverAsm.Contract.Layout
open ProverAsm.Witness.X64.Tramp (eq_add_of_inRange)
open ProverAsm.Witness.X64.Tramp.Run (wordAt_of_known)
open ProverAsm.Model.Witness.Tables (TableKind runRows Buf)

@[expose] public section

/-- **The frame at the block's piece**, the slots and registers every trampoline's `FrameAt` names: `32 t` in
`r32`, the trace rows' count in `rRows`, the height, `-32 t`, the block's row count, `32 t` twice, the closure, the
windows' array (also in RBX when `woRbx`), the extra words. -/
def StdFrame (O : Offs) (x : Ctx) (t : Nat) (m : MachineData) : Prop :=
  (reg m O.r32).toNat = runRows * t ∧ fillRows x.kind x.a.trace < 2 ^ 64 ∧
    (∀ r ∈ O.rRows, reg m r = BitVec.ofNat 64 (fillRows x.kind x.a.trace)) ∧ slotAt m O.h x.a.height ∧
    slotAt m O.n32 ((2 ^ 64 - runRows * t) % 2 ^ 64) ∧ slotAt m O.L (min runRows (x.a.height - runRows * t)) ∧
    slotAt m O.s32 (runRows * t) ∧ slotAt m O.b32 (runRows * t) ∧ slotAt m O.clo x.y.clo.toNat ∧
    slotAt m O.wo x.y.wo.toNat ∧ (O.woRbx = true → reg m .rbx = x.y.wo) ∧ ∀ e ∈ O.extra, slotAt m e.1 e.2

/-- The block piece's cut's registers, as the cut states them (`decide` per trampoline). -/
structure CutRegs (O : Offs) [Kraken.Labels] : Prop where
  rsp : (c67 O).S.reg .rsp = some (.ptr 0 8)
  r32 : (c67 O).S.reg O.r32 = some t32
  rows : ∀ r ∈ O.rRows, (c67 O).S.reg r = some (.var 34)
  rbx : O.woRbx = true → (c67 O).S.reg .rbx = some (.var 24)
  extra : ∀ e ∈ O.extra, e.2 < 2 ^ 64

/-- The block piece's frame: its size from RSP below the pushed registers, the buffer in it, aligned. -/
structure PieceOk (O : Offs) (fs bo : Nat) : Prop where
  bo : bo = O.buf
  fsLe : fs + 56 ≤ O.fsz
  bufIn : O.buf + 256 * O.nCols ≤ fs
  al : O.fsz % 16 = 0

section
variable [Kraken.Labels] {O : Offs} {x : Ctx}

/-- The frame's base plus `8`, as a number. -/
theorem Ok.rsp_toNat (hx : Ok O x) : (x.rsp O).toNat = (x.fr O).toNat + 8 := by
  have := hx.frameByte_toNat (i := 8) (by have := hx.fsz56; omega)
  simpa [Ctx.rsp] using this

/-- A byte from `S'` below the frame's base plus `8` to `n` above it is on the claim's stack. -/
theorem Ok.belowRsp (hx : Ok O x) {S' n : Nat} (hS : S' ≤ x.Sb + x.Sm + 8) (hn : n ≤ O.fsz) {a : BitVec 64}
    (h : InRange (x.rsp O - BitVec.ofNat 64 S') (S' + n) a) :
    scratchRet x.m0 x.S a ∧ (x.fr O).toNat + 8 - S' ≤ a.toNat ∧ a.toNat < (x.fr O).toNat + 8 + n := by
  have hr := hx.rsp_toNat; have hl := hx.lo_le_fr; have hf := hx.fr_toNat; have := hx.rsp0_lt
  have e : (x.rsp O - BitVec.ofNat 64 S').toNat = (x.fr O).toNat + 8 - S' := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), hr]
  simp only [InRange] at h
  rw [BitVec.toNat_sub, e] at h
  have := a.isLt; have := (x.fr O).isLt; have := x.lo.isLt
  have hlo := hx.lo_toNat
  refine ⟨hx.stackOf (by omega) (by omega), by omega, by omega⟩

end

section
variable [Host] {O : Offs} {x : Ctx} {k : Nat}

omit [Host] in
/-- **The fill's invariant at a cut**: what the claims read is the entry's, the windows mapped. -/
theorem Ok.invNow [Kraken.Labels] (hx : Ok O x) {d : MachineData} (hM : MemOk x d) (hk : Kept x.m0.dmem d.dmem) :
    FillInv32 x.kind x.y x.a x.tb d.dmem :=
  fillInv_transfer hx.inv (fun p hp ↦ hM.out p (hx.readsOff hp)) fun p hp ↦ hk p (hx.winMapped hp)

/-- A known word of a cut, as a word in memory. -/
theorem knownWord {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz Out H c P g st) {w : Write} (hw : w ∈ c.words) (hn : w.n = 8) :
    WordAt st.data.dmem ((c.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) 8
      (w.v.eval (c.envAt k g st.data)).toNat :=
  wordAt_of_known fun i hi ↦ hA.m.known w hw i (hn ▸ hi)

/-- **A frame word of a cut** as a slot from RSP, the frame's base plus `8`. -/
theorem slot_of {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 O.fsz (x.Out O) H c P g st) (h0 : (c.regions g)[0]? = some (x.fr O, O.fsz + 8))
    (hrsp : rspOf st.data = x.rsp O) {o : Nat} {v : Sym} (hw : fw o v ∈ c.words) :
    slotAt st.data o (v.eval (c.envAt k g st.data)).toNat := by
  have h := knownWord hA hw rfl
  have hb : (c.envAt k g st.data).base 0 = x.fr O := by
    show ((c.regions g)[0]?.map (·.1)).getD 0 = _
    rw [h0]; rfl
  unfold slotAt
  rw [hrsp, Ctx.rsp, add_add_ofNat, Nat.add_comm]
  simpa [fw, hb] using h

end

end

end ProverAsm.Contract.Layout.FillTramp
