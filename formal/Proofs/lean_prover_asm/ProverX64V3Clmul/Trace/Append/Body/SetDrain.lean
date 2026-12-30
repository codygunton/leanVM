module

public import ProverX64V3Clmul.Trace.Append.Body.SetJoin
public import ProverAsm.Runtime.DispatchRt

/-!
# The `SET` table's `.srow` job (x86-64)

`setJob`: `appendJob .srow (slot C.F 96) (Tbl.vt .set) n` (`Tbl.kind .set = .srow`: rows of 16 bytes). `set_vtSlot`: its vtable's
`call` slot at the window's end is the entry's (`PoolWayNew.stat`, off the lock's, the guard's and the window's writes).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

/-- **The `SET` table's job**: the environment `F + 96`, the vtable `Tbl.vt .set`, `n` tasks, `.srow` rows. -/
abbrev setJob [Kraken.Labels] (C : CallG) (n : Nat) : Job :=
  appendJob (Tbl.kind .set) (slot C.F 96) (Tbl.vt .set) n

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {σ : RtState} {l : Nat → BitVec 64 × Nat}
  {d : DataMem}

/-- **The vtable's `call` slot at the window's end** is the entry's: the `PoolWayNew` memory `d` has it (`PoolWayNew.stat`), and the
lock, the guard and the window wrote none of it (the `Pool`'s bytes and `F + 160`). -/
theorem set_vtSlot (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (w : PoolWayNew rt C m σ l d) {n : Nat}
    {mL md : MachineData} (hd : mL.dmem = d) (wg : WinG C 160 .set n mL md) :
    WordAt md.dmem (Tbl.vt .set + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! (Tbl.kind .set).trampoline).toBitVec.toNat := by
  refine (h.vt .set).of_agree fun i hi ↦ ?_
  have hq : InRange (Tbl.vt .set + BitVec.ofNat 64 vtableCall) 8 (Tbl.vt .set + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) :=
    inRange_ofLt hi
  have hfx := h.fixed (Tbl.vt .set + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
    (.inl (CallG.fixed_of (.inl ⟨.set, hq⟩)))
  have hnl : ¬ low C.F S (Tbl.vt .set + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) := fun hl ↦
    hfx.2.2.2.1 (h.low_scr hl)
  have hnp : ¬ InRange C.p ProverAsm.Runtime.poolBytes (Tbl.vt .set + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) :=
    fun hp ↦ h.poolVt hT .set i hi ⟨hT, .inl hp⟩
  have hF' : FrameFit S C.F := h.frameFit
  refine (wg.same _ fun hw ↦ ?_).trans (hd ▸ w.stat _ (.inl ⟨.set, hq⟩))
  rcases hw with hl | hs | hw
  · exact hnp (BarFix.sub hl (show poolDispatchLock + 4 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))
  · exact hnl (slot_range_low hF' (by omega) hs)
  · exact hnp hw.pool.1

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_vtSlot
