module

public import ProverAsm.Layout.FillJob.Tramp.Ctx
public import ProverAsm.Witness.X64.Tramp.RtTrack

/-!
# The fills' trampolines: what the entry gives

From the trampoline's precondition and the job's invariant (`Ok`): the windows' layout (`Ok.layout`), the claim's
stack and the job's bytes off each other, which bytes are outer memory (`Ok.notOut_stack`,
`Ok.notOut_reads`, `Ok.notOut_got`), and the memory facts surviving a write in the claim's stack and the windows of
the height (`MemOk.frame`, `WinMem.frame`).
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Layout
open ProverAsm.Witness.X64.Tramp (inRange_one)
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

section
variable [Kraken.Labels] {O : Offs} {x : Ctx}

/-! ## The job's invariant -/

theorem Ok.layout (hx : Ok O x) : FillLayout x.kind x.a :=
  FillLayout.of_columnsOut hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Ok.wins (hx : Ok O x) : ∀ w ∈ x.a.windows, w.2 = 0 ∨ w.2 = x.a.height := hx.inv.2.2.2.2.1

theorem Ok.readsMapped (hx : Ok O x) {p : BitVec 64} (h : FillReads x.kind x.y x.a p) :
    (x.m0.dmem.get? p).isSome :=
  hx.inv.2.2.2.2.2.2.2.2.2.2.1 p h

theorem Ok.readsT56 (hx : Ok O x) {p : BitVec 64}
    (h : InRegions (fillEnvRegions x.kind x.y ++ fillRodata) p ∨ x.a.reads p) : ¬ T56 p :=
  hx.inv.2.2.2.2.2.2.2.2.2.2.2.1 p h

theorem Ok.winNotReads (hx : Ok O x) {p : BitVec 64} (h : InRegions (fillColRegions x.kind x.a) p) :
    ¬ FillReads x.kind x.y x.a p :=
  hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p h

/-- A window of the height is one of the job's windows. -/
theorem Ok.winJ (hx : Ok O x) {p : BitVec 64} (h : InRegions (fillColRegions x.kind x.a) p) : x.J p :=
  .inl (.inl (fillColRegions_regions hx.layout hx.wins h))

theorem Ok.tables (hx : Ok O x) : FillTables x.kind x.y x.a x.tb x.m0.dmem := hx.inv.2.2.2.2.2.2.2.2.1

/-- A window of the height is off the runtime's GOT slots. -/
theorem Ok.winGot (hx : Ok O x) {p : BitVec 64} (h : InRegions (fillColRegions x.kind x.a) p) : GotApart p 1 :=
  hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p h

theorem Ok.winMapped (hx : Ok O x) {p : BitVec 64} (h : InRegions (fillColRegions x.kind x.a) p) :
    (x.m0.dmem.get? p).isSome := hx.inv.windows_mapped h

/-! ## The claim's stack -/

theorem Ok.lo_toNat (hx : Ok O x) : x.lo.toNat = x.rsp0.toNat - x.S := by
  have := hx.stack.1
  simp only [Ctx.lo, Ctx.rsp0] at *
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := (rspOf x.m0).isLt; omega)]

theorem Ok.rsp0_lt (hx : Ok O x) : x.rsp0.toNat + 8 ≤ 2 ^ 64 := hx.stack.2.1

/-- A byte between the claim's stack's bottom and its return address is on it. -/
theorem Ok.stackOf (hx : Ok O x) {p : BitVec 64} (h1 : x.lo.toNat ≤ p.toNat) (h2 : p.toNat < x.rsp0.toNat + 8) :
    scratchRet x.m0 x.S p := by
  have hlo := hx.lo_toNat
  simp only [scratchRet, InRange]
  rw [BitVec.toNat_sub]
  simp only [Ctx.lo, Ctx.rsp0] at *
  have := (rspOf x.m0 - BitVec.ofNat 64 x.S).isLt
  omega

/-- A byte of the claim's stack is between its bottom and its return address. -/
theorem Ok.ofStack (hx : Ok O x) {p : BitVec 64} (h : scratchRet x.m0 x.S p) :
    x.lo.toNat ≤ p.toNat ∧ p.toNat < x.rsp0.toNat + 8 := by
  have hlo := hx.lo_toNat
  have hs := hx.stack.1
  have ht := hx.rsp0_lt
  simp only [scratchRet, InRange] at h
  rw [BitVec.toNat_sub] at h
  simp only [Ctx.lo, Ctx.rsp0] at *
  have := (rspOf x.m0 - BitVec.ofNat 64 x.S).isLt
  have := p.isLt
  omega

theorem Ok.stackMapped (hx : Ok O x) {p : BitVec 64} (h : scratchRet x.m0 x.S p) : (x.m0.dmem.get? p).isSome := by
  have hs := hx.stack.2.2
  have e : p = rspOf x.m0 - BitVec.ofNat 64 x.S + BitVec.ofNat 64 (p - (rspOf x.m0 - BitVec.ofNat 64 x.S)).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [e]
  exact hs _ h

/-- The frame's region's address. -/
theorem Ok.fr_toNat (hx : Ok O x) : (x.fr O).toNat = x.rsp0.toNat - O.fsz := by
  have hs := hx.stack.1
  have hb := hx.big
  simp only [Ctx.fr, Ctx.rsp0] at *
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by
    have := (rspOf x.m0).isLt; omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    have := (rspOf x.m0).isLt; omega)]

theorem Ok.lo_le_fr (hx : Ok O x) : x.lo.toNat + x.Sb + x.Sm + 16 ≤ (x.fr O).toNat := by
  have := hx.fr_toNat; have := hx.lo_toNat; have := hx.big; have := hx.stack.1
  simp only [Ctx.rsp0] at *; omega

/-! ## The outer memory -/

/-- The outer stack lies in the claim's stack. -/
theorem Ok.lowStack (hx : Ok O x) {p : BitVec 64}
    (h : InRange x.lo (x.fr O - x.lo).toNat p) : scratchRet x.m0 x.S p := by
  have hf := hx.lo_le_fr
  have hfr := hx.fr_toNat
  simp only [InRange] at h
  rw [BitVec.toNat_sub, BitVec.toNat_sub] at h
  have := p.isLt; have := x.lo.isLt; have := (x.fr O).isLt
  exact hx.stackOf (by omega) (by omega)

/-- A byte between the claim's stack's bottom and RSP at the entry is on its scratch stack. -/
theorem Ok.scratchOf (hx : Ok O x) {p : BitVec 64} (h1 : x.lo.toNat ≤ p.toNat) (h2 : p.toNat < x.rsp0.toNat) :
    scratch x.m0 x.S p := by
  have hlo := hx.lo_toNat
  simp only [scratch, InRange]
  rw [BitVec.toNat_sub]
  simp only [Ctx.lo, Ctx.rsp0] at *
  have := (rspOf x.m0 - BitVec.ofNat 64 x.S).isLt
  omega

/-- The outer stack lies in the claim's scratch stack. -/
theorem Ok.lowScratch (hx : Ok O x) {p : BitVec 64}
    (h : InRange x.lo (x.fr O - x.lo).toNat p) : scratch x.m0 x.S p := by
  have hf := hx.lo_le_fr
  have hfr := hx.fr_toNat
  have := hx.fsz56
  simp only [InRange] at h
  rw [BitVec.toNat_sub, BitVec.toNat_sub] at h
  have := p.isLt; have := x.lo.isLt; have := (x.fr O).isLt
  exact hx.scratchOf (by omega) (by omega)

/-- A write in the claim's stack is off the windows. -/
theorem Ok.stk_notWin (hx : Ok O x) {a : BitVec 64} (h : scratchRet x.m0 x.S a) :
    ¬ InRegions (fillColRegions x.kind x.a) a := fun hw ↦ hx.stackJ a h (hx.winJ hw)

/-- **A byte of the claim's stack above the outer stack is no outer memory.** -/
theorem Ok.notOut_stack (hx : Ok O x) {p : BitVec 64} (h : scratchRet x.m0 x.S p)
    (hlow : ¬ InRange x.lo (x.fr O - x.lo).toNat p) : ¬ x.Out O p :=
  fun h1 ↦ h1.elim hlow (hx.stk_notWin h)

/-- **What the claims read is off the claim's stack and the windows**, so no outer memory. -/
theorem Ok.readsOff (hx : Ok O x) {p : BitVec 64} (h : FillReads x.kind x.y x.a p ∨ InRegions x.tb p) :
    ¬ StkWin x p :=
  fun h1 ↦ h1.elim (fun hs ↦ hx.stackJ p hs (h.imp_left .inr)) fun hw ↦
    h.elim (hx.winNotReads hw) fun hb ↦ (hx.tables.not_blocks hb).2 hw

/-- A byte off the claim's stack and the windows is no outer memory. -/
theorem Ok.notOut (hx : Ok O x) {p : BitVec 64} (h : ¬ StkWin x p) : ¬ x.Out O p :=
  fun h1 ↦ h (h1.imp_left hx.lowStack)

/-- **A byte of a GOT slot of the runtime is off the claim's stack and the windows.** -/
theorem Ok.gotOff (hx : Ok O x) {l : Label} (hm : l ∈ runtimeSyms) {j : Nat} (hj : j < 8) :
    ¬ StkWin x (gotAddr l + BitVec.ofNat 64 j) := fun h ↦
  (h.elim (hx.got.2 _) hx.winGot) l hm j hj (inRange_one.mpr rfl)

/-! ## The memory facts survive the trampoline's writes -/

omit [Kraken.Labels] in
/-- **The memory facts survive a write in the claim's stack and the windows of the height.** -/
theorem MemOk.frame {d d' : MachineData} (h : MemOk x d) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W) (hW : ∀ p, W p → StkWin x p) (hdf : d'.df = false) : MemOk x d' :=
  ⟨fun p hp ↦ (hs p fun h ↦ hp (hW p h)).trans (h.out p hp), hdf⟩

omit [Kraken.Labels] in
/-- **The windows survive a write off them.** -/
theorem WinMem.frame {kind : TableKind} {a : FillArgs} {W : Nat → Nat → Prop} {dS d d' : DataMem}
    (h : WinMem kind a W dS d) {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ p, R p → ¬ InRegions (fillColRegions kind a) p) (hl : FillLayout kind a) : WinMem kind a W dS d' := by
  intro i hi hne o ho
  have hne' := hne
  rw [winAt_eq hi] at hne'
  rw [← h i hi hne o ho, winAt_eq hi]
  exact hs _ fun hr ↦ hR _ hr (fillColRegions_of hi hne' ho hl)

end

end

end ProverAsm.Contract.Layout.FillTramp
