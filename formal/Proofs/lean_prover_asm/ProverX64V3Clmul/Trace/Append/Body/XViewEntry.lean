module

public import ProverX64V3Clmul.Trace.Append.Body.XViewMW
public import ProverX64V3Clmul.Trace.Append.Body.XCall
public import ProverX64V3Clmul.Trace.Append.Body.XFinRbp

/-!
# The pool's contract's view of `drain`'s call is a `drain` entry of the `XOR` table's publication (x86-64)

`xview K0 C Sd o` is `Open.quietOpen_view`'s sequential view of `drain`'s call from the opening `o` (`Open.Ctx.view` of the site
`xctx`, the certificate's callee-saved registers `xfin`, the return address after `drain`'s call). `AtXOpen.viewEntry`: at `drain`'s
entry it is an `AtXDrainEntry` state, with the window's and the wake's end `xmW` (`AtXOpen.winW`) and only the return slot written
since. So every fact proved of `AtXDrainEntry` (`AtXDrainEntry.facts`, `.rbx`, `XHead.wayView`, `XHead.viewJob`) holds of the
contract's view: RSP, RDI, R13, RBX and RBP are the view's, set by the certificate (`xcert_fin`, `xfin_rbp`). Nothing is said of
any machine state between the opening and the call: the view is a state of no run.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **The pool's contract's view of `drain`'s call** from the opening `o`, returning after the call. -/
abbrev xview [Host] (K0 : Nat) (C : CallG) (Sd : Nat) (o : MachineData) : MachineData :=
  (xctx C Sd o).view xfin (Host.addrOf (K0 + xcert.call + 1)) o

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The view's memory** is `xmW`'s with the return address at `F - 8`. -/
theorem xview_mem (K0 : Nat) (o : MachineData) : (xview K0 C Sd o).dmem =
    Open.put (xmW C o).dmem (C.F - 8#64) (Host.addrOf (K0 + xcert.call + 1)).toBitVec 8 := by
  have hKp : (xctx C Sd o).p = C.p := xopenCtx_p
  have hKF : (xctx C Sd o).F = C.F := xopenCtx_F
  have hKg : (xctx C Sd o).g0 = BitVec.ofNat 64 (wordOf o.dmem C.p 8) := xopenCtx_g0
  have hKC : (xctx C Sd o).C = xcert := xopenCtx_C
  show (xctx C Sd o).viewMem xfin _ o.dmem = _
  unfold Open.Ctx.viewMem
  rw [hKC, hKp, hKg, hKF]
  rfl

/-- **The contract's view is a `drain` entry**: at `drain`'s label, the view of the opening `o` is an `AtXDrainEntry` state. -/
theorem AtXOpen.viewEntry {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {o : MachineState} (ho : AtXOpen K0 rt S C m o) :
    AtXDrainEntry K0 rt S Sw C m ⟨xview K0 C Sd o.data, Kraken.label! drainLabel⟩ := by
  have hs8 := AtXOpen.slot8 h ho
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, -, -, -, r, x⟩ := id ho
  obtain ⟨w, wk⟩ := AtXOpen.winW (Sw := Sw) h ho r x
  have hn : 2 ≤ (C.Q .xor).idx (C.Q .xor).P 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, hn, -⟩ := ho
    exact hn
  have hT : 2 ≤ C.T := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, hT, -⟩ := ho
    exact hT
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have hnw : C.p.toNat + 640 ≤ 2 ^ 64 := (PoolAt.bytes (h.pool hT).pool).2
  have poolLow : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl ⟨hT, .inl hq⟩))).1 (hP.low_scr hl)
  -- The site's fields.
  have hKp : (xctx C Sd o.data).p = C.p := xopenCtx_p
  have hKF : (xctx C Sd o.data).F = C.F := xopenCtx_F
  have hKini : (xctx C Sd o.data).ini = fun r ↦ o.data.regs.get64 r := xopenCtx_ini
  have hKsl : (xctx C Sd o.data).sl 8 = C.it := by
    show (if (8 : Nat) = 8 then C.it else 0) = C.it
    rfl
  -- The view's memory is `xmW`'s with the return address at `F - 8`.
  have hmem := xview_mem (C := C) (Sd := Sd) K0 o.data
  have hvr := Open.viewRegs_get (K := xctx C Sd o.data) (fin := xfin) o.data.regs
  have hreg : ∀ (r : Reg64) (v : Sym), r ∈ Open.callee → xfin.regs.lookup r = some v →
      reg (xview K0 C Sd o.data) r = v.eval ((xctx C Sd o.data).E 0 1#64) := fun r v hr hlk ↦ by
    refine (hvr.2.2 r hr).trans ?_
    unfold Open.Ctx.regV
    rw [hlk]
    rfl
  have hrsp : rspOf (xview K0 C Sd o.data) = C.F - 8#64 := hvr.2.1.trans (by rw [hKF])
  have hrdi : reg (xview K0 C Sd o.data) .rdi = C.p := hvr.1.trans hKp
  have hr13 : reg (xview K0 C Sd o.data) .r13 = C.p :=
    (hreg .r13 (.var 1) (by simp [Open.callee]) xcert_fin.1).trans hKp
  have hrbx : reg (xview K0 C Sd o.data) .rbx = C.it :=
    (hreg .rbx (.var 108) (by simp [Open.callee]) xcert_fin.2).trans ((Open.v_slot (K := xctx C Sd o.data)
      (t := 0) (w := 1#64) (o := 8)).trans hKsl)
  have hrbp : reg (xview K0 C Sd o.data) .rbp = 0 := by
    refine (hreg .rbp (.var 27) (by simp [Open.callee]) xfin_rbp).trans ?_
    refine (Open.v_reg (K := xctx C Sd o.data) (t := 0) (w := 1#64) (i := 7) (by decide)).trans ?_
    rw [hKini]
    show o.data.regs.get64 .rbp = 0
    exact x.rbp
  have hdf : (xview K0 C Sd o.data).df = false := (Open.view_df).trans (x.df.trans r.frame.df)
  have hret : retOf (xview K0 C Sd o.data) = Host.addrOf (K0 + b57Offset) := by
    rw [Open.view_ret]
    congr 1
  -- RBX is the frame's word at `F + 8` of `xmW`, `IN_TASK`'s address.
  have hw8 : wordOf (xmW C o.data).dmem (slot C.F 8) 8 = C.it.toNat := by
    rw [← hs8.2]
    refine wordOf_congr fun i hi ↦ ?_
    have hq : InRange (slot C.F 8) 8 (slot C.F 8 + BitVec.ofNat 64 i) := inRange_ofLt hi
    have hl := slot_range_low hF (by omega) hq
    show (Open.put (Open.put o.data.dmem _ _ 8) C.p _ 8).get? _ = _
    rw [Open.put_off fun h0 ↦ poolLow _ (xoff_in0 hnw h0) hl,
      Open.put_off fun h1 ↦ poolLow _ (xoff_in hnw (by decide) h1) hl]
  refine ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, xmW C o.data, xmW C o.data, rfl, hret, hn, hT, r, w, wk,
    fun q hq ↦ by rw [hmem]; exact Open.put_kept hq, fun q hq ↦ by rw [hmem]; exact Open.put_off hq, hrsp, hrdi, hr13, hrbp,
    hdf, by rw [hrbx, hw8, ofNat_toNat']⟩

end

end

#guard_axioms xview_mem
#guard_axioms AtXOpen.viewEntry

end ProverX64V3Clmul.Trace.Append.Body
