module

public import ProverX64V3Clmul.Trace.Append.Body.XSite
public import ProverX64V3Clmul.Trace.Append.Body.SetView
public import ProverX64V3Clmul.Trace.Append.Body.DrowWay
public import ProverX64V3Clmul.Trace.Append.Body.XStopsSlot

/-!
# A table's `Opening` at the pool's contract's view of `drain`'s call (x86-64)

For a `PSite` `P` at its opening store (`PSite.At`), `P.view K0 C Sd o` is `Open.quietOpen_view`'s sequential view of `drain`'s call.
It is no state of a run.

- `PSite.At.win`: the view before its return address is a window's end from the lock (`WinL`).
- `PSite.At.entry`: the view is a `drain` entry; the pool's register and the guard's (`GuardLay.fr`) as at the opening.
- `PSite.At.view_st`: the view's memory is `POOL`'s test's but for the `Pool`, the return slot and the guard's word.
- `PSite.At.opening`: `Opening` for the table, its `quiet` from the wait's check (`PSite.quiet`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **The view before its return address**: `xmW` with the workers' bytes in `wb`. -/
def xmWr [Kraken.Labels] (wb : Reg64) (C : CallG) (o : MachineData) : MachineData :=
  { o with regs := o.regs.set64 wb (BitVec.ofNat 64 (24 * C.T)),
           dmem := Open.put (Open.put o.dmem (C.p + BitVec.ofNat 64 poolEntry) 0#64 8) C.p
             (BitVec.ofNat 64 (wordOf o.dmem C.p 8) + 1#64) 8 }

/-- **The pool's contract's view of `drain`'s call** from the opening `o`, returning after the call. -/
abbrev PSite.view [Host] (P : PSite) (K0 : Nat) (C : CallG) (Sd : Nat) (o : MachineData) : MachineData :=
  (P.ctx C Sd o).view P.fin (Host.addrOf (K0 + P.cert.call + 1)) o

/-- **The table's job**: the environment `F + 96`, its vtable, `n` tasks. -/
abbrev PSite.job [Kraken.Labels] (P : PSite) (C : CallG) (n : Nat) : Job :=
  appendJob (Tbl.kind P.tb) (slot C.F 96) (Tbl.vt P.tb) n

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat} {P : PSite} {σ : RtState}
  {l : Nat → BitVec 64 × Nat} {st o : MachineState} {mL : MachineData} {n : Nat}

/-- **The view's memory** is `xmWr`'s with the return address at `F - 8`. -/
theorem PSite.view_mem (hX : P.Ok) (K0 : Nat) (o : MachineData) : (P.view K0 C Sd o).dmem =
    Open.put (xmWr P.L.wb C o).dmem (C.F - 8#64) (Host.addrOf (K0 + P.cert.call + 1)).toBitVec 8 := by
  have hKp : (P.ctx C Sd o).p = C.p := xopenCtx_p
  have hKF : (P.ctx C Sd o).F = C.F := xopenCtx_F
  have hKg : (P.ctx C Sd o).g0 = BitVec.ofNat 64 (wordOf o.dmem C.p 8) := xopenCtx_g0
  have hKC : (P.ctx C Sd o).C = P.cert := xopenCtx_C
  show (P.ctx C Sd o).viewMem P.fin _ o.dmem = _
  unfold Open.Ctx.viewMem
  rw [hKC, hKp, hKg, hKF, hX.wr]
  rfl

/-- **The view before its return address is a window's end from the lock** (`WinL`), from the opening. -/
theorem PSite.At.win (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m)
    (ho : P.At K0 rt S C m σ l st mL n o) :
    WinL C P.L.guard P.tb n mL (xmWr P.L.wb C o.data) := by
  have hT := ho.two
  have x := ho.op
  have hgs := hX.gs
  obtain ⟨w1, w2, w3, w4⟩ : P.L.wb ≠ .rsp ∧ P.L.wb ≠ .r15 ∧ P.L.wb ≠ P.L.pr ∧ P.L.wb ≠ P.L.guard.fr := by
    have := hX.wb
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    exact this
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have hpa := (h.pool hT).pool
  have hnw : C.p.toNat + 640 ≤ 2 ^ 64 := (PoolAt.bytes hpa).2
  have poolLow : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ low C.F S q := fun q hq ↦ pool_notLow h hT hq
  have genW : ∀ q, InRange C.p 8 q → WinW C.p q := fun q hq ↦ .inl hq
  have entW : ∀ q, InRange (C.p + BitVec.ofNat 64 poolEntry) 8 q → WinW C.p q := fun q hq ↦ .inr (.inr (.inl hq))
  have offW : ∀ q, ¬ InRange C.p 8 q → ¬ InRange (C.p + BitVec.ofNat 64 poolEntry) 8 q →
      (xmWr P.L.wb C o.data).dmem.get? q = o.data.dmem.get? q := fun q h1 h2 ↦ by
    show (Open.put (Open.put o.data.dmem _ _ 8) C.p _ 8).get? q = _
    rw [Open.put_off h1, Open.put_off h2]
  have keepW : ∀ {o' k v : Nat}, 8 ≤ o' → o' + k ≤ 640 → o' + k ≤ 256 ∨ 264 ≤ o' →
      WordAt o.data.dmem (C.p + BitVec.ofNat 64 o') k v → WordAt (xmWr P.L.wb C o.data).dmem (C.p + BitVec.ofNat 64 o') k v :=
    fun {o' k v} h8 hk hd hw ↦ hw.of_agree fun i hi ↦ by
      have hq : InRange (C.p + BitVec.ofNat 64 o') k (C.p + BitVec.ofNat 64 o' + BitVec.ofNat 64 i) := inRange_ofLt hi
      exact offW _ (fun h0 ↦ xoff_apart0 hnw hk h8 h0 hq) (xoff_apart hnw hk (by decide) (by unfold poolEntry; omega) hq)
  have offP : ∀ q, ¬ InRange C.p ProverAsm.Runtime.poolBytes q → (xmWr P.L.wb C o.data).dmem.get? q = o.data.dmem.get? q :=
    fun q hq ↦ offW q (fun h0 ↦ hq (xoff_in0 hnw h0)) (fun h1 ↦ hq (xoff_in hnw (by decide) h1))
  have hgen0 : wordOf o.data.dmem C.p 8 = wordOf mL.dmem C.p 8 := wordOf_congr fun i hi ↦ by
    have hq : InRange C.p 8 (C.p + BitVec.ofNat 64 i) := inRange_ofLt hi
    refine ho.same _ fun hw ↦ ?_
    rcases hw with hl | hs | hw
    · exact xoff_apart0 hnw (by decide) (by decide) hq hl
    · exact poolLow _ (xoff_in0 hnw hq) (slot_range_low hF (by omega) hs)
    · rcases hw with hw | hw | hw
      · exact xoff_apart0 hnw (by decide) (by decide) hq hw
      · exact xoff_apart0 hnw (by decide) (by decide) hq hw
      · exact xoff_apart0 hnw (by decide) (by decide) hq hw
  have hgenB : Open.Bytes (xmWr P.L.wb C o.data).dmem C.p 8 (BitVec.ofNat 64 (wordOf o.data.dmem C.p 8) + 1#64) := Open.put_bytes
  have hentB : Open.Bytes (xmWr P.L.wb C o.data).dmem (C.p + BitVec.ofNat 64 poolEntry) 8 0#64 := fun i hi ↦ by
    have hq : InRange (C.p + BitVec.ofNat 64 poolEntry) 8 (C.p + BitVec.ofNat 64 poolEntry + BitVec.ofNat 64 i) := inRange_ofLt hi
    have h0 : ¬ InRange C.p 8 (C.p + BitVec.ofNat 64 poolEntry + BitVec.ofNat 64 i) := fun h0 ↦
      xoff_apart0 hnw (by decide) (by decide) h0 hq
    show (Open.put (Open.put o.data.dmem _ _ 8) C.p _ 8).get? _ = _
    rw [Open.put_off h0]
    exact Open.put_bytes i hi
  have hrsp : reg (xmWr P.L.wb C o.data) .rsp = reg mL .rsp := (get64_set64_ne _ _ w1).trans x.rsp
  have hpr : reg (xmWr P.L.wb C o.data) P.L.pr = C.p := (get64_set64_ne _ _ w3).trans x.pr
  have hfr : reg (xmWr P.L.wb C o.data) P.L.guard.fr = P.L.guard.val (C.p + BitVec.ofNat 64 poolDispatchLock) :=
    (get64_set64_ne _ _ w4).trans x.fr
  have hlock : WordAt (xmWr P.L.wb C o.data).dmem (C.p + BitVec.ofNat 64 poolDispatchLock) 4 1 :=
    keepW (by unfold poolDispatchLock; omega) (by unfold poolDispatchLock; omega) (by unfold poolDispatchLock; omega) x.lock
  have kept : Kept mL.dmem (xmWr P.L.wb C o.data).dmem := fun q hq ↦ Open.put_kept (Open.put_kept (x.kept q hq))
  · refine ⟨kept, fun q hq ↦ ?_, hlock, ?_, ?_, keepW (by unfold poolCounter; omega) (by unfold poolCounter; omega)
      (by unfold poolCounter; omega) x.counter, (Open.Bytes.wordAt hentB (by decide)), keepW (by unfold poolExited; omega)
      (by unfold poolExited; omega) (by unfold poolExited; omega) x.exited, keepW (by unfold poolJob; omega)
      (by unfold poolJob; omega) (by unfold poolJob; omega) x.data, keepW (by unfold poolJob; omega) (by unfold poolJob; omega)
      (by unfold poolJob; omega) x.vtable, keepW (by unfold poolJob; omega) (by unfold poolJob; omega)
      (by unfold poolJob; omega) x.tasks, x.df, hrsp, (get64_set64_ne _ _ w2).trans x.r15, hpr,
      (show (o.data.regs.set64 P.L.wb (BitVec.ofNat 64 (24 * C.T))).get64 P.L.wb = _ from get64_set64_self _ _ _), hfr⟩
    · simp only [not_or] at hq
      obtain ⟨h1, h2, h3⟩ := hq
      exact (offW q (fun h0 ↦ h3 (genW q h0)) fun h0 ↦ h3 (entW q h0)).trans
        (x.same q fun hw ↦ hw.elim h1 fun hw ↦ hw.elim h2 fun hw ↦ h3 hw.win)
    · exact x.guard.of_agree fun i hi ↦ offP _ fun hq ↦
        poolLow _ hq (slot_range_low hF (by omega)
          (Nat.lt_of_lt_of_le (inRange_ofLt hi) P.L.guard_n : InRange (slot C.F P.L.gs) 8 _))
    · rw [← hgen0]
      exact Open.Bytes.wordAt hgenB ((BitVec.isLt _).trans_eq (by decide))

/-- **The contract's view is a `drain` entry**: it returns after the call; memory `xmWr`'s but the return slot at `F - 8`; RSP
`F - 8`, RDI and the pool's register the pool, the guard's register as `GuardedL`, DF clear, the known registers `P.kn`. -/
theorem PSite.At.entry (hX : P.Ok) (ho : P.At K0 rt S C m σ l st mL n o) :
    retOf (P.view K0 C Sd o.data) = Host.addrOf (K0 + P.ret) ∧
      Kept (xmWr P.L.wb C o.data).dmem (P.view K0 C Sd o.data).dmem ∧
      SameOutside (xmWr P.L.wb C o.data).dmem (P.view K0 C Sd o.data).dmem (InRange (C.F - 8#64) 8) ∧
      rspOf (P.view K0 C Sd o.data) = C.F - 8#64 ∧ reg (P.view K0 C Sd o.data) .rdi = C.p ∧
      reg (P.view K0 C Sd o.data) P.L.pr = C.p ∧
      reg (P.view K0 C Sd o.data) P.L.guard.fr = P.L.guard.val (C.p + BitVec.ofNat 64 poolDispatchLock) ∧
      (P.view K0 C Sd o.data).df = false ∧
      ∀ x ∈ P.kn, reg (P.view K0 C Sd o.data) x.1 = BitVec.ofNat 64 x.2 := by
  have hKp : (P.ctx C Sd o.data).p = C.p := xopenCtx_p
  have hKF : (P.ctx C Sd o.data).F = C.F := xopenCtx_F
  have hKini : (P.ctx C Sd o.data).ini = fun r ↦ o.data.regs.get64 r := xopenCtx_ini
  have hmem := PSite.view_mem (C := C) (Sd := Sd) hX K0 o.data
  have hvr := Open.viewRegs_get (K := P.ctx C Sd o.data) (fin := P.fin) o.data.regs
  have hreg : ∀ (r : Reg64) (v : Sym), r ∈ Open.callee → P.fin.regs.lookup r = some v →
      reg (P.view K0 C Sd o.data) r = v.eval ((P.ctx C Sd o.data).E 0 1#64) := fun r v hr hlk ↦ by
    refine (hvr.2.2 r hr).trans ?_
    unfold Open.Ctx.regV
    rw [hlk]
    rfl
  obtain ⟨hfc, i, hi, hir, hfin⟩ := hX.finF
  refine ⟨?_, fun q hq ↦ by rw [hmem]; exact Open.put_kept hq, fun q hq ↦ by rw [hmem]; exact Open.put_off hq,
    hvr.2.1.trans (by rw [hKF]), hvr.1.trans hKp, (hreg _ (.var 1) hX.finP.1 hX.finP.2).trans hKp, ?_,
    (Open.view_df).trans (ho.op.df.trans ho.df), fun x hx ↦ hreg x.1 (.lit x.2) (hX.knFin x hx).1 (hX.knFin x hx).2⟩
  · rw [Open.view_ret]
    exact congrArg Host.addrOf (Nat.add_assoc ..)
  · refine (hreg _ (.var (20 + i)) hfc hfin).trans ?_
    refine (Open.v_reg (K := P.ctx C Sd o.data) (t := 0) (w := 1#64) (i := i) hi).trans ?_
    rw [hKini, hir]
    exact ho.op.fr

/-- **The vtable's `call` slot at the window's end** is the entry's (`set_vtSlot` for the table). -/
theorem PSite.vtSlot (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {d : DataMem} (w : PoolWayNew rt C m σ l d)
    {md : MachineData} (hd : mL.dmem = d) (wg : WinL C P.L.guard P.tb n mL md) :
    WordAt md.dmem (Tbl.vt P.tb + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! (Tbl.kind P.tb).trampoline).toBitVec.toNat := by
  refine (h.vt P.tb).of_agree fun i hi ↦ ?_
  have hq : InRange (Tbl.vt P.tb + BitVec.ofNat 64 vtableCall) 8 (Tbl.vt P.tb + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) :=
    inRange_ofLt hi
  have hfx := h.fixed (Tbl.vt P.tb + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
    (.inl (CallG.fixed_of (.inl ⟨P.tb, hq⟩)))
  have hnl : ¬ low C.F S (Tbl.vt P.tb + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) := fun hl ↦
    hfx.2.2.2.1 (h.low_scr hl)
  have hnp : ¬ InRange C.p ProverAsm.Runtime.poolBytes (Tbl.vt P.tb + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) :=
    fun hp ↦ h.poolVt hT P.tb i hi ⟨hT, .inl hp⟩
  have hF' : FrameFit S C.F := h.frameFit
  have hgs := hX.gs
  have hgn := P.L.guard_n
  refine (wg.same _ fun hw ↦ ?_).trans (hd ▸ w.stat _ (.inl ⟨P.tb, hq⟩))
  rcases hw with hl | hs | hw
  · exact hnp (BarFix.sub hl (show poolDispatchLock + 4 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))
  · exact hnl (slot_range_low hF' (by omega) (Nat.lt_of_lt_of_le hs hgn : InRange (slot C.F P.L.gs) 8 _))
  · exact hnp hw.pool.1

/-- **The job at the view**: its words in the `Pool` and `JobAt` for `P.job C n`, the counter, `Pool::entry` and `exited`
`0`, room for the counter. -/
theorem PSite.At.job (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (ho : P.At K0 rt S C m σ l st mL n o)
    (hroom : CounterRoom C.T n 0) :
    JobAt C.p (P.job C n) (P.view K0 C Sd o.data).dmem ∧
      WordAt (P.view K0 C Sd o.data).dmem (C.p + BitVec.ofNat 64 poolCounter) 8 0 ∧
      WordAt (P.view K0 C Sd o.data).dmem (C.p + BitVec.ofNat 64 poolEntry) 8 0 ∧
      WordAt (P.view K0 C Sd o.data).dmem (C.p + BitVec.ofNat 64 poolExited) 8 0 ∧ CounterRoom C.T n 0 := by
  have hsm : SameOutside (xmWr P.L.wb C o.data).dmem (P.view K0 C Sd o.data).dmem (InRange (C.F - 8#64) 8) := fun q hq ↦ by
    rw [PSite.view_mem hX]; exact Open.put_off hq
  have hP := h.toAppendCallPre
  have hT := ho.two
  have hF : FrameFit S C.F := hP.frameFit
  have wg := ho.win hX h
  -- Off the return slot (low), the view is `xmWr`.
  have toV : ∀ {a : BitVec 64} {k' v : Nat}, (∀ i < k', ¬ low C.F S (a + BitVec.ofNat 64 i)) →
      WordAt (xmWr P.L.wb C o.data).dmem a k' v → WordAt (P.view K0 C Sd o.data).dmem a k' v := fun hl hw ↦
    hw.of_agree fun i hi ↦ hsm _ fun hq ↦ hl i hi (low_of_frame hF (by unfold InRange at *; omega))
  have poolV : ∀ {o' k' v : Nat}, o' + k' ≤ 640 → WordAt (xmWr P.L.wb C o.data).dmem (C.p + BitVec.ofNat 64 o') k' v →
      WordAt (P.view K0 C Sd o.data).dmem (C.p + BitVec.ofNat 64 o') k' v := fun ho' hw ↦
    toV (fun i hi ↦ pool_notLow h hT (xoff_in (PoolAt.bytes (h.pool hT).pool).2 ho' (inRange_ofLt hi))) hw
  -- The vtable's slot: the entry's, off the window's writes and the return slot.
  have hvt := PSite.vtSlot hX h hT ho.free.way ho.dmem wg
  have hvtV := toV (fun i hi hl ↦ by
    have hq : InRange (Tbl.vt P.tb + BitVec.ofNat 64 vtableCall) 8 _ := inRange_ofLt (n := 8) hi
    exact (h.fixed _ (.inl (CallG.fixed_of (.inl ⟨P.tb, hq⟩)))).2.2.2.1 (h.low_scr hl)) hvt
  refine ⟨⟨slot96_ne (by have := hF.hi; omega), poolV (by decide) wg.data, poolV (by decide) wg.vtable,
      poolV (by decide) wg.tasks, hvtV, h.vtNw P.tb⟩, poolV (by decide) wg.counter, poolV (by decide) wg.entry,
    poolV (by decide) wg.exited, hroom⟩

omit [Host] in
private theorem psub_ret {F q : BitVec 64} {S Sd : Nat} (_hlo : S + 8 ≤ F.toNat) (_hhi : F.toNat + 224 ≤ 2 ^ 64)
    (hsd : Sd + 128 ≤ S) (hq : InRange (F - 8#64 - BitVec.ofNat 64 (Sd + 128)) (Sd + 128 + 8) q) :
    InRange (F + BitVec.ofNat 64 216 - BitVec.ofNat 64 (S + 224)) (S + 224 + 8) q := by
  unfold InRange at *; bv_omega

/-- **The wait's slots `F + 8` and the guard's** at the view `md` (RSP `F - 8`): in the call's stack, off `drain`'s. -/
theorem PSite.wait_slots (hX : P.Ok) (h : AppendCallPre rt S Sw Sd C m) {p : BitVec 64} {md : MachineData} (hrsp : rspOf md = C.F - 8#64)
    {q : BitVec 64} (hq : (P.waitCtx p md).Slot q) : scratchRet m (S + 224) q ∧ ¬ scratchRet md (Sd + drainFrame) q := by
  obtain ⟨o, ho, hin⟩ := hq
  have hlo := h.frameLo
  have hhi := h.frameHi
  have hsd := h.sd
  have e2 : rspOf m = C.F + BitVec.ofNat 64 216 := h.rsp
  have e : drainFrame = 128 := rfl
  have hgs := hX.gs
  rw [e] at hsd ⊢
  have hsp : (P.waitCtx p md).sp = C.F - 8#64 + 8#64 := by
    show rspOf md + 8#64 = _
    rw [hrsp]
  rw [hsp] at hin
  unfold scratchRet
  rw [e2, hrsp]
  have ho : o = 8 ∨ o = P.L.gs := by simpa [PSite.waitCtx, PSite.slots] using ho
  have ho : 8 ≤ o ∧ o + 8 ≤ 168 := by omega
  clear hgs
  unfold InRange at *
  constructor <;> bv_omega

/-- **`PoolWayNew` at the view** for the runtime and lines of `POOL`'s test: `PoolWayNew.of_winLow` through the lock, the guard, the
window's head, `xmWr`'s `Pool` words and the return slot. -/
theorem PSite.At.way (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (ho : P.At K0 rt S C m σ l st mL n o) :
    PoolWayNew rt C m σ l (P.view K0 C Sd o.data).dmem := by
  have hF : FrameFit S C.F := h.toAppendCallPre.frameFit
  have hmem := PSite.view_mem (C := C) (Sd := Sd) hX K0 o.data
  have hT := ho.two
  have w := ho.free.way
  have hd := ho.dmem
  have hgs := hX.gs
  have hK : Kept st.data.dmem (P.view K0 C Sd o.data).dmem := fun q hq ↦ by
    rw [hmem]
    exact Open.put_kept (Open.put_kept (Open.put_kept (ho.op.kept q (by rw [hd]; exact hq))))
  refine PoolWayNew.of_winLow (W := fun q ↦ (WinW C.p q ∨ InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q) ∨ low C.F S q)
    h hT w hK (fun q hq ↦ ?_) (fun _ hq ↦ hq) ho.own
  have hl : ¬ low C.F S q := fun hl ↦ hq (.inr hl)
  have hw : ¬ WinW C.p q := fun hw ↦ hq (.inl (.inl hw))
  rw [hmem, Open.put_off fun hr ↦ hl (low_of_frame hF (by unfold InRange at *; omega))]
  show (Open.put (Open.put o.data.dmem _ _ 8) C.p _ 8).get? q = _
  rw [Open.put_off fun h1 ↦ hw (.inl h1), Open.put_off fun h0 ↦ hw (.inr (.inr (.inl h0)))]
  refine (ho.same q fun hx ↦ ?_).trans (by rw [hd])
  rcases hx with hx | hx | hx
  · exact hq (.inl (.inr hx))
  · exact hl (slot_range_low hF (by omega) hx)
  · exact hw hx.win

omit [Host] in
/-- A known register's value is in the list. -/
theorem mem_of_lookup : ∀ {l : List (Reg64 × Nat)} {r : Reg64} {n : Nat}, l.lookup r = some n → (r, n) ∈ l
  | [], _, _, h => nomatch h
  | (a, b) :: l, r, n, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e
      cases h
      obtain rfl : r = a := by cases r <;> cases a <;> first | rfl | exact nomatch e
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

omit [Host] in
/-- **What a wait's site must know** (`Ctx.Ok`), for any pool register and slots. -/
theorem quietCtx_ok {p : BitVec 64} {m : MachineData} {pR : Reg64} {offs : List Nat} (hs : pR ≠ .rsp)
    (hr : m.regs.get64 pR = p) (hnw : NoWrap p 640)
    (hmap : ∀ o ∈ offs, Mapped m.dmem (rspOf m + 8#64 + BitVec.ofNat 64 o) 8)
    (hsnw : ∀ o ∈ offs, (rspOf m + 8#64 + BitVec.ofNat 64 o).toNat + 8 ≤ 2 ^ 64)
    (hap : ∀ o ∈ offs, Apart (p + BitVec.ofNat 64 poolEntry) 8 (rspOf m + 8#64 + BitVec.ofNat 64 o) 8) :
    (⟨p, m, pR, offs⟩ : Quiet.Ctx).Ok := by
  refine ⟨hr, hs, ?_, hsnw, hmap, hap⟩
  unfold NoWrap at hnw
  show p.toNat + (poolExited + 8) ≤ 2 ^ 64
  simp only [poolExited]
  omega

/-- **The site meets `QuietWait`**: its call entered at `m` with the pool in its register and the known registers `P.kn`; `J` its
states before the call. -/
theorem PSite.quiet (hX : P.Ok) (hp : Placed code K0) {p : BitVec 64} {m : MachineData} {J : MachineState → Prop}
    (hJ : ∀ st₀, J st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf m → reg st₀.data .rdi = p →
      ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = m.regs.get64 g) (hK : (P.waitCtx p m).Ok)
    (hkn : ∀ x ∈ P.kn, m.regs.get64 x.1 = BitVec.ofNat 64 x.2) (hret : retOf m = Host.addrOf (K0 + P.ret)) :
    QuietWait Host.exe p (P.waitCtx p m).Slot m J (Host.addrOf (K0 + P.ret + P.last))
      (Quiet.Inv (P.waitCtx p m) (K0 + P.ret) P.waitTable) :=
  Quiet.quietWait_of (K := P.waitCtx p m) (o := P.last) (kn := P.kn) (Quiet.Frag.of_placed hp P.ret (P.last + 1)) hK hJ
    (fun r n h ↦ hkn (r, n) (mem_of_lookup h)) hret hX.waitCheck

/-- **The table's `Opening` at the contract's view**, for the runtime and the lines of `POOL`'s test. -/
theorem PSite.At.opening (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (hcode : Placed code K0)
    (hbud : rt.budget ≤ Sd + drainFrame) (ho : P.At K0 rt S C m σ l st mL n o) (hroom : CounterRoom C.T n 0) :
    Opening rt S Sd C P.tb (slot C.F 96) n m σ l o (P.view K0 C Sd o.data)
      (P.waitCtx C.p (P.view K0 C Sd o.data)).Slot (fun _ ↦ False) (Host.addrOf (K0 + P.ret + P.last))
      (fun st ↦ ∃ r, Open.Pos ((P.ctx C Sd o.data).seen P.fin (Host.addrOf (K0 + P.cert.call + 1)) o.data) P.fin code K0 P.head 60
        r st)
      (Quiet.Inv (P.waitCtx C.p (P.view K0 C Sd o.data)) (K0 + P.ret) P.waitTable) (fun _ ↦ False) := by
  have hentry := ho.entry (Sd := Sd) hX
  have hopenF := fun {slot : BitVec 64 → Prop} (hslot : ∀ q, InRange (C.F + BitVec.ofNat 64 8) 8 q → slot q) {σ' : RtState}
      (hσ : σ'.thr = C.σ.thr) ↦
    PSite.At.quietOpen hX hcode h ho xopenCtx_p xopenCtx_wp xopenCtx_F xopenCtx_T xopenCtx_N xopenCtx_thr xopenCtx_C xopenCtx_ini
      hbud hslot hσ
  have lowO := fun {q} (hl : low C.F S q) ↦ PSite.At.lowMapped hX h ho hl
  obtain ⟨hret, hkV, -, hrsp, hrdi, hpr, -, hdf, hkn⟩ := hentry
  have hT : 2 ≤ C.T := ho.two
  have hgs := hX.gs
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have hnw : NoWrap C.p 640 := (PoolAt.bytes (h.pool hT).pool).2
  have hmem := PSite.view_mem (C := C) (Sd := Sd) hX K0 o.data
  -- Kept from the opening to the view, so a low byte is mapped at the view.
  have hKo : Kept o.data.dmem (P.view K0 C Sd o.data).dmem := fun q hq ↦ hkV q (Open.put_kept (Open.put_kept hq))
  have lowV : ∀ {q}, low C.F S q → ((P.view K0 C Sd o.data).dmem.get? q).isSome := fun hl ↦ hKo _ (lowO hl)
  obtain ⟨hjob, hctr, hent, hexi, hroom⟩ := ho.job hX h hroom
  -- The wait's site at the view: its slots `F + 8` and the guard's, mapped, apart from `Pool::entry`.
  have hsp : rspOf (P.view K0 C Sd o.data) + 8#64 = C.F := by rw [hrsp, BitVec.sub_add_cancel]
  have eF : ∀ o' : Nat, o' + 8 ≤ 168 → (C.F + BitVec.ofNat 64 o').toNat = C.F.toNat + o' := fun o' ho' ↦ by
    have := hF.hi
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o' < 2 ^ 64),
      Nat.mod_eq_of_lt (show C.F.toNat + o' < 2 ^ 64 by omega)]
  have poolLow : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ low C.F S q := fun q hq ↦ pool_notLow h hT hq
  have h168 : ∀ o' ∈ P.slots, o' + 8 ≤ 168 := fun o' ho' ↦ by
    have : o' = 8 ∨ o' = P.L.gs := by simpa [PSite.slots] using ho'
    omega
  have hK : (P.waitCtx C.p (P.view K0 C Sd o.data)).Ok := by
    refine quietCtx_ok (fun e ↦ absurd (e ▸ hX.finP.1) (by simp [Open.callee])) hpr hnw (fun o' ho' i hi ↦ ?_) (fun o' ho' ↦ ?_) (fun o' ho' ↦ ?_)
    · have h8 : o' + 8 ≤ 168 := h168 o' ho'
      have hl : low C.F S (slot C.F o' + BitVec.ofNat 64 i) := slot_range_low hF h8 (inRange_ofLt hi)
      rw [hsp]
      exact lowV hl
    · have h8 : o' + 8 ≤ 168 := h168 o' ho'
      rw [hsp, eF o' h8]
      have := hF.hi
      omega
    · have h8 : o' + 8 ≤ 168 := h168 o' ho'
      rw [hsp]
      have hnw' : C.p.toNat + 640 ≤ 2 ^ 64 := hnw
      have ea : (C.p + BitVec.ofNat 64 poolEntry).toNat = C.p.toNat + 256 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show poolEntry % 2 ^ 64 = 256 from rfl,
          Nat.mod_eq_of_lt (show C.p.toNat + 256 < 2 ^ 64 by omega)]
      unfold Apart
      rw [ea, eF o' h8]
      by_contra hc
      have hb : max (C.p.toNat + 256) (C.F.toNat + o') < 2 ^ 64 := by
        have := hF.hi; omega
      have hq1 : InRange C.p ProverAsm.Runtime.poolBytes (BitVec.ofNat 64 (max (C.p.toNat + 256) (C.F.toNat + o'))) := by
        rw [Open.inRange_iff (by unfold ProverAsm.Runtime.poolBytes; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
        unfold ProverAsm.Runtime.poolBytes
        omega
      have hq2 : InRange (slot C.F o') 8 (BitVec.ofNat 64 (max (C.p.toNat + 256) (C.F.toNat + o'))) := by
        have := hF.hi
        rw [Open.inRange_iff (by unfold slot; rw [eF o' h8]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
        unfold slot
        rw [eF o' h8]
        omega
      exact poolLow _ hq1 (slot_range_low hF h8 hq2)
  have hslot : ∀ q, InRange (C.F + BitVec.ofNat 64 8) 8 q → (P.waitCtx C.p (P.view K0 C Sd o.data)).Slot q :=
    fun q hq ↦ ⟨8, by simp [PSite.waitCtx, PSite.slots], by show InRange (rspOf (P.view K0 C Sd o.data) + 8#64 + _) 8 q; rw [hsp]; exact hq⟩
  have hopen := hopenF hslot (σ' := σ) ho.free.way.since.threads.2
  have hvr := Open.viewRegs_get (K := P.ctx C Sd o.data) (fin := P.fin) o.data.regs
  have hal : (reg (P.view K0 C Sd o.data) .rdi).toNat % 128 = 0 := by
    rw [hrdi]; exact (h.pool hT).align
  have hwait := PSite.quiet hX (J := fun st ↦ ∃ r, Open.Pos ((P.ctx C Sd o.data).seen P.fin (Host.addrOf (K0 + P.cert.call + 1)) o.data)
      P.fin code K0 P.head 60 r st) hcode (fun st₀ hj hpc h1 h2 ↦
    Open.saved_of (K := (P.ctx C Sd o.data).seen P.fin (Host.addrOf (K0 + P.cert.call + 1)) o.data) (fin := P.fin) (f := code)
      (k := K0) (hd := P.head) (M := 60) hal hvr.1 hvr.2.1 st₀ hj hpc
      h1 (h2.trans (xopenCtx_p (C := C) (Sd := Sd) (cert := P.cert) (thr := C.σ.thr) (o := o.data)).symm)) hK hkn hret
  -- `drain`'s stack below `F - 8`: mapped, within the call's.
  have hFlo := hF.lo
  have hFhi := hF.hi
  have hsd : Sd + 128 ≤ S := hP.sd
  have hal16 := hP.align
  have hfb := hF.fb
  have er : (rspOf (P.view K0 C Sd o.data)).toNat = C.F.toNat - 8 := by rw [hrsp, hfb]
  have hmap : Mapped (P.view K0 C Sd o.data).dmem (rspOf (P.view K0 C Sd o.data) - BitVec.ofNat 64 (Sd + drainFrame))
      (Sd + drainFrame + 8) := fun i hi ↦ by
    have hl : low C.F S (C.F - 8#64 - BitVec.ofNat 64 (Sd + drainFrame) + BitVec.ofNat 64 i) :=
      xstack_low hFlo hFhi (by rw [show drainFrame = 128 from rfl]; omega) hi
    rw [hrsp]
    exact lowV hl
  have hstk : StackOk (P.view K0 C Sd o.data) (Sd + drainFrame) :=
    ⟨by rw [er, show drainFrame = 128 from rfl]; omega, by rw [er]; omega, hmap⟩
  have halign : (rspOf (P.view K0 C Sd o.data)).toNat % 16 = 8 := by rw [er]; omega
  have hsub : ∀ q, scratchRet (P.view K0 C Sd o.data) (Sd + drainFrame) q → scratchRet m (S + 224) q := fun q hq ↦ by
    have e2 : rspOf m = C.F + BitVec.ofNat 64 216 := hP.rsp
    unfold scratchRet at hq ⊢
    rw [hrsp] at hq
    rw [e2]
    exact psub_ret hF.lo hP.frameHi hP.sd hq
  obtain ⟨hd0, hdat, hvtb, htask, -, -⟩ := hjob
  exact ⟨ho.way hX h, ⟨hrdi, hstk, hsub, fun q hq ↦ hq.elim (PSite.wait_slots hX hP hrsp) False.elim⟩, halign, hdf,
    hd0, hdat, hvtb, htask, hctr, hent, hexi, hroom, ⟨_, hopen⟩, hwait, stopsOk_false⟩

/-- **The view keeps `POOL`'s test's memory mapped**: through the lock, the guard, the window's head, `xmWr`'s two `Pool`
words and the return slot. -/
theorem PSite.At.view_kept (hX : P.Ok) (ho : P.At K0 rt S C m σ l st mL n o) : Kept st.data.dmem (P.view K0 C Sd o.data).dmem := fun q hq ↦ by
  rw [PSite.view_mem hX]
  exact Open.put_kept (Open.put_kept (Open.put_kept (ho.op.kept q (by rw [ho.dmem]; exact hq))))

/-- **The view's memory is `POOL`'s test's** but for the `Pool`, the return slot at `F - 8` and the guard's word
at `F + gs`. -/
theorem PSite.At.view_st (hX : P.Ok) (ho : P.At K0 rt S C m σ l st mL n o) :
    ∀ q, ¬ InRange C.p ProverAsm.Runtime.poolBytes q → ¬ InRange (C.F - 8#64) 8 q → ¬ InRange (slot C.F P.L.gs) P.L.guard.n q →
      (P.view K0 C Sd o.data).dmem.get? q = st.data.dmem.get? q := by
  intro q hp hr hg
  have hw : ¬ WinW C.p q := fun hw ↦ hp (WinW.pool hw).1
  rw [PSite.view_mem hX, Open.put_off hr]
  show (Open.put (Open.put o.data.dmem _ _ 8) C.p _ 8).get? q = _
  rw [Open.put_off fun h1 ↦ hw (.inl h1), Open.put_off fun h0 ↦ hw (.inr (.inr (.inl h0)))]
  refine (ho.op.same q fun hx ↦ ?_).trans (by rw [ho.dmem])
  rcases hx with hx | hx | hx
  · exact hp (xlockIn hx)
  · exact hg hx
  · exact hw hx.win

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.view_mem
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.At.win
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.At.entry
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.vtSlot
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.At.job
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.At.way
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.quiet
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.At.opening
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.At.view_kept
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.At.view_st
