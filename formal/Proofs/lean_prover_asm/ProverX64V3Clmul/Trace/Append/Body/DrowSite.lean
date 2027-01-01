module

public import ProverX64V3Clmul.Trace.Append.Body.DrowPoolOpen

/-!
# A `.drow` table's window's site at its opening (x86-64)

`AtDOpen`: the table's opening store (`drow_pool_open`'s end): the loop's end facts from `m0` (`TLoopEndAt`), `POOL`'s test `st`
(`DPool`), the lock's machine `mL` (its memory `st`'s) and `OpenG` from there for the table's task count.

What the window's check (`DrowPool.cert`) reads at the opening:

- `DPool.pb`: a byte of the pool's memory or a worker's (`PoolBytes`) at `st` is `m0`'s, mapped there, off `low`
  (`TLoopEndAt.pubKeep`; not loose at the entry, so mapped at `m0` and not `σL`'s, `PoolWayNew.since`).
- `AtDOpen.cert`: the array's address and length, `syscall`'s GOT slot, the generation, RSP, R13, the direction flag, the zones
  mapped but the records and the own slot, and a started worker's handle.
- `AtDOpen.slot8`: the frame's word at `F + 8` is `IN_TASK`'s address; `AtDOpen.mapAll`: every zone mapped.
- `AtDOpen.sat`, `AtDOpen.quietOpen`: the check's state, and `QuietOpen` for the site.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host]

/-- **At the table's opening store** (`movq $0, 256(%r13)`, the window's directive 8): `drow_pool_open`'s end. -/
def AtDOpen {D : DrowTab} (P : DrowPool D) (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData)
    (o : MachineState) : Prop :=
  ∃ (σT : RtState) (d0 : DataMem) (m0 : MachineData) (σL : RtState) (hv : VecHdr) (l : Nat → BitVec 64 × Nat)
    (st : MachineState) (mL : MachineData), TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l ∧
    DPool D K0 rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st ∧ mL.dmem = st.data.dmem ∧ reg mL .rsp = C.F ∧ mL.df = false ∧
    o.pc = Host.addrOf (K0 + P.oWin + 8) ∧ 2 ≤ (C.Q D.t).idx (C.Q D.t).P 0 ∧
    OpenG C 24 D.t ((C.Q D.t).idx (C.Q D.t).P 0) mL o.data

/-- **The site at the opening, with its slot's value**: `xopenCtx` for `P.cert`, `sl 8` `IN_TASK`'s address. -/
def DrowPool.ctx [Kraken.Labels] {D : DrowTab} (P : DrowPool D) (C : CallG) (Sd : Nat) (o : MachineData) : Open.Ctx :=
  { xopenCtx C Sd P.cert C.σ.thr o with sl := fun o' ↦ if o' = 8 then C.it else 0 }

end

end

public section

section
variable [Host] {D : DrowTab} {P : DrowPool D} {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}

/-- **A byte of the pool's or a worker's memory at the table's `POOL` test** is `m0`'s, mapped there, off `low`. -/
theorem DPool.pb (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σT : RtState} {d0 : DataMem} {m0 : MachineData}
    {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat} (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    {st : MachineState} (hs : DPool D K0 rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st) {q : BitVec 64}
    (hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q) :
    st.data.dmem.get? q = m0.dmem.get? q ∧ (m0.dmem.get? q).isSome ∧ ¬ low C.F S q := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hw0, -, -⟩ := id hE
  have w0 : PoolWayNew rt C m σL l m0.dmem := (hw0 hT).1
  have hsh := E.shared.2.2.2.1 q hpb
  have inR : ∀ {r : BitVec 64 × Nat}, r ∈ C.regs → ¬ InRange r.1 r.2 q := fun hr hin ↦
    hsh.2.2.2 ⟨_, List.mem_append_right _ hr, hin⟩
  have hloose : ¬ Loose C.σ C.T C.lines C.regs m.dmem q := by
    rintro ((h1 | h1 | ⟨i, hi, h1⟩) | ⟨rg, hrg, hin⟩)
    · exact hsh.2.1 h1
    · exact isSome_not_isNone (E.poolBytes_mapped hT hpb) h1
    · exact hsh.2.2.2 ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩), h1⟩
    · exact inR hrg hin
  have hm0 : (m0.dmem.get? q).isSome := w0.since.kept q hloose (E.poolBytes_mapped hT hpb)
  have hlo : ¬ low C.F S q := fun hl ↦ hsh.1 (hP.low_scr hl)
  refine ⟨TLoopEndAt.pubKeep hE hF hs.2.2.2 hm0 (fun h' ↦ hloose (w0.since.own q h')) hlo (fun hh ↦ ?_)
    (fun ⟨b, hb', hin⟩ ↦ inR (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb'))))) hin)
    (fun hi ↦ inR (r := (C.it, 1)) (List.mem_cons_of_mem _ List.mem_cons_self) hi), hm0, hlo⟩
  have hh' : C.Hdr D.t q := show InRange _ 32 q by
    have hw : InRange _ 24 q := hh
    unfold InRange at hw ⊢
    exact Nat.lt_trans hw (by decide)
  exact inR (r := (C.sf, 192)) List.mem_cons_self (Tbl.hdr_rows h.sfNw D.t hh')

/-- **A byte of the frame at the table's `POOL` test**, below `F + 96` or from `F + 152`, is the tasks' end's. -/
theorem DPool.frame (h : AppendCallSite rt S Sw Sd C m) {σT : RtState} {d0 : DataMem} {st : MachineState}
    (hs : DPool D K0 rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st) {o n : Nat}
    (hon : o + n ≤ 96 ∨ (152 ≤ o ∧ o + n ≤ 168)) {q : BitVec 64} (hq : InRange (slot C.F o) n q) :
    st.data.dmem.get? q = d0.get? q := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  obtain ⟨s, hj, -, -, -, -, -, -, -, hso, -⟩ := hs.2.2.2
  obtain ⟨-, σ, hc, cp, dp, dJ, ha, -, -, hsJ, -⟩ := hj
  have hlow : low C.F S q := slot_range_low hF (by omega) hq
  have hit : ¬ InRange C.it 1 q := fun hi ↦
    (hP.fixed q (.inl (CallG.fixed_of (.inr (.inr (.inl hi)))))).2.2.2.1 (hP.low_scr hlow)
  obtain ⟨j1, j2⟩ := slot_off_job hF (by omega) hq
  rw [hso q hit, hsJ q fun h' ↦ h'.elim j1 j2]
  have hin : InRange C.F 168 q := by
    have := hF.hi
    unfold slot at hq
    unfold InRange at hq ⊢
    bv_omega
  exact ha.frame q hin

/-- **`Ctx.Ok` for a window's site** whose certificate has no own slot but `8`, for the call's pool, array,
frame, workers, `drain`'s stack and records: from the entry's facts alone. -/
theorem site_ctxOk_of (h : AppendCallSite rt S Sw Sd C m) (hT2 : 2 ≤ C.T)
    {K : Open.Ctx} (hp : K.p = C.p) (hwp : K.wp = C.wp) (hF : K.F = C.F) (hT : K.T = C.T) (hN : K.N = Sd + drainFrame)
    (hthr : K.thr = C.σ.thr) (hown : ∀ o ∈ K.C.own, o = 8) : K.Ok := by
  have hP := h.toAppendCallPre
  have E := h.entry hT2 .xor
  have PP := h.pool hT2
  have hsd := hP.sd
  have hlo := hP.frameLo
  have hhi := hP.frameHi
  have hsys : "syscall" ∈ runtimeSyms := by simp [runtimeSyms]
  have hpnw := (PoolAt.bytes PP.pool).2
  have hanw := (PoolAt.array PP.pool).2
  have hlive : PoolLive C.σ C.p C.wp C.T m.dmem := E.ready.1.2.2.2.2.2.2.1 hT2
  have hgot := hP.pre.2.2.2.2.1.1 "syscall" hsys
  -- The zones in the entry's terms.
  have zpool : ∀ q, K.In .pool q → PoolMem C.p C.wp C.T m.dmem q := fun q hq ↦ by
    have hq : InRange K.p poolBytes q := hq
    rw [hp] at hq
    exact ⟨hT2, .inl hq⟩
  have zarr : ∀ q, K.In .arr q → PoolMem C.p C.wp C.T m.dmem q := fun q hq ↦ by
    have hq : InRange K.wp (24 * K.T) q := hq
    rw [hwp, hT] at hq
    exact ⟨hT2, .inr (.inl hq)⟩
  have zrecdS : ∀ q, K.In .recd q → StartMem C.σ C.T C.tbs q := fun q ⟨i, h0, hi, hq⟩ ↦ by
    rw [hT] at hi
    rw [hthr] at hq
    exact .inl ⟨i, h0, hi, .inl hq⟩
  have zrecd : ∀ q, K.In .recd q → LateMem C.σ C.T C.tbs q := fun q hq ↦ .inl (zrecdS q hq)
  have zrecdW : ∀ q, K.In .recd q → WorkerMem C.σ C.wp C.T C.tbs m.dmem q := fun q hq ↦ .inr ⟨hT2, zrecdS q hq⟩
  have zown : ∀ q, K.In .own q → low C.F S q := fun q ⟨o, ho, hq⟩ ↦ by
    obtain rfl := hown o ho
    rw [hF] at hq
    exact slot_range_low hP.frameFit (o := 8) (n := 8) (by omega) hq
  have zstk : ∀ q, K.In .stk q → low C.F S q := fun q hq ↦ by
    have hq : InRange (K.F - 8#64 - BitVec.ofNat 64 K.N) (K.N + 8) q := hq
    rw [hF, hN] at hq
    unfold low InRange at *
    unfold drainFrame at hsd hq
    bv_omega
  have zgot : ∀ q, K.In .got q → ¬ GotApart q 1 := fun q hq ha ↦ by
    refine ha "syscall" hsys (q - gotAddr "syscall").toNat hq ?_
    rw [Open.at_off]
    simp [InRange]
  have zgotLow : ∀ q, K.In .got q → ¬ low C.F S q := fun q hq hl ↦ by
    refine hP.got "syscall" hsys (q - gotAddr "syscall").toNat hq ?_
    rw [Open.at_off]
    unfold low InRange at hl
    unfold InRange
    omega
  -- What the entry says of the pool's bytes and the records.
  have sh : ∀ q, PoolMem C.p C.wp C.T m.dmem q ∨ WorkerMem C.σ C.wp C.T C.tbs m.dmem q →
      ¬ scratchRet m (S + 224) q ∧ GotApart q 1 := fun q hq ↦ by
    rcases hq with hq | hq
    · obtain ⟨a, -, c, -⟩ := E.shared.2.2.2.1 q (.inl (.inl hq))
      exact ⟨a, c⟩
    · obtain ⟨a, -, c, -⟩ := E.shared.2.2.2.1 q (.inr hq)
      exact ⟨a, c⟩
  have late := E.ready.2.2.1 hT2
  have offLow : ∀ q, PoolMem C.p C.wp C.T m.dmem q ∨ WorkerMem C.σ C.wp C.T C.tbs m.dmem q → ¬ low C.F S q :=
    fun q hq hl ↦ (sh q hq).1 (hP.low_scr hl)
  refine ⟨hT ▸ hT2, ?_, ?_, fun i h0 hi ↦ ?_, hgot.2.1, ?_, fun o ho ↦ ?_, fun o ho o' ho' hne ↦ ?_, fun z z' q h1 h2 ↦ ?_,
    fun i h0 hi ↦ by rw [hthr]; exact (hlive.2.2.2 i h0 (hT ▸ hi)).2.2.2⟩
  · rw [hwp, hT]; unfold NoWrap workerBytes at hanw; exact hanw
  · rw [hp]; exact hpnw
  · rw [hthr]
    rw [hT] at hi
    exact (h.la.2.2 _ (hlive.2.2.2 i h0 hi).1).2.1
  · rw [hN, hF]; unfold drainFrame at hsd ⊢; omega
  · obtain rfl := hown o ho
    rw [hF]
    omega
  · exact absurd ((hown o ho).trans (hown o' ho').symm) hne
  · have e1 : ∀ q, K.In .pool q → K.In .arr q → False := fun q h1 h2 ↦ by
      have h1 : InRange K.p poolBytes q := h1
      have h2 : InRange K.wp (24 * K.T) q := h2
      rw [hp] at h1
      rw [hwp, hT] at h2
      have hA := PP.workers
      unfold NoWrap at hpnw hanw
      unfold Apart at hA
      unfold workerBytes at hanw hA
      rw [Sym.inRange_iff hpnw] at h1
      rw [Sym.inRange_iff hanw] at h2
      omega
    have e2 : ∀ q, K.In .pool q → K.In .recd q → False := fun q h1 h2 ↦ by
      have h1 : InRange K.p poolBytes q := h1
      rw [hp] at h1
      exact (late q (zrecd q h2)).1 h1
    have e6 : ∀ q, K.In .arr q → K.In .recd q → False := fun q h1 h2 ↦ by
      have h1 : InRange K.wp (24 * K.T) q := h1
      rw [hwp, hT] at h1
      exact (late q (zrecd q h2)).2.1 h1
    have eL : ∀ q, (K.In .pool q ∨ K.In .arr q ∨ K.In .recd q) → (K.In .own q ∨ K.In .stk q) → False := fun q h1 h2 ↦ by
      have hl : low C.F S q := h2.elim (zown q) (zstk q)
      rcases h1 with h1 | h1 | h1
      · exact offLow q (.inl (zpool q h1)) hl
      · exact offLow q (.inl (zarr q h1)) hl
      · exact offLow q (.inr (zrecdW q h1)) hl
    have eG : ∀ q, (K.In .pool q ∨ K.In .arr q ∨ K.In .recd q) → K.In .got q → False := fun q h1 h2 ↦ by
      rcases h1 with h1 | h1 | h1
      · exact zgot q h2 (sh q (.inl (zpool q h1))).2
      · exact zgot q h2 (sh q (.inl (zarr q h1))).2
      · exact zgot q h2 (sh q (.inr (zrecdW q h1))).2
    have eOS : ∀ q, K.In .own q → K.In .stk q → False := fun q ⟨o, ho, h1⟩ h2 ↦ by
      obtain rfl := hown o ho
      have h2 : InRange (K.F - 8#64 - BitVec.ofNat 64 K.N) (K.N + 8) q := h2
      rw [hF] at h1
      rw [hF, hN] at h2
      unfold InRange at h1 h2
      unfold drainFrame at hsd h2
      bv_omega
    have eFG : ∀ q, (K.In .own q ∨ K.In .stk q) → K.In .got q → False := fun q h1 h2 ↦
      zgotLow q h2 (h1.elim (zown q) (zstk q))
    cases z <;> cases z' <;> first
      | rfl
      | exact (e1 q h1 h2).elim | exact (e1 q h2 h1).elim | exact (e2 q h1 h2).elim | exact (e2 q h2 h1).elim
      | exact (e6 q h1 h2).elim | exact (e6 q h2 h1).elim | exact (eOS q h1 h2).elim | exact (eOS q h2 h1).elim
      | exact (eL q (.inl h1) (.inl h2)).elim | exact (eL q (.inl h2) (.inl h1)).elim
      | exact (eL q (.inl h1) (.inr h2)).elim | exact (eL q (.inl h2) (.inr h1)).elim
      | exact (eL q (.inr (.inl h1)) (.inl h2)).elim | exact (eL q (.inr (.inl h2)) (.inl h1)).elim
      | exact (eL q (.inr (.inl h1)) (.inr h2)).elim | exact (eL q (.inr (.inl h2)) (.inr h1)).elim
      | exact (eL q (.inr (.inr h1)) (.inl h2)).elim | exact (eL q (.inr (.inr h2)) (.inl h1)).elim
      | exact (eL q (.inr (.inr h1)) (.inr h2)).elim | exact (eL q (.inr (.inr h2)) (.inr h1)).elim
      | exact (eG q (.inl h1) h2).elim | exact (eG q (.inl h2) h1).elim
      | exact (eG q (.inr (.inl h1)) h2).elim | exact (eG q (.inr (.inl h2)) h1).elim
      | exact (eG q (.inr (.inr h1)) h2).elim | exact (eG q (.inr (.inr h2)) h1).elim
      | exact (eFG q (.inl h1) h2).elim | exact (eFG q (.inl h2) h1).elim
      | exact (eFG q (.inr h1) h2).elim | exact (eFG q (.inr h2) h1).elim

/-- `site_ctxOk_of` for a certificate whose own slots are `[8]` (`xcert`, `P.cert`). -/
theorem site_ctxOk (h : AppendCallSite rt S Sw Sd C m) (hT2 : 2 ≤ C.T)
    {K : Open.Ctx} (hp : K.p = C.p) (hwp : K.wp = C.wp) (hF : K.F = C.F) (hT : K.T = C.T) (hN : K.N = Sd + drainFrame)
    (hthr : K.thr = C.σ.thr) (hown : K.C.own = [8]) : K.Ok :=
  site_ctxOk_of h hT2 hp hwp hF hT hN hthr fun o ho ↦ by
    rw [hown] at ho
    exact List.mem_singleton.mp ho

/-- **A low byte at the table's `POOL` test is mapped** (the resize's `RsRt.lowOk` at the job's words, kept). -/
theorem DPool.lowMapped {σT : RtState} {d0 : DataMem} {st : MachineState}
    (hs : DPool D K0 rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st) {q : BitVec 64} (hl : low C.F S q) :
    (st.data.dmem.get? q).isSome := by
  obtain ⟨s, hj, -, -, -, -, -, -, hk, -, -⟩ := hs.2.2.2
  obtain ⟨-, σ, hc, cp, dp, dJ, ha, -, hkJ, -⟩ := hj
  exact hk q (hkJ q (ha.rs.lowOk q hl).1)

/-- **The opening's state for the check**, but the workers' records: what `Open.Sat` and `Open.Mem` ask of `o` for the
site `xopenCtx C Sd P.cert C.σ.thr o.data`, but `Mem.map` at `.recd` and `.own` (`AtXOpen.cert` for the `XOR` table). -/
theorem AtDOpen.cert (h : AppendCallSite rt S Sw Sd C m) {o : MachineState} (ho : AtDOpen P K0 rt S C m o) :
    Open.Bytes o.data.dmem (C.p + BitVec.ofNat 64 576) 8 C.wp ∧
      Open.Bytes o.data.dmem (C.p + BitVec.ofNat 64 584) 8 (BitVec.ofNat 64 C.T) ∧
      Open.Bytes o.data.dmem (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec ∧
      Open.Bytes o.data.dmem C.p 8 (xopenCtx C Sd P.cert C.σ.thr o.data).g0 ∧
      o.data.regs.get64 .rsp = C.F ∧ o.data.regs.get64 .r13 = C.p ∧ o.data.df = false ∧
      (∀ z q, z ≠ .recd → z ≠ .own → (xopenCtx C Sd P.cert C.σ.thr o.data).In z q → (o.data.dmem.get? q).isSome) ∧
      (∀ i, 0 < i → i < C.T → WordAt o.data.dmem (onceAddr C.wp i) 4 0 →
        Open.Bytes o.data.dmem (C.wp + BitVec.ofNat 64 (24 * i)) 8 (C.σ.thr i)) := by
  obtain ⟨σT, d0, m0, σL, hv, l, st, mL, hE, hs, hd, hrspL, hdfL, -, -, x⟩ := ho
  have hT : 2 ≤ C.T := hs.2.2.1
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have PP := h.pool hT
  have hpa := PP.pool
  have hsys : "syscall" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hw0, -, -⟩ := id hE
  have w0 : PoolWayNew rt C m σL l m0.dmem := (hw0 hT).1
  have pb : ∀ {q}, PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q →
      st.data.dmem.get? q = m0.dmem.get? q ∧ (m0.dmem.get? q).isSome ∧ ¬ low C.F S q := fun hq ↦ DPool.pb h hT hE hs hq
  have hn1 := (PoolAt.bytes hpa).2
  have lockPool : ∀ {q}, InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q → InRange C.p ProverAsm.Runtime.poolBytes q :=
    fun hq ↦ BarFix.sub hq (show poolDispatchLock + 4 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)
  -- A byte of the pool's or a worker's memory off the lock's word and `WinP` is `m0`'s.
  have eqO : ∀ q, PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q → ¬ InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q →
      ¬ WinP C.p q → o.data.dmem.get? q = m0.dmem.get? q := fun q hq hl hw ↦
    (x.same q fun h' ↦ h'.elim hl fun h' ↦ h'.elim (fun hs' ↦ (pb hq).2.2 (slot_range_low hF (by omega) hs')) hw).trans
      (by rw [hd]; exact (pb hq).1)
  have hiW : ∀ {o' v : Nat}, 540 ≤ o' → o' + 8 ≤ 640 → WordAt m0.dmem (C.p + BitVec.ofNat 64 o') 8 v →
      WordAt o.data.dmem (C.p + BitVec.ofNat 64 o') 8 v := fun {o' v} h1 h2 hw ↦ hw.of_agree fun i hi ↦ by
    refine eqO _ (Or.inl (Or.inl ⟨hT, .inl ?_⟩)) ?_ ?_
    · unfold InRange ProverAsm.Runtime.poolBytes; bv_omega
    · unfold InRange poolDispatchLock; bv_omega
    · unfold WinP InRange poolCounter poolExited poolJob; bv_omega
  -- The workers' array: off the `Pool`, so `m0`'s.
  have arrOff : ∀ q, InRange C.wp (workerBytes * C.T) q → ¬ InRange C.p ProverAsm.Runtime.poolBytes q := fun q h1 h2 ↦ by
    have hA := PP.workers
    have n2 := (PoolAt.array hpa).2
    unfold NoWrap at hn1 n2
    rw [Sym.inRange_iff n2] at h1
    rw [Sym.inRange_iff hn1] at h2
    unfold Apart at hA
    omega
  have hArr : ∀ q, InRange C.wp (workerBytes * C.T) q → o.data.dmem.get? q = m0.dmem.get? q := fun q hq ↦
    eqO q (Or.inl (Or.inl ⟨hT, .inr (.inl hq)⟩)) (fun hl ↦ arrOff q hq (lockPool hl)) fun hw ↦ arrOff q hq hw.win.pool.1
  have arrM : ∀ q, InRange C.wp (workerBytes * C.T) q → (m0.dmem.get? q).isSome := fun q hq ↦
    (pb (Or.inl (Or.inl ⟨hT, .inr (.inl hq)⟩))).2.1
  -- `syscall`'s GOT slot: `m0`'s (`PoolWayNew.rt`), kept to `POOL`'s test and to the opening.
  have hgs := w0.rt.2.2.1 "syscall" hsys
  have gotFix : ∀ i < 8, ∀ {q}, C.Fixed m.dmem q → q ≠ gotAddr "syscall" + BitVec.ofNat 64 i := fun i hi q hq e ↦
    (hP.fixed q (.inl hq)).2.2.2.2 "syscall" hsys i hi (by rw [e]; unfold InRange; simp)
  have hgotS : ∀ i < 8, st.data.dmem.get? (gotAddr "syscall" + BitVec.ofNat 64 i) =
      m0.dmem.get? (gotAddr "syscall" + BitVec.ofNat 64 i) := fun i hi ↦ by
    refine TLoopEndAt.pubKeep hE hF hs.2.2.2 (hgs.1.1 i hi) (hgs.2.2 i hi) (fun hl ↦ hP.got _ hsys i hi ?_) (fun hh ↦ ?_)
      (fun ⟨b, hb, hin⟩ ↦ ?_) (fun hit ↦ gotFix i hi (CallG.fixed_of (.inr (.inr (.inl hit)))) rfl)
    · unfold low InRange at hl
      unfold InRange
      omega
    · have hh' : C.Hdr D.t (gotAddr "syscall" + BitVec.ofNat 64 i) := show InRange _ 32 _ by
        have hw : InRange _ 24 _ := hh
        unfold InRange at hw ⊢
        exact Nat.lt_trans hw (by decide)
      exact gotFix i hi (.inl ⟨D.t, .inl hh'⟩) rfl
    · exact hP.pre.2.2.2.2.1.2.1 _ (hP.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))))
        "syscall" hsys i hi hin
  have hgot : WordAt o.data.dmem (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec.toNat :=
    hgs.1.of_agree fun i hi ↦ by
      refine (x.same _ fun hw ↦ ?_).trans (by rw [hd]; exact hgotS i hi)
      have hpool : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → q ≠ gotAddr "syscall" + BitVec.ofNat 64 i :=
        fun q hq e ↦ PP.got _ hsys i hi (e ▸ ⟨hT, .inl hq⟩)
      rcases hw with hl | hs' | hw
      · exact hpool _ (lockPool hl) rfl
      · refine hP.got _ hsys i hi ?_
        have hl := slot_range_low hF (by omega) hs'
        unfold low InRange at hl
        unfold InRange
        omega
      · exact hpool _ hw.win.pool.1 rfl
  have hwp := hiW (by decide) (by decide) w0.workers
  have hlen := hiW (by decide) (by decide) w0.len
  have hT64 : C.T < 2 ^ 64 := by
    have := (PoolAt.array hpa).2; unfold NoWrap workerBytes at this; omega
  have hpm : ∀ i < 640, (o.data.dmem.get? (C.p + BitVec.ofNat 64 i)).isSome := fun i hi ↦
    x.kept _ (by
      have e := pb (q := C.p + BitVec.ofNat 64 i) (Or.inl (Or.inl ⟨hT, .inl (inRange_ofLt hi)⟩))
      rw [hd, e.1]
      exact e.2.1)
  have hgen : WordAt o.data.dmem C.p 8 (wordOf o.data.dmem C.p 8) := ⟨fun i hi ↦ hpm i (by omega), rfl⟩
  have hlive := E.ready.1.2.2.2.2.2.2.1 hT
  refine ⟨?_, Open.Bytes.of_wordAt hlen hT64, ?_, by rw [xopenCtx_g0]; exact Open.Bytes.of_wordAt hgen (Quiet.WordAt.lt64 hgen),
    x.rsp.trans hrspL, x.r13, x.df.trans hdfL, fun z q h1 h2 hq ↦ ?_, fun i h0 hi ho' ↦ ?_⟩
  · have := Open.Bytes.of_wordAt hwp C.wp.isLt
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · have := Open.Bytes.of_wordAt hgot (Kraken.label! "syscall").toBitVec.isLt
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · cases z with
    | pool =>
      have hq : InRange (xopenCtx C Sd P.cert C.σ.thr o.data).p ProverAsm.Runtime.poolBytes q := hq
      rw [xopenCtx_p] at hq
      have := hpm (q - C.p).toNat hq
      rwa [Open.at_off] at this
    | arr =>
      have hq : InRange (xopenCtx C Sd P.cert C.σ.thr o.data).wp (24 * (xopenCtx C Sd P.cert C.σ.thr o.data).T) q := hq
      rw [xopenCtx_wp, xopenCtx_T] at hq
      rw [hArr q hq]
      exact arrM q hq
    | recd => exact absurd rfl h1
    | own => exact absurd rfl h2
    | stk =>
      have hq : InRange ((xopenCtx C Sd P.cert C.σ.thr o.data).F - 8#64 - BitVec.ofNat 64 (xopenCtx C Sd P.cert C.σ.thr o.data).N)
          ((xopenCtx C Sd P.cert C.σ.thr o.data).N + 8) q := hq
      rw [xopenCtx_F, xopenCtx_N] at hq
      have hsd : Sd + drainFrame ≤ S := hP.sd
      have hl : low C.F S q := by
        have := hF.lo
        have := hF.hi
        unfold drainFrame at hsd hq
        unfold low InRange at *
        bv_omega
      exact x.kept _ (by rw [hd]; exact DPool.lowMapped hs hl)
    | got =>
      have hq : InRange (gotAddr "syscall") 8 q := hq
      have := hgot.1 (q - gotAddr "syscall").toNat hq
      rwa [Open.at_off] at this
  · -- A started worker's handle: `PoolWayNew.since.started` from the entry's `PoolLive`; the array `m0`'s.
    have ho0 : WordAt m0.dmem (onceAddr C.wp i) 4 0 := once_congr hi (fun q hq ↦ (hArr q hq).symm) ho'
    have hthr : threadOf m0.dmem C.wp i = C.σ.thr i := by
      rcases w0.since.started i hi ho0 with ⟨hm, e⟩ | ⟨-, e⟩
      · exact e.trans ((hlive.2.2.2 i h0 hi).2.2.1 hm)
      · exact e
    have h24 : 24 * C.T ≤ 2 ^ 64 := by
      have := (PoolAt.array hpa).2; unfold NoWrap workerBytes at this; omega
    have harrB : ∀ j < 8, InRange C.wp (workerBytes * C.T) (C.wp + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) :=
      fun j hj ↦ by unfold InRange workerBytes; bv_omega
    have heq : threadOf o.data.dmem C.wp i = C.σ.thr i := by
      rw [← hthr]
      show BitVec.ofNat 64 (wordOf o.data.dmem (C.wp + BitVec.ofNat 64 (24 * i)) 8) =
        BitVec.ofNat 64 (wordOf m0.dmem (C.wp + BitVec.ofNat 64 (24 * i)) 8)
      rw [wordOf_congr fun j hj ↦ hArr _ (harrB j hj)]
    have hb := Open.thr_bytes (K := xopenCtx C Sd P.cert C.σ.thr o.data) (d := o.data.dmem) (j := i) (x := C.σ.thr i)
      (fun j hj ↦ by rw [xopenCtx_wp, hArr _ (harrB j hj)]; exact arrM _ (harrB j hj)) (by rw [xopenCtx_wp]; exact heq)
    rwa [xopenCtx_wp] at hb

/-- **The frame's word at `F + 8` at the opening is `IN_TASK`'s address**: the tasks' end's (`TLoopEndAt`), kept by
the resize's frame, the job's words and `IN_TASK`'s set (`DPool.frame`) and by the lock, the guard and the window (`OpenG`). -/
theorem AtDOpen.slot8 {o : MachineState} (ho : AtDOpen P K0 rt S C m o) (h : AppendCallSite rt S Sw Sd C m) :
    WordAt o.data.dmem (slot C.F 8) 8 C.it.toNat := by
  obtain ⟨σT, d0, m0, σL, hv, l, st, mL, hE, hs, hd, -, -, -, -, x⟩ := ho
  have hT : 2 ≤ C.T := hs.2.2.1
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have hn1 := (PoolAt.bytes (h.pool hT).pool).2
  refine hE.2.2.2.2.2.2.2.2.1.of_agree fun i hi ↦ ?_
  have hq : InRange (slot C.F 8) 8 (slot C.F 8 + BitVec.ofNat 64 i) := inRange_ofLt hi
  have hl : low C.F S (slot C.F 8 + BitVec.ofNat 64 i) := slot_range_low hF (by omega) hq
  have poolOff : ¬ InRange C.p ProverAsm.Runtime.poolBytes (slot C.F 8 + BitVec.ofNat 64 i) := fun hp ↦
    (E.shared.2.2.2.1 _ (.inl (.inl ⟨hT, .inl hp⟩))).1 (hP.low_scr hl)
  refine (x.same _ fun hw ↦ ?_).trans (by rw [hd]; exact DPool.frame h hs (by omega) hq)
  rcases hw with hw | hw | hw
  · exact poolOff (BarFix.sub hw (show poolDispatchLock + 4 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))
  · have := hF.lo
    have := hF.hi
    unfold slot InRange at hw hq
    bv_omega
  · exact poolOff hw.win.pool.1

/-- **`Open.Mem.map` at the opening, all six zones**, for the site `xopenCtx C Sd P.cert C.σ.thr o.data`: `AtDOpen.cert`
and the records (a worker's memory, `DPool.pb`) and the own slot (the frame) mapped. -/
theorem AtDOpen.mapAll (h : AppendCallSite rt S Sw Sd C m) {o : MachineState} (ho : AtDOpen P K0 rt S C m o)
    (hT : (xopenCtx C Sd P.cert C.σ.thr o.data).T = C.T) (hthr : (xopenCtx C Sd P.cert C.σ.thr o.data).thr = C.σ.thr)
    (hF : (xopenCtx C Sd P.cert C.σ.thr o.data).F = C.F) (hC : (xopenCtx C Sd P.cert C.σ.thr o.data).C = P.cert) :
    ∀ z q, (xopenCtx C Sd P.cert C.σ.thr o.data).In z q → (o.data.dmem.get? q).isSome := by
  have hc := (AtDOpen.cert (Sd := Sd) h ho).2.2.2.2.2.2.2.1
  obtain ⟨σT, d0, m0, σL, hv, l, st, mL, hE, hs, hd, -, -, -, -, x⟩ := ho
  have hT2 : 2 ≤ C.T := hs.2.2.1
  have hP := h.toAppendCallPre
  intro z q hq
  by_cases hr : z = .recd
  · subst hr
    obtain ⟨i, h0, hi, hq⟩ := hq
    rw [hT] at hi
    rw [hthr] at hq
    have e := DPool.pb h hT2 hE hs (q := q) (.inr (.inr ⟨hT2, .inl ⟨i, h0, hi, .inl hq⟩⟩))
    exact x.kept _ (by rw [hd, e.1]; exact e.2.1)
  by_cases hw : z = .own
  · subst hw
    obtain ⟨off, hoff, hq⟩ := hq
    rw [hC] at hoff
    rw [hF] at hq
    have hoff : off = 8 := List.mem_singleton.mp hoff
    subst hoff
    exact x.kept _ (by rw [hd]; exact DPool.lowMapped hs (slot_range_low hP.frameFit (by omega) hq))
  exact hc z q hr hw hq

/-- The frame's word at RSP is mapped at the opening. -/
theorem AtDOpen.topMapped (h : AppendCallSite rt S Sw Sd C m) {o : MachineState} (ho : AtDOpen P K0 rt S C m o) {q : BitVec 64}
    (hq : InRange (slot C.F 0) 8 q) : (o.data.dmem.get? q).isSome := by
  obtain ⟨σT, d0, m0, σL, hv, l, st, mL, hE, hs, hd, -, -, -, -, x⟩ := ho
  exact x.kept _ (by rw [hd]; exact DPool.lowMapped hs (slot_range_low h.toAppendCallPre.frameFit (o := 0) (by decide) hq))

/-- **The check's state at the opening** (`Open.sat_open`), for the site `mctx`: the pool in R13, no own slot holding it. -/
theorem AtDOpen.sat {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {o : MachineState} (ho : AtDOpen P K0 rt S C m o)
    (hp : (xopenCtx C Sd P.cert C.σ.thr o.data).p = C.p) (hwp : (xopenCtx C Sd P.cert C.σ.thr o.data).wp = C.wp)
    (hF : (xopenCtx C Sd P.cert C.σ.thr o.data).F = C.F) (hT : (xopenCtx C Sd P.cert C.σ.thr o.data).T = C.T)
    (hthr : (xopenCtx C Sd P.cert C.σ.thr o.data).thr = C.σ.thr) (hC : (xopenCtx C Sd P.cert C.σ.thr o.data).C = P.cert)
    (hini : (xopenCtx C Sd P.cert C.σ.thr o.data).ini = fun r ↦ o.data.regs.get64 r) :
    Open.Sat (P.ctx C Sd o.data) 0 1#64 (Open.openSt .r13 [] P.cert) o.data := by
  obtain ⟨hwpB, hlenB, hgotB, hg0, hrsp, hr13, hdf, -, hhdl⟩ := AtDOpen.cert h ho
  have hmap := AtDOpen.mapAll h ho hT hthr hF hC
  have h8 := AtDOpen.slot8 ho h
  have hp' : (P.ctx C Sd o.data).p = C.p := hp
  have hwp' : (P.ctx C Sd o.data).wp = C.wp := hwp
  have hF' : (P.ctx C Sd o.data).F = C.F := hF
  have hT' : (P.ctx C Sd o.data).T = C.T := hT
  have hthr' : (P.ctx C Sd o.data).thr = C.σ.thr := hthr
  have hC' : (P.ctx C Sd o.data).C = P.cert := hC
  have hsl : (P.ctx C Sd o.data).sl 8 = C.it := by
    show (if (8 : Nat) = 8 then C.it else 0) = C.it
    simp
  have hst := Open.sat_open (K := P.ctx C Sd o.data) (pR := .r13) (ps := [])
    (d := o.data) ⟨by rw [hp', hwp']; exact hwpB, by rw [hp', hT']; exact hlenB, hgotB, fun z q hq ↦ hmap z q hq,
      fun i h0 hi ho' ↦ by
        rw [hT'] at hi
        rw [hwp'] at ho' ⊢
        rw [hthr']
        exact hhdl i h0 hi ho',
      fun q hq ↦ by
        rw [hF', ← BitVec.add_zero C.F] at hq
        exact AtDOpen.topMapped h ho hq⟩ (by rw [hF']; exact hrsp) (by rw [hp']; exact hr13) hini (by rw [hp']; exact hg0)
    (fun o' ho' ↦ by
      rw [hC'] at ho'
      have ho' : o' = 8 := List.mem_singleton.mp ho'
      subst ho'
      rw [hsl, hF']
      have := Open.Bytes.of_wordAt h8 C.it.isLt
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this) (fun _ ho' ↦ absurd ho' List.not_mem_nil) hdf
  rw [hC'] at hst
  exact hst

/-- **`QuietOpen` for the site** at the opening, from `Open.quietOpen_view` on `P.cert`, for the site `mctx` and a runtime
`σ` with the entry's threads. -/
theorem AtDOpen.quietOpen (hX : P.Ok) {K0 : Nat} (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {o : MachineState}
    (ho : AtDOpen P K0 rt S C m o)
    (hp : (xopenCtx C Sd P.cert C.σ.thr o.data).p = C.p) (hwp : (xopenCtx C Sd P.cert C.σ.thr o.data).wp = C.wp)
    (hF : (xopenCtx C Sd P.cert C.σ.thr o.data).F = C.F) (hT : (xopenCtx C Sd P.cert C.σ.thr o.data).T = C.T)
    (hN : (xopenCtx C Sd P.cert C.σ.thr o.data).N = Sd + drainFrame)
    (hthr : (xopenCtx C Sd P.cert C.σ.thr o.data).thr = C.σ.thr) (hC : (xopenCtx C Sd P.cert C.σ.thr o.data).C = P.cert)
    (hini : (xopenCtx C Sd P.cert C.σ.thr o.data).ini = fun r ↦ o.data.regs.get64 r)
    (hbud : rt.budget ≤ Sd + drainFrame) {slot : BitVec 64 → Prop}
    (hslot : ∀ q, InRange (C.F + BitVec.ofNat 64 8) 8 q → slot q)
    {σ : RtState} (hσ : σ.thr = C.σ.thr) :
      QuietOpen Host.exe rt Sd C.T C.wp σ slot (fun _ ↦ False) o
        ((P.ctx C Sd o.data).view P.fin (Host.addrOf (K0 + P.cert.call + 1)) o.data)
        (fun st ↦ ∃ r, Open.Pos ((P.ctx C Sd o.data).seen P.fin (Host.addrOf (K0 + P.cert.call + 1)) o.data) P.fin code K0 P.head 60
          r st)
        (Open.bound ((P.ctx C Sd o.data).seen P.fin (Host.addrOf (K0 + P.cert.call + 1)) o.data) P.fin code K0 P.head 60) := by
  have hp' : (P.ctx C Sd o.data).p = C.p := hp
  have hwp' : (P.ctx C Sd o.data).wp = C.wp := hwp
  have hF' : (P.ctx C Sd o.data).F = C.F := hF
  have hT' : (P.ctx C Sd o.data).T = C.T := hT
  have hN' : (P.ctx C Sd o.data).N = Sd + drainFrame := hN
  have hthr' : (P.ctx C Sd o.data).thr = C.σ.thr := hthr
  have hC' : (P.ctx C Sd o.data).C = P.cert := hC
  have hSat := ho.sat h hp hwp hF hT hthr hC hini
  have hfrag : Quiet.Frag code K0 := by
    have := Quiet.Frag.of_placed hcode 0 code.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  obtain ⟨_, _, _, _, _, _, _, mL, -, hs, -, -, -, hpc, -, x⟩ := ho
  have hT2 : 2 ≤ C.T := hs.2.2.1
  have hOk := site_ctxOk h hT2 hp' hwp' hF' hT' hN' hthr' (by rw [hC']; rfl)
  have hshut : ∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem ((P.ctx C Sd o.data).p + BitVec.ofNat 64 poolEntry) 8 v := by
    rw [hp']
    exact x.shut
  have hpc' : o.pc = Host.addrOf (K0 + (P.oWin + 8)) := by rw [hpc, Nat.add_assoc]
  have hal : (P.ctx C Sd o.data).p.toNat % 128 = 0 := by
    rw [hp']
    exact (h.pool hT2).align
  have hchk : Open.check (P.ctx C Sd o.data).C P.fin code P.head 60 (P.oWin + 8) (Open.openSt .r13 [] P.cert) = true := by
    rw [hC']; exact hX.check
  have hfix : P.fin.fixed (P.ctx C Sd o.data).C = true := by rw [hC']; exact hX.fixed
  have q := Open.quietOpen_view (K := P.ctx C Sd o.data) (rt := rt) (S := Sd) (σ := σ) (slot := slot)
    (priv := fun _ ↦ False) hfrag hOk hchk hfix hpc' hSat (hthr'.trans hσ.symm) hN' hbud hal (by rw [hF']; exact h.frameFit.al)
    (fun q ⟨o', ho', hq⟩ ↦ by
      rw [hC'] at ho'
      have ho' : o' = 8 := List.mem_singleton.mp ho'
      subst ho'
      rw [hF'] at hq
      exact hslot q hq)
    (fun q ↦ ⟨False.elim, fun ⟨_, ho', _⟩ ↦ by rw [hC'] at ho'; exact absurd ho' List.not_mem_nil⟩) hshut
  rw [hT', hwp', hC'] at q
  exact q

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.DPool.pb
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.DPool.frame
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.site_ctxOk
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtDOpen.cert
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtDOpen.slot8
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtDOpen.mapAll
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtDOpen.sat
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtDOpen.quietOpen
