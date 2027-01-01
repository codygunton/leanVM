module

public import ProverX64V3Clmul.Trace.Append.Body.XOpenCert

/-!
# The `XOR` window's site: `Ctx.Ok`, the check's state at the opening, and `QuietOpen` (x86-64)

`xctx C Sd o` is the site at the opening `o` (`AtXOpen`): `xopenCtx C Sd xcert C.σ.thr o` (`XCert`), but with `sl 8 = C.it`, the real
value of the frame's word at `F + 8` that the window reads (`AtXOpen.slot8`), where `xopenCtx` has `0`. Its other fields are
`xopenCtx`'s; their equalities to the call's values (`p`, `wp`, `F`, `T`, `N`, `thr`, `C`, `ini`) are explicit hypotheses: they hold by
`rfl` in `XCert`, which does not expose `xopenCtx`.

- `AtXOpen.ctxOk`: `K.Ok` for a site with these values, from the entry's facts: the counts and blocks not wrapping around (`PoolAt`, the
  records' live blocks), `syscall`'s GOT slot (`RtAt` at the lock), `drain`'s stack below the frame (`AppendCallPre.sd`:
  `Sd + drainFrame ≤ S`, `frameLo`), the frame's top (`frameHi`); the six zones pairwise apart: the `Pool` and the array
  (`PoolPre.workers`), either and the records (`LateOff`), all three and the frame (`SharedApart`: off the call's stack, of which the
  frame and `drain`'s stack are part), all three and the GOT slot (`SharedApart`: `GotApart`), the frame and the GOT slot
  (`AppendCallPre.got`), the own slot and `drain`'s stack (offsets).
- `AtXOpen.sat`: the check's state at the opening (`Open.sat_open`): the registers, the generation, the mapped zones (`mapAll`), the
  words of the array (`AtXOpen.cert`), the slot `F + 8` (`slot8`).
- `AtXOpen.quietOpen`: `QuietOpen` (`Open.quietOpen_view`) for the caller's runtime `σ'` at the lock (`XHead`, `XOpenSt`: the same
  `σ'` for the opening, the wake and the dispatch; its threads the entry's,
  `EntrySince.threads`), with `slot` any set that holds the slot `F + 8` (one for `QuietOpen` and `QuietWait`: `xwaitCtx`'s `[8, 24]`),
  `priv` none (the window writes no slot), and the runtime's budget within `drain`'s stack (`hbud`). `hbud` is not in
  `AppendCallSite`: FinishCall takes it from its caller too (`rt.budget ≤ F.Sd`), and the end statements give `rt.budget ≤ S` at their
  budget (`RuntimeFits`, in `RuntimeContracts`), `drain`'s contract at every budget from `S` to `Sw`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **The `XOR` site at the opening, with its slot's value**: `xopenCtx`, but `sl 8` the frame's word at `F + 8` at the opening,
`IN_TASK`'s address (`AtXOpen.slot8`; `xopenCtx` has `0`). -/
def xctx [Kraken.Labels] (C : CallG) (Sd : Nat) (o : MachineData) : Open.Ctx :=
  { xopenCtx C Sd xcert C.σ.thr o with sl := fun o' ↦ if o' = 8 then C.it else 0 }

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **`Ctx.Ok` for the `XOR` site** at the opening. -/
theorem AtXOpen.ctxOk {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    {K : Open.Ctx} (hp : K.p = C.p) (hwp : K.wp = C.wp) (hF : K.F = C.F) (hT : K.T = C.T) (hN : K.N = Sd + drainFrame)
    (hthr : K.thr = C.σ.thr) (hC : K.C = xcert) : K.Ok := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, -, -, hT2, r, x⟩ := ho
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
  have hgot := r.rs.rt.2.2.1 "syscall" hsys
  have hown : K.C.own = [8] := by rw [hC]; rfl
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
    rw [hown, List.mem_singleton] at ho
    subst ho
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
  · rw [hown, List.mem_singleton] at ho
    subst ho
    rw [hF]
    omega
  · rw [hown, List.mem_singleton] at ho ho'
    exact absurd (ho.trans ho'.symm) hne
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
      rw [hown, List.mem_singleton] at ho
      subst ho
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

/-- **The check's state at the opening** (`Open.sat_open`), for the site `xctx`: the pool in R13, no own slot holding it. -/
theorem AtXOpen.sat {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    (hp : (xopenCtx C Sd xcert C.σ.thr o.data).p = C.p) (hwp : (xopenCtx C Sd xcert C.σ.thr o.data).wp = C.wp)
    (hF : (xopenCtx C Sd xcert C.σ.thr o.data).F = C.F) (hT : (xopenCtx C Sd xcert C.σ.thr o.data).T = C.T)
    (hthr : (xopenCtx C Sd xcert C.σ.thr o.data).thr = C.σ.thr) (hC : (xopenCtx C Sd xcert C.σ.thr o.data).C = xcert)
    (hini : (xopenCtx C Sd xcert C.σ.thr o.data).ini = fun r ↦ o.data.regs.get64 r) :
    Open.Sat (xctx C Sd o.data) 0 1#64 (Open.openSt .r13 [] xcert) o.data := by
  obtain ⟨hwpB, hlenB, hgotB, hg0, hrsp, hr13, hdf, -, hhdl⟩ := AtXOpen.cert h xcert ho
  have hmap := AtXOpen.mapAll h ho hT hthr hF hC
  have h8 := AtXOpen.slot8 h ho
  have hp' : (xctx C Sd o.data).p = C.p := hp
  have hwp' : (xctx C Sd o.data).wp = C.wp := hwp
  have hF' : (xctx C Sd o.data).F = C.F := hF
  have hT' : (xctx C Sd o.data).T = C.T := hT
  have hthr' : (xctx C Sd o.data).thr = C.σ.thr := hthr
  have hC' : (xctx C Sd o.data).C = xcert := hC
  have hsl : (xctx C Sd o.data).sl 8 = C.it := by
    show (if (8 : Nat) = 8 then C.it else 0) = C.it
    simp
  have hst := Open.sat_open (K := xctx C Sd o.data) (pR := .r13) (ps := [])
    (d := o.data) ⟨by rw [hp', hwp']; exact hwpB, by rw [hp', hT']; exact hlenB, hgotB, fun z q hq ↦ hmap z q hq,
      fun i h0 hi ho' ↦ by
        rw [hT'] at hi
        rw [hwp'] at ho' ⊢
        rw [hthr']
        exact hhdl i h0 hi ho',
      fun q hq ↦ by
        rw [hF', ← BitVec.add_zero C.F] at hq
        exact AtXOpen.frameMapped h ho (off := 0) (n := 8) (by decide) hq⟩ (by rw [hF']; exact hrsp) (by rw [hp']; exact hr13) hini (by rw [hp']; exact hg0)
    (fun o' ho' ↦ by
      rw [hC'] at ho'
      have ho' : o' = 8 := List.mem_singleton.mp ho'
      subst ho'
      rw [hsl, hF']
      have := Open.Bytes.of_wordAt h8 C.it.isLt
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this) (fun _ ho' ↦ absurd ho' List.not_mem_nil) hdf
  rw [hC'] at hst
  exact hst

/-- **`QuietOpen` for the `XOR` site** at the opening, from `Open.quietOpen_view` on `xcert`, for the site `xctx` and the runtime `σ'`
at the lock (`XHead`): the same threads as at the entry (`EntrySince.threads`). -/
theorem AtXOpen.quietOpen {K0 : Nat} (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {o : MachineState}
    (ho : AtXOpen K0 rt S C m o)
    (hp : (xopenCtx C Sd xcert C.σ.thr o.data).p = C.p) (hwp : (xopenCtx C Sd xcert C.σ.thr o.data).wp = C.wp)
    (hF : (xopenCtx C Sd xcert C.σ.thr o.data).F = C.F) (hT : (xopenCtx C Sd xcert C.σ.thr o.data).T = C.T)
    (hN : (xopenCtx C Sd xcert C.σ.thr o.data).N = Sd + drainFrame)
    (hthr : (xopenCtx C Sd xcert C.σ.thr o.data).thr = C.σ.thr) (hC : (xopenCtx C Sd xcert C.σ.thr o.data).C = xcert)
    (hini : (xopenCtx C Sd xcert C.σ.thr o.data).ini = fun r ↦ o.data.regs.get64 r)
    (hbud : rt.budget ≤ Sd + drainFrame) {slot : BitVec 64 → Prop}
    (hslot : ∀ q, InRange (C.F + BitVec.ofNat 64 8) 8 q → slot q)
    {dS σT hv dT σ hc cp dp dJ σ' d2} {mL : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL)
    (x : XOpenSt C ((C.Q .xor).idx (C.Q .xor).P 0) mL o.data) :
      QuietOpen Host.exe rt Sd C.T C.wp σ' slot (fun _ ↦ False) o
        ((xctx C Sd o.data).view xfin (Host.addrOf (K0 + xcert.call + 1)) o.data)
        (fun st ↦ ∃ r, Open.Pos ((xctx C Sd o.data).seen xfin (Host.addrOf (K0 + xcert.call + 1)) o.data) xfin code K0 xhead 60 r st)
        (Open.bound ((xctx C Sd o.data).seen xfin (Host.addrOf (K0 + xcert.call + 1)) o.data) xfin code K0 xhead 60) := by
  have hp' : (xctx C Sd o.data).p = C.p := hp
  have hwp' : (xctx C Sd o.data).wp = C.wp := hwp
  have hF' : (xctx C Sd o.data).F = C.F := hF
  have hT' : (xctx C Sd o.data).T = C.T := hT
  have hN' : (xctx C Sd o.data).N = Sd + drainFrame := hN
  have hthr' : (xctx C Sd o.data).thr = C.σ.thr := hthr
  have hC' : (xctx C Sd o.data).C = xcert := hC
  have hOk := ho.ctxOk h hp' hwp' hF' hT' hN' hthr' hC'
  have hSat := ho.sat h hp hwp hF hT hthr hC hini
  have hfrag : Quiet.Frag code K0 := by
    have := Quiet.Frag.of_placed hcode 0 code.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpc, -, hT2, -, -⟩ := ho
  have hE : EntrySince rt S C .xor m σ' mL.dmem :=
    ((EntrySince.of_resize h.toAppendCallPre r.start r.loop r.rsz).tls h.toAppendCallPre r.call r.rt2).head h.toAppendCallPre
      r.kept r.same r.rs.rt
  have hshut : ∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem ((xctx C Sd o.data).p + BitVec.ofNat 64 poolEntry) 8 v := by
    rw [hp']
    exact x.shut
  have hpc' : o.pc = Host.addrOf (K0 + (b54Offset + 8)) := by rw [hpc, Nat.add_assoc]
  have hal : (xctx C Sd o.data).p.toNat % 128 = 0 := by
    rw [hp']
    exact (h.pool hT2).align
  have hchk : Open.check (xctx C Sd o.data).C xfin code xhead 60 (b54Offset + 8) (Open.openSt .r13 [] xcert) = true := by
    rw [hC']; exact xcert_check
  have hfix : xfin.fixed (xctx C Sd o.data).C = true := by rw [hC']; exact xcert_fixed
  have q := Open.quietOpen_view (K := xctx C Sd o.data) (rt := rt) (S := Sd) (σ := σ') (slot := slot)
    (priv := fun _ ↦ False) hfrag hOk hchk hfix hpc' hSat (hthr'.trans hE.threads.2.symm) hN' hbud hal (by rw [hF']; exact h.frameFit.al)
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

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtXOpen.ctxOk
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtXOpen.sat
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtXOpen.quietOpen
