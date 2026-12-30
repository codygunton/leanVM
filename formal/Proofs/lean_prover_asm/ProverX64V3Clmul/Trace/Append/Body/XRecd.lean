module

public import ProverX64V3Clmul.Trace.Append.Body.XOpen
public import ProverX64V3Clmul.Runtime.EntryLater
public import ProverAsm.Runtime.OpenSat

/-!
# The workers' records at the `XOR` table's opening (x86-64)

`AtXOpen.recd`: at the opening store (`AtXOpen`, block 54 directive 8), each byte of a worker's record, `threadBytes` at `σ.thr i`
for a worker `0 < i < T` (`C.σ` the runtime at the entry), is mapped, and as at the entry. `AtXOpen.recdMap` states it as
`Open.Mem.map` asks it at the zone `.recd`, for a site `K` whose `T` and `thr` are the call's (`K.T = C.T`, `K.thr = C.σ.thr`, as
`xopenCtx C Sd cert C.σ.thr o.data` has them).

The record's byte is one of what a worker's start writes (`StartMem`, so `WorkerMem`, so `PoolBytes`), so at the entry
(`EntryOk`, `AppendCallSite.entry`): mapped (`EntryOk.poolBytes_mapped`), not the runtime's, off the call's stack and none of the
regions the call may give back, the `XOR` table's old chunks' buffer among them (`SharedApart`); in a live block (`PoolLive`), so
none of the fixed bytes (`IN_TASK`, the `RowSet`'s words); and off the `Pool` (`LateOff`). Then:

- to the lock's machine `mL`, `XHead`'s `EntrySince` (`EntrySince.of_resize`, `.tls`, `.head`): kept mapped (`kept`: only the
  runtime's bytes and the old buffer may go), and as at the entry (`same`);
- to the opening, `XOpenSt`: kept mapped (`kept`), and as at the lock off the lock's word, the guard's and `WinP` (`same`): the
  first and the last are the `Pool`'s, the guard's is the frame's (`low`, the call's stack).

No `PoolWayNew` after the lock is claimed.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **A worker's record at the opening**: mapped, and as at the entry. -/
theorem AtXOpen.recd {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    {i : Nat} (h0 : 0 < i) (hi : i < C.T) {q : BitVec 64} (hq : InRange (C.σ.thr i) threadBytes q) :
    (o.data.dmem.get? q).isSome ∧ o.data.dmem.get? q = m.dmem.get? q := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, -, -, hT, r, x⟩ := ho
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  -- The record's byte, at the entry.
  have hwm : WorkerMem C.σ C.wp C.T C.tbs m.dmem q := .inr ⟨hT, .inl ⟨i, h0, hi, .inl hq⟩⟩
  have hm : (m.dmem.get? q).isSome := E.poolBytes_mapped hT (.inr hwm)
  obtain ⟨hscr, hown, -, hreg⟩ := E.shared.2.2.2.1 q (.inr hwm)
  have hbuf : ¬ InRegions ((C.hc0 .xor).block 24) q := fun ⟨b, hb, hin⟩ ↦ hreg ⟨b, List.mem_append_right _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))))), hin⟩
  have hlive : PoolLive C.σ C.p C.wp C.T m.dmem := E.ready.1.2.2.2.2.2.2.1 hT
  have hin : InLive C.σ q := ⟨_, (hlive.2.2.2 i h0 hi).1, hq⟩
  have hhdr : ¬ C.Hdr .xor q := fun hh ↦ (hP.fixed q (.inl (.inl ⟨.xor, .inl hh⟩))).2.2.1 hin
  have hit : ¬ InRange C.it 1 q := fun hh ↦
    (hP.fixed q (.inl (CallG.fixed_of (.inr (.inr (.inl hh)))))).2.2.1 hin
  have hpool : ¬ InRange C.p ProverAsm.Runtime.poolBytes q :=
    (E.ready.2.2.1 hT q (.inl (.inl ⟨i, h0, hi, .inl hq⟩))).1
  -- To the lock: what is left of the entry.
  have hE : EntrySince rt S C .xor m σ' mL.dmem :=
    ((EntrySince.of_resize hP r.start r.loop r.rsz).tls hP r.call r.rt2).head hP r.kept r.same r.rs.rt
  have hmL : (mL.dmem.get? q).isSome := hE.kept q (fun hw ↦ hw.elim hown hbuf) hm
  have eL : mL.dmem.get? q = m.dmem.get? q := hE.same q hm hown hscr hhdr hbuf hit
  -- To the opening: off the lock's word, the guard's and `WinP`.
  have eO : o.data.dmem.get? q = mL.dmem.get? q := x.same q fun hw ↦ by
    rcases hw with hl | hs | hw
    · exact hpool (by unfold InRange poolDispatchLock ProverAsm.Runtime.poolBytes at *; bv_omega)
    · exact hscr (hP.low_scr (slot_range_low hF (by omega) hs))
    · exact hpool hw.win.pool.1
  exact ⟨x.kept q hmL, eO.trans eL⟩

/-- **`Open.Mem.map` at the zone `.recd`** at the opening, for a site `K` with the call's `T` and records. -/
theorem AtXOpen.recdMap {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    {K : Open.Ctx} (hKT : K.T = C.T) (hKthr : K.thr = C.σ.thr) :
    ∀ q, K.In .recd q → (o.data.dmem.get? q).isSome := by
  rintro q ⟨i, h0, hi, hq⟩
  rw [hKT] at hi
  rw [hKthr] at hq
  exact (ho.recd h h0 hi hq).1

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtXOpen.recd
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtXOpen.recdMap
