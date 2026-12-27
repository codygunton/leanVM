module

public import ProverX64V3Clmul.Ntt.Transform.MdRows
public import ProverX64V3Clmul.Ntt.Transform.MdWalks
public import ProverX64V3Clmul.Ntt.Replicate.FnContract
import ProverX64V3Clmul.Ntt.HandOver.Rows
import ProverAsm.Heavy

/-!
# `transform`: the call of `source::replicate` (840)

After a transpose with no gathered pass the window holds the message once, in its first `2^(log_d - start)` rows, and
the code calls `replicate` to copy it over the domain.

- `Call.LateM.fnPre`: `replicate`'s precondition at the call, from the record.
- `Call.LateM.fnPost`: its return keeps the record, and leaves the rows before the deep layers (`Call.RowsD`).
- `Call.s820t`: the run from 820 to 841.

**Named inputs.** `Replicate.FnSpec` is `replicate`'s contract. `Call.MidRo` says of the caller's memory what
`TransformPre` does not: the `call` slot of its job's vtable and `IN_TASK`'s `tls_index`, both read-only data of the
image, are none of the bytes that may differ from the entry.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.Replicate (FnW FnPost FnSpec)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **The read-only data that the code from 820 on needs**: the `call` slot of the vtable of `replicate`'s job, and
`IN_TASK`'s `tls_index`. -/
structure Call.MidRo (c : Call) (it : BitVec 64) : Prop where
  vt : ∀ q, InRange (addrOf replicateVtableLabel + BitVec.ofNat 64 vtableCall) 8 q → ¬ c.LateS it q
  vtPool : ∀ q, InRange (addrOf replicateVtableLabel + BitVec.ofNat 64 vtableCall) 8 q →
    ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q
  index : TlsIndexAt c.m0.dmem (addrOf inTaskTlsIndexLabel)
  indexOff : ∀ q, InRange (addrOf inTaskTlsIndexLabel) 16 q → ¬ c.LateS it q

/-- **The facts at a cut from 820 on**: the direction flag clear, the plan's numbers, the stack argument's place, and
`IN_TASK`'s address `it`, the thread's block and the byte's offset. -/
structure Call.MidAt (c : Call) (it : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  logD : (g 21).toNat = c.a.N
  deepStart : (g 26).toNat = planDeepStart c.T c.a.N c.a.numNtts c.a.start
  maxG : (g 27).toNat = planFit (2 ^ 17) c.a.numNtts
  num : (g 29).toNat = c.a.numNtts
  addr : g 81 = it
  stk : g 17 + 632#64 = g 19
  tls : g 30 + addrOf inTaskDtpoffLabel = g 81

/-- The facts for ghosts that agree on the plan's. -/
theorem Call.MidAt.congr {c : Call} {it : BitVec 64} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : c.MidAt it g d) (hd : d'.df = false) (hg : ∀ j ∈ [17, 19, 21, 26, 27, 29, 30, 81], g' j = g j) :
    c.MidAt it g' d' where
  df := hd
  logD := (congrArg BitVec.toNat (hg 21 (by decide))).trans h.logD
  deepStart := (congrArg BitVec.toNat (hg 26 (by decide))).trans h.deepStart
  maxG := (congrArg BitVec.toNat (hg 27 (by decide))).trans h.maxG
  num := (congrArg BitVec.toNat (hg 29 (by decide))).trans h.num
  addr := (hg 81 (by decide)).trans h.addr
  stk := by rw [hg 17 (by decide), hg 19 (by decide)]; exact h.stk
  tls := by rw [hg 30 (by decide), hg 81 (by decide)]; exact h.tls

/-- **At cut `B` from 820 on**, with the facts `Q` of its ghosts, the record, and the window's rows before the deep
layers. -/
def Call.AtM [Host] (c : Call) (k : Nat) (it : BitVec 64) (B : Cut2) (Q : (Nat → BitVec 64) → Prop)
    (s : MachineState) : Prop :=
  ∃ g σ ls, At2 k c.m0 fsz c.Out (fun _ _ => False) B (fun g d => c.MidAt it g d ∧ Q g) g s (rtRel c.RtGone) ∧
    c.LateM it σ ls s.data.dmem ∧ c.RowsD s.data.dmem

/-- **At 820 after a transpose** with no gathered pass, the record with its live blocks. -/
def Call.At820n [Host] (c : Call) (k : Nat) (it : BitVec 64) (s : MachineState) : Prop :=
  ∃ g σ ls, At2 k c.m0 fsz c.Out (fun _ _ => False) c820t (c.TiledAt it) g s (rtRel c.RtGone) ∧
    c.Late it σ ls s.data.dmem ∧ NewLiveIn c.σ σ c.T c.sc.lines ls []

end

end

public section

/-- A write of the window keeps every other byte. -/
theorem writeWin_off {d : DataMem} {w q : BitVec 64} {n r held : Nat} {f : ProverAsm.Model.Ntt.Buf}
    (hnw : NoWrap w (8 * (held * n))) (hq : ¬ InRange w (8 * (held * n)) q) :
    (writeWin d w n r held f).get? q = d.get? q := by
  unfold writeWin
  rw [get?_writeBytes _ _ _ _ _ (Nat.le_trans (Nat.le_add_left _ _) hnw)]
  exact ite_eq_right hq

section
variable [Host] {k : Nat} {c : Call} {Sr : Nat} {it : BitVec 64} {σ σ' : RtState} {ls ls' : Nat → BitVec 64 × Nat}
  {m m' : MachineData}

/-- **A byte that the code uses from 820 on** (a cut's region, or `IN_TASK`'s) is none that `replicate` writes. -/
theorem Pre.regs_fnW (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hsh : c.OffShared it)
    (hin : c.InlShared it) (hs : c.PubShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it)
    (hS : Sr + 624 ≤ c.S) (hsp : rspOf m = c.fbase) (L : c.LateRt (c.LateS it) σ ls m.dmem) {q : BitVec 64}
    (hq : InRegions c.regs q ∨ q = it) :
    ¬ FnW Sr σ c.T c.pool c.wp { c.sc with lines := ls } m q := by
  obtain ⟨f1, f2, f3⟩ := hp.regs_free hit hin hs hc hq
  have ho : ¬ c.σ.own q ∧ ¬ scratch m Sr q := by
    rcases hq with hq | rfl
    · obtain ⟨h1, h2⟩ := hp.regs_off harg hS hq
      refine ⟨h1, fun hx => h2 ?_⟩
      have hx : InRange (rspOf m - BitVec.ofNat 64 Sr) Sr q := hx
      rwa [hsp] at hx
    · exact ⟨hit.2.1, fun hx => hc.itStack (hp.callee_stk hS hsp (BarFix.toRet hx)).1⟩
  have hg := hp.regs_gone hit hin hs hc ho.1 hq
  have hpool : 2 ≤ c.T → ¬ (InRange c.pool poolBytes q ∨ LateFree c.σ c.wp c.T c.sc.tbs q) := by
    intro hT
    obtain ⟨rs, hw, -, hsrc, hrdx, -, -, -, hSA⟩ := hp.argRegions
    obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, hSA', -⟩ := hp.pre
    have argR : ∀ {r : BitVec 64 × Nat}, r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb → InRange r.1 r.2 q →
        ¬ (InRange c.pool poolBytes q ∨ LateFree c.σ c.wp c.T c.sc.tbs q) := fun hr hx =>
      hp.late_bytes hT fun hP => (hSA'.2.2.2.1 q hP).2.2.2
        ⟨_, List.mem_append_right _ (List.mem_append_left _ hr), hx⟩
    rcases hq with ⟨r, hr, hx⟩ | rfl
    · simp only [Call.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · by_cases h632 : InRange c.fbase 632 q
        · exact hp.late_bytes hT fun hP => (hp.pool_off hP).1 (hp.fr_stk h632)
        · refine hp.late_bytes hT (hcp.arg q ?_)
          have hx : InRange c.fbase 640 q := hx
          have h8 : off (rspOf c.m0) 8 = c.fbase + BitVec.ofNat 64 632 := by
            show rspOf c.m0 + BitVec.ofNat 64 8 = rspOf c.m0 - BitVec.ofNat 64 624 + BitVec.ofNat 64 632
            bv_omega
          rw [h8]
          unfold InRange at hx h632 ⊢
          bv_omega
      · refine argR (r := (c.a.win, windowBytes)) (by simp [TransformArgs.regions]) ?_
        have hx : InRange (reg c.m0 .rdx) 33 q := hx
        rw [hrdx] at hx
        exact Nat.lt_of_lt_of_le hx (show 33 ≤ windowBytes by decide)
      · exact argR (r := (reg c.m0 .rsi, nttBytes)) (by simp [TransformArgs.regions, nttRegions])
          (Nat.lt_of_lt_of_le hx (show 48 ≤ nttBytes by decide))
      · exact hp.late_bytes hT fun hP => (hp.pool_off hP).2.2.2.2 hx
      · exact argR (r := (reg c.m0 .rdi, 48)) (by simp [TransformArgs.regions]) hx
      · exact fun h => hp.fixed_offS hsh hin (.inl (.inl hx)) (.inl (.inr (.inr (.inr (.inr (.inr ⟨hT, h⟩))))))
    · exact hp.late_bytes hT hcp.it
  rintro (hx | hx | hx | ⟨hT, hx⟩)
  · exact ho.2 hx
  · rcases hx with hx | hx | ⟨i, hi, hx⟩
    · exact hg (L.own q hx)
    · exact ProverAsm.Runtime.not_none_of_some (L.kept q hg f3) hx
    · exact hg (L.lines i hi q hx)
  · exact (L.scr_back hx).elim f2 hg
  · refine hpool hT (hx.imp_right fun hx => hx.imp_left fun hx => ?_)
    exact lateMem_same L.threads hx

/-- What the runtime may change during the call may be released since `transform`'s entry. -/
theorem Call.LateRt.rtMem_gone {W : BitVec 64 → Prop} (L : c.LateRt W σ ls m.dmem) {p : BitVec 64}
    (hx : RtMem σ c.T ls m.dmem p) : c.RtGone p := by
  rcases hx with hx | hx | ⟨i, hi, hx⟩
  · exact L.own p hx
  · refine Classical.byContradiction fun hn => ProverAsm.Runtime.not_none_of_some (L.kept p hn ?_) hx
    cases hm : c.m0.dmem.get? p with
    | none => exact absurd (.inr (.inl (by unfold Unm; rw [hm]; rfl))) hn
    | some v => rfl
  · exact L.lines i hi p hx

/-- **What `replicate` writes** is among the bytes that may differ from the entry. -/
theorem Call.LateRt.fnW_late (L : c.LateRt (c.LateS it) σ ls m.dmem) (hp : Pre c) (hS : Sr + 624 ≤ c.S)
    (hsp : rspOf m = c.fbase) {q : BitVec 64}
    (hq : FnW Sr σ c.T c.pool c.wp { c.sc with lines := ls } m q) : c.LateS it q := by
  rcases hq with hq | hq | hq | ⟨hT, hq⟩
  · exact .inl (.inr (.inr (.inl (hp.callee_stk hS hsp (BarFix.toRet hq)).1)))
  · exact .inl (.inr (.inr (.inr (.inl (L.rtMem_gone hq)))))
  · exact .inl (.inr (.inr (.inr ((L.scr_back hq).elim (fun h => .inr (.inl h)) .inl))))
  · refine .inl (.inr (.inr (.inr (.inr (.inr ⟨hT, hq.imp_right fun hx => hx.imp_left fun hx => ?_⟩)))))
    exact lateMem_same L.threads hx

/-- The window, as a contract's region, in the entry's terms. -/
theorem Pre.window_facts (hp : Pre c) : NoWrap c.a.w (8 * (c.a.windowRows * c.a.numNtts)) ∧
    c.a.windowRows * c.a.numNtts < 2 ^ 64 ∧
    (∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
      ¬ scratchRet c.m0 c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q ∧
        (c.m0.dmem.get? q).isSome ∧ ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q) := by
  obtain ⟨rs, -, hw, -, -, hwin, hR, hSP, hSA⟩ := hp.argRegions
  refine ⟨hwin.2.2.2.2.2.1, hwin.2.1.1, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := region_off hp hR hw hq
  exact ⟨h1, h2, h3, fun hx => hSP q hx ⟨_, hw, hq⟩, BarFix.mapped hwin.2.2.2.2.2.2.2 hq, fun hP =>
    (hSA.2.2.2.1 q hP).2.2.2 ⟨_, List.mem_append_right _ hw, hq⟩⟩

/-- **`replicate`'s precondition** at a call with RDX `0`, from the record. -/
theorem Call.LateM.fnPre (h : c.LateM it σ ls m.dmem) (hp : Pre c)
    (hrl : ¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start) (hsh : c.OffShared it) (hin : c.InlShared it)
    (hs : c.PubShared it) (hv : c.MidRo it) (hS : Sr + 624 ≤ c.S) (hsp : rspOf m = c.fbase) (hdf : m.df = false)
    (hdi : reg m .rdi = c.a.w) (hsi : (reg m .rsi).toNat = c.a.windowRows * c.a.numNtts)
    (hcx : (reg m .rcx).toNat = 2 ^ (c.a.N - c.a.start) * c.a.numNtts) (hdx : reg m .rdx = 0) :
    ReplicateFnPre c.rt Sr σ c.T c.pool c.wp c.cell { c.sc with lines := ls } c.a.numNtts c.a.windowRows
      (2 ^ (c.a.N - c.a.start)) [] m := by
  have L := h.core
  obtain ⟨hnw, -, hwf⟩ := hp.window_facts
  obtain ⟨_, _, -, -, -, -, hsN, -⟩ := hp.args
  have stk : ∀ q, scratchRet m Sr q → scratchRet c.m0 c.S q := fun q hq => (hp.callee_stk hS hsp hq).1
  have stkm : ∀ q, scratchRet c.m0 c.S q → (m.dmem.get? q).isSome := fun q hq =>
    L.kept q (hp.stk_gone hs hq) (hp.stk_some hq)
  obtain ⟨sok, h8⟩ := hp.callee_ok hS hsp stkm
  have wg : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.RtGone q := fun q hq =>
    have ⟨_, a2, _, a4, a5, _⟩ := hwf q hq
    not_gone a2 a5 a4
  have hvt : VtableSlotAt c.m0.dmem (addrOf replicateVtableLabel) vtableCall (vtEntry replicateVtableLabel) :=
    hp.slotAt (by decide +kernel)
  have hSA := h.sharedApart hp hsh hin hs hS hsp
  obtain ⟨hpn, -⟩ := hp.sharedApart
  -- the panic count's bytes
  have pf : ∀ q, InRange (addrOf globalPanicCountLabel) 8 q →
      ¬ scratchRet m Sr q ∧ ¬ InRegions (({ c.sc with lines := ls } : Scratches).regions c.T ++
        [(c.a.w, 8 * (c.a.windowRows * c.a.numNtts))]) q := fun q hq =>
    have hx := hSA.2.2.2.1 q (.inl (.inr (.inr (.inr (.inr hq)))))
    ⟨hx.1, hx.2.2.2⟩
  have offS : ∀ {a : BitVec 64} {n : Nat}, 0 < n → NoWrap a n → (∀ q, InRange a n q → ¬ scratchRet m Sr q) →
      OffStack m Sr a n := fun hn0 hn ha =>
    ⟨hn, ProverX64V3Clmul.Trace.apart_of_not_inRange hn0 (Nat.succ_pos _) fun i hi hx =>
      ha _ hx (ProverAsm.Runtime.inRange_ofLt hi)⟩
  have hw0 : 0 < 8 * (c.a.windowRows * c.a.numNtts) := by
    have := Nat.mul_pos (Nat.two_pow_pos c.a.N) hp.num_pos
    rw [hp.rows_full hrl]
    omega
  have wIn : ∀ i < 8 * (c.a.windowRows * c.a.numNtts),
      InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) (c.a.w + BitVec.ofNat 64 i) := fun i hi =>
    ProverAsm.Runtime.inRange_ofLt hi
  unfold ReplicateFnPre
  simp only [hdi, hdx, ite_true, winRegion]
  refine ⟨hdf, h8, ⟨sok, L.rt.1, L.rt.2.1, fun q hq ho => hp.stk_gone hs (stk q hq) (L.own q ho), L.rt.2.2,
    fun l hl i hi hq => hp.pre.2.2.1.2.2.2.2.2 l hl i hi (stk _ hq)⟩, h.ready hp hsh hin, hsi, hcx, hp.num_pos,
    Nat.two_pow_pos _, ?_, fun i hi => L.kept _ (wg _ (wIn i hi)) (hwf _ (wIn i hi)).2.2.2.2.1, hnw,
    fun hx => absurd rfl hx, ?_, ⟨?_, List.pairwise_singleton _ _⟩, ?_, ⟨?_, ?_⟩, hSA⟩
  · rw [hp.rows_full hrl]
    exact Nat.pow_dvd_pow 2 (Nat.sub_le _ _)
  · intro v hv'
    rw [List.mem_singleton.mp hv']
    exact ⟨hvt.1.of_agree fun i hi => L.mem _ (hv.vt _ (ProverAsm.Runtime.inRange_ofLt hi)), hvt.2⟩
  · intro r hr
    rw [List.mem_singleton.mp hr]
    refine ⟨offS hw0 hnw fun q hq hx => (hwf q hq).1 (stk q hx),
      fun i hi ho => wg _ (wIn i hi) (L.own _ ho), fun l hl i hi hx => ?_⟩
    exact (hwf _ hx).2.2.1 l hl i hi (BarFix.self _)
  · rintro q hq ⟨r, hr, hx⟩
    rw [List.mem_singleton.mp hr] at hx
    exact (L.scr_back hq).elim (hwf q hx).2.2.2.1 (wg q hx)
  · exact offS (by decide) hpn fun q hq => (pf q hq).1
  · rintro q ⟨r, hr, hx⟩ ⟨r', hr', hx'⟩
    rw [List.mem_singleton.mp hr] at hx
    refine (pf q hx).2 ⟨r', ?_, hx'⟩
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact List.mem_append_right _ hr'
    · exact List.mem_append_left _ hr'

/-- **The record after `replicate`.** -/
theorem Call.LateM.fnPost (h : c.LateM it σ ls m.dmem) (hp : Pre c)
    (hS : Sr + 624 ≤ c.S) (hsp : rspOf m = c.fbase) (hdi : reg m .rdi = c.a.w) {msgRows : Nat}
    (hpost : FnPost c.rt Sr σ c.T c.pool c.wp c.cell { c.sc with lines := ls } c.a.numNtts 0 c.a.windowRows
      msgRows [] m m') : ∃ σ' ls', c.LateM it σ' ls' m'.dmem := by
  have L := h.core
  have hla : LiveApart c.σ c.m0.dmem := hp.pre.2.2.1.2.2.1
  obtain ⟨hnw, -, -⟩ := hp.window_facts
  obtain ⟨σ', ls', ⟨⟨rt, live, ready, -, lines, fresh, own, thr⟩, ⟨-, kept⟩, -, -⟩, hnew, hhole, hwk, hsame⟩ := hpost
  have old_ne : ∀ {b : BitVec 64 × Nat}, b ∈ c.σ.live → (∀ i < c.T, b ≠ lineBlock (c.sc.lines i)) → ∀ i < c.T,
      b ≠ lineBlock (ls i) := fun {b} hb hne i hi e => by
    have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
    have hbm := hla.2.2 b hb
    have hq : InRange b.1 b.2 b.1 := by simpa [InRange] using hbm.2.2.2.2.1
    rcases L.lines i hi b.1 (by rw [← e]; exact hq) with hx | hx | ⟨j, hj, hx⟩
    · refine hla.1 b hb 0 hbm.2.2.2.2.1 ?_
      rw [show b.1 + BitVec.ofNat 64 0 = b.1 from BitVec.add_zero _]
      exact hx
    · exact ProverAsm.Runtime.not_none_of_some (BarFix.mapped hbm.1 hq) hx
    · have h0 : 0 < (c.sc.lines j).2 := by
        have hx : (b.1 - (lineBlock (c.sc.lines j)).1).toNat < lineBytes * (c.sc.lines j).2 := hx
        exact Nat.pos_of_ne_zero fun h0 => by rw [h0] at hx; omega
      have hl := ((hPR.1.2.2.2.1 j hj).2.1 h0)
      exact Fragment.not_apart hbm.2.1 (hla.2.2 _ hl).2.1 hq hx (live_apart hla.2.1 b hb _ hl (hne j hj))
  refine ⟨σ', ls', ⟨rt, ready.1.2.2.2.1, fun q hq => ?_, fun i hi q hq => ?_,
    ⟨thr.1.trans L.threads.1, thr.2.trans L.threads.2⟩, fun b hb hne => ?_, fun b hb hnb q hq => ?_,
    fun q hg hm => kept q (fun hx => hg (L.rtMem_gone hx)) (L.kept q hg hm),
    fun p h1 h2 => hhole p h1 (L.hole p h1 h2), fun q hq => ?_, fun hT => ?_⟩, fun hT => (ready.1.2.1 hT).words, ?_⟩
  · rcases own q hq with hx | hx | ⟨b, hb, hx⟩
    · exact L.own q hx
    · exact L.rtMem_gone (.inr (.inl hx))
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
      exact L.lines i (List.mem_range.mp hi) q hx
  · rcases lines i hi q hq with hx | ⟨r, hr, _⟩
    · exact L.rtMem_gone hx
    · exact absurd hr List.not_mem_nil
  · refine live b (L.live b hb hne) (fun hb' => ?_) List.not_mem_nil
    obtain ⟨i, hi, e⟩ := List.mem_map.mp hb'
    exact old_ne hb hne i (List.mem_range.mp hi) e.symm
  · by_cases hl : b ∈ σ.live
    · exact L.fresh b hl hnb q hq
    · rcases fresh b hb hl q hq with hx | ⟨r, hr, _⟩
      · exact L.rtMem_gone hx
      · exact absurd hr List.not_mem_nil
  · refine (hsame q fun hx => hq (L.fnW_late hp hS hsp hx)).trans ?_
    rw [hdi, writeWin_off hnw fun hx => hq (.inl (.inr (.inl hx)))]
    exact L.mem q hq
  · have hw := hwk hT
    rw [L.threads.2] at hw
    exact (L.woken hT).trans hw
  · intro b hb hx
    by_cases hl : b ∈ σ.live
    · rcases h.new b hl hx with hx | ⟨i, hi, e⟩
      · exact absurd hx List.not_mem_nil
      · exact hnew b hb (.inr ⟨i, hi, e⟩)
    · exact hnew b hb (.inl hl)

end

end

#guard_axioms Call.LateM.fnPre
#guard_axioms Call.LateM.fnPost

end ProverX64V3Clmul.Ntt.Transform
