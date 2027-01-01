module

public import ProverX64V3Clmul.Ntt.Transform.TpTls
import ProverX64V3Clmul.Ntt.Transform.Plan2
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# `transform`: the record from directive 820 on

- `Call.LateS`: the bytes that may differ from the entry from 820 on: those after the transpose (`Call.LateW`), and the
  source's whole record, which the code rewrites at 857 to 859.
- `Call.LateM`: the record there. It is `Call.LateRt` for these bytes, with the `Pool`'s words, and with no new live
  block but the workers' lines. The passes before 820 can be either: it does not speak of the plan.
- `Call.LateM.write`: the code's own writes from 820 on (`Call.WS`) keep it. `Call.LateM.ready`: the pool is ready.
- `Call.LateM.usize`: a word of the window's header or of another argument that nobody writes is the entry's.
- `Call.LateM.sharedApart`: what a dispatch reads is apart from what a callee that writes the window writes, in this
  state's terms, for the next contract that dispatches.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-- `deep_start`. -/
abbrev Call.ds (c : Call) : Nat := planDeepStart c.T c.a.N c.a.numNtts c.a.start

section
variable [Kraken.Labels]

/-- **The bytes that may differ from `transform`'s entry** from 820 on. -/
def Call.LateS (c : Call) (it q : BitVec 64) : Prop := c.LateW it q ∨ InRange (reg c.m0 .r8) 32 q

/-- The bytes that the code writes from 820 on: the frame, the source's record, the `IN_TASK` byte. -/
def Call.WS (c : Call) (it q : BitVec 64) : Prop :=
  InRange (rspOf c.m0 - BitVec.ofNat 64 fsz) fsz q ∨ InRange (reg c.m0 .r8) 32 q ∨ InRange it 1 q

/-- **The runtime, the pool and memory from 820 on.** -/
structure Call.LateM (c : Call) (it : BitVec 64) (σ : RtState) (ls : Nat → BitVec 64 × Nat) (d : DataMem) :
    Prop where
  core : c.LateRt (c.LateS it) σ ls d
  words : 2 ≤ c.T → PoolWords c.pool c.wp c.T d
  new : NewLiveIn c.σ σ c.T c.sc.lines ls []

end

end

public section

section
variable [Host] {k : Nat} {c : Call} {Sr : Nat} {it : BitVec 64} {σ : RtState} {ls : Nat → BitVec 64 × Nat}
  {d d' : DataMem} {m : MachineData}

/-- `deep_start` is between `start` and `log_d`, and not `0`. -/
theorem Pre.ds_pos (hp : Pre c) : 0 < c.ds ∧ c.ds ≤ c.a.N := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, h1, h2, -⟩ := hp.pre
  have hle : c.a.start ≤ c.ds := by unfold Call.ds planDeepStart; exact Nat.le_max_right _ _
  exact ⟨by omega, planDeepStart_le h2⟩

omit [Host] in
/-- The record for more bytes. -/
theorem Call.LateRt.mono [Kraken.Labels] {W W' : BitVec 64 → Prop} (h : c.LateRt W σ ls d) (hw : ∀ q, W q → W' q) :
    c.LateRt W' σ ls d :=
  { h with mem := fun q hq => h.mem q fun hx => hq (hw q hx) }

/-- **The record after the transpose** is the record from 820 on. -/
theorem Call.Late.toM (h : c.Late it σ ls d) : c.LateM it σ ls d :=
  ⟨h.core.toLateRt.mono fun _ => Or.inl, h.words, h.new⟩

/-! ## The entry's bytes -/

/-- **The precondition's regions**: the arguments' `rs`, with the source and the window's header at their registers,
and the tables `ts`. -/
theorem Pre.argRegions (hp : Pre c) : ∃ rs ts, (c.a.win, windowBytes) ∈ rs ∧
    (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) ∈ rs ∧ (reg c.m0 .r8, 32) ∈ rs ∧ reg c.m0 .rdx = c.a.win ∧
    WindowAt c.m0.dmem c.a.win c.a.w (c.a.windowRows * c.a.numNtts) c.a.numNtts c.a.firstRow ∧
    RegionsRo c.σ c.m0 c.S rs ts ∧ ScratchPre c.T c.sc (rs ++ ts) ∧
    SharedApart c.σ c.S c.pool c.wp c.T c.cell c.sc (rs ++ ts) c.m0 ts := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, hrdx, hwin, -, -, -, -, -, -, -, hr8, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, hSP, -, -, hSA, -⟩ := hp.pre
  exact ⟨_, _, by simp [TransformArgs.regions], by simp [TransformArgs.regions],
    by simp [TransformArgs.regions, hr8], hrdx, hwin, hR, hSP, hSA⟩

/-- What the pool's threads may write is of the pool's bytes at the entry. -/
theorem Pre.late_bytes (hp : Pre c) (hT : 2 ≤ c.T) {q : BitVec 64}
    (hq : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q) :
    ¬ (InRange c.pool poolBytes q ∨ LateFree c.σ c.wp c.T c.sc.tbs q) := by
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  have hnw : c.wp.toNat + 24 * c.T ≤ 2 ^ 64 := (ProverX64V3Clmul.Runtime.PoolAt.array (hPR.1.2.1 hT).pool).2
  rintro (hx | (hx | ⟨i, h0, hi, hx⟩) | ⟨i, h0, hi, hx⟩)
  · exact hq (.inl (.inl ⟨hT, .inl hx⟩))
  · exact hq (.inr (.inr ⟨hT, hx⟩))
  · exact hq (.inr (.inl ⟨i, hi, .inr hx⟩))
  · refine hq (.inl (.inl ⟨hT, .inr (.inl ?_)⟩))
    have hx : InRange (c.wp + BitVec.ofNat 64 (24 * i)) 24 q := hx
    rw [po_in (by decide) (by omega)] at hx
    show InRange c.wp (24 * c.T) q
    rw [NativeRustcX64.Sym.inRange_iff hnw]
    omega

/-- **A byte off all that may differ** from the entry. -/
theorem Pre.far_lateS (hp : Pre c) {q : BitVec 64} (h1 : ¬ scratchRet c.m0 c.S q) (h2 : ¬ c.RtGone q)
    (h3 : ¬ InRegions (c.sc.regions c.T) q) (h4 : ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q)
    (h5 : ¬ InRange (reg c.m0 .r8) 32 q) (h6 : q ≠ it)
    (h7 : 2 ≤ c.T → ¬ (InRange c.pool poolBytes q ∨ LateFree c.σ c.wp c.T c.sc.tbs q)) : ¬ c.LateS it q := by
  rintro (((hx | hx | hx) | hx | hx | hx | hx | ⟨hT, hx⟩) | hx)
  · exact h1 (hp.fr_stk (Nat.lt_of_lt_of_le hx (by decide)))
  · exact h5 (Nat.lt_of_lt_of_le hx (by decide))
  · exact h6 (eq_one hx)
  · exact h4 hx
  · exact h1 hx
  · exact h2 hx
  · exact h3 hx
  · exact h7 hT hx
  · exact h5 hx

/-- **The bytes that a ready pool fixes** are the entry's from 820 on. -/
theorem Pre.fixed_offS (hp : Pre c) (hsh : c.OffShared it) (hin : c.InlShared it) {q : BitVec 64}
    (hq : PoolFixed c.T c.wp c.cell q) : ¬ c.LateS it q := by
  rintro (hx | hx)
  · exact hp.fixed_off hsh hin hq hx
  · exact (hp.pool_off (.inl (fixed_reads (c := c) hq))).2.2.2.2 hx

/-- **The code's own writes from 820 on** are off the runtime, the scratches, the pool and the window. -/
theorem Pre.ws_quiet (hp : Pre c) (hit : c.ItOk it) (hin : c.InlShared it) (hs : c.PubShared it)
    (hc : c.CallerOff it) (hcp : c.CallerPool it) {q : BitVec 64} (hq : c.WS it q) :
    (¬ c.RtGone q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q ∧
      (2 ≤ c.T → ¬ InRange c.wp (workerBytes * c.T) q) ∧ c.LateS it q) ∧
      ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q ∧
      ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q := by
  have old : c.WD it q → _ := fun h =>
    have ⟨h1, h2⟩ := hp.wd_quiet hit hin hs hc hcp h
    (⟨⟨h1.gone, h1.got, h1.scr, h1.array, .inl h1.late⟩, h2, h1.window⟩ :
      (¬ c.RtGone q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q ∧
        (2 ≤ c.T → ¬ InRange c.wp (workerBytes * c.T) q) ∧ c.LateS it q) ∧
        ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q ∧
        ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q)
  rcases hq with hq | hq | hq
  · exact old (.inl hq)
  · obtain ⟨_, _, -, -, hr, -, -, hR, -, -⟩ := hp.argRegions
    obtain ⟨-, ho, hg⟩ := region_off hp hR (List.mem_append_left _ hr) hq
    obtain ⟨f1, f2, f3⟩ := hp.regs_free hit hin hs hc (.inl ⟨(reg c.m0 .r8, 32), by simp [Call.regs], hq⟩)
    have hP : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q := fun hP => (hp.pool_off hP).2.2.2.2 hq
    exact ⟨⟨not_gone ho f3 f2, hg, f2, fun hT hx => hP (.inl (.inl ⟨hT, .inr (.inl hx)⟩)), .inr hq⟩, hP, f1⟩
  · exact old (.inr (.inr hq))

/-- **The window's header** is the entry's from 820 on. -/
theorem Pre.header_off (hp : Pre c) (hit : c.ItOk it) (hin : c.InlShared it) (hs : c.PubShared it)
    (hc : c.CallerOff it) {q : BitVec 64} (hq : InRange c.a.win windowBytes q) (hr : InRange (reg c.m0 .rdx) 33 q) :
    ¬ c.LateS it q := by
  obtain ⟨_, _, hw, -, hsrc, -, -, hR, -, hSA⟩ := hp.argRegions
  obtain ⟨h1, ho, -⟩ := region_off hp hR (List.mem_append_left _ hw) hq
  have hreg : InRegions c.regs q := ⟨(reg c.m0 .rdx, 33), by simp [Call.regs], hr⟩
  obtain ⟨f1, f2, f3⟩ := hp.regs_free hit hin hs hc (.inl hreg)
  have hP : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q := fun hP =>
    (hSA.2.2.2.1 q hP).2.2.2 ⟨_, List.mem_append_right _ (List.mem_append_left _ hw), hq⟩
  obtain ⟨hall, hpw⟩ := hp.entry_facts
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hpw hall
  exact hp.far_lateS h1 (not_gone ho f3 f2) f2 f1
    (fun hx => ProverX64V3Clmul.Runtime.not_inRange_of_apart hpw.2.1.2.1 hall.2.1.1 hall.2.2.2.1.1 hx hr)
    (fun e => hit.1 (e ▸ hreg)) fun hT => hp.late_bytes hT hP

/-! ## The record -/

/-- **The pool is ready for the next dispatch.** -/
theorem Call.LateM.ready (h : c.LateM it σ ls d) (hp : Pre c) (hsh : c.OffShared it) (hin : c.InlShared it) :
    PoolReady σ c.T c.pool c.wp c.cell { c.sc with lines := ls } d :=
  h.core.ready hp h.words fun _ hq => hp.fixed_offS hsh hin hq

/-- **The record across the code's own writes** from 820 on. -/
theorem Call.LateM.write (h : c.LateM it σ ls d) (hp : Pre c) (hit : c.ItOk it) (hin : c.InlShared it)
    (hs : c.PubShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) (hk : Kept d d')
    (hw : SameOutside d d' (c.WS it)) : c.LateM it σ ls d' :=
  ⟨h.core.write hk hw (fun _ hq => (hp.ws_quiet hit hin hs hc hcp hq).1)
    fun _ hq => c.not_idMem (hp.ws_quiet hit hin hs hc hcp hq).2.1, fun hT =>
    (h.words hT).keep fun q hq => hw q fun hx =>
      (hp.ws_quiet hit hin hs hc hcp hx).2.1 (.inl (.inl ⟨hT, .inl hq⟩)), h.new⟩

omit [Host] in
/-- A number of the entry at bytes that keep. -/
theorem Call.LateRt.usize [Kraken.Labels] {W : BitVec 64 → Prop} (h : c.LateRt W σ ls d) {a : BitVec 64} {v : Nat}
    (hu : UsizeAt c.m0.dmem a v) (ha : ∀ i < 8, ¬ W (a + BitVec.ofNat 64 i)) : UsizeAt d a v :=
  ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi => h.mem _ (ha i hi)

omit [Host] in
/-- **A byte of the workers' scratches now** is one of the entry's, or one that the runtime could hand out. -/
theorem Call.LateRt.scr_back [Kraken.Labels] {W : BitVec 64 → Prop} (h : c.LateRt W σ ls d) {q : BitVec 64}
    (hq : InRegions (({ c.sc with lines := ls } : Scratches).regions c.T) q) :
    InRegions (c.sc.regions c.T) q ∨ c.RtGone q := by
  obtain ⟨r, hr, hx⟩ := hq
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  have hi := List.mem_range.mp hi
  rcases List.mem_cons.mp hr with rfl | hr
  · exact .inl (cell_region hi hx)
  · rw [List.mem_singleton.mp hr] at hx
    exact .inr (h.lines i hi q hx)

/-- **The pool's bytes now** are the entry's pool's bytes, data memory there. -/
theorem Call.LateM.bytes_back (h : c.LateM it σ ls d) (hp : Pre c) (hsh : c.OffShared it) (hin : c.InlShared it)
    {q : BitVec 64} (hq : PoolBytes σ c.T c.pool c.wp c.cell c.sc.tbs d q) :
    PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q ∧ (c.m0.dmem.get? q).isSome := by
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  obtain ⟨_, _, -, -, -, -, -, -, -, hSA⟩ := hp.argRegions
  have L := h.core
  have arr0 : 2 ≤ c.T → ∀ q, InRange c.wp workerBytes q → d.get? q = c.m0.dmem.get? q := fun hT q hq =>
    L.mem q (hp.fixed_offS hsh hin (.inr (.inr ⟨hT, hq⟩)))
  have start : 2 ≤ c.T → StartMem c.σ c.T c.sc.tbs q →
      PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q ∧ (c.m0.dmem.get? q).isSome := fun hT hq =>
    ⟨.inr (.inr ⟨hT, hq⟩), (hSA.2.2.2.2.2 hT).1 q (.inl hq)⟩
  rcases hq with (hq | hq) | ⟨i, hi, ⟨hT, h0, hw, hq⟩ | hq⟩ | ⟨hT, hq⟩
  · rcases PoolMem.back L.woken arr0 hq with hq' | ⟨i, h0, hi, hq'⟩
    · exact ⟨.inl (.inl hq'), hp.reads_some (.inl hq')⟩
    · exact start hq.1 (.inl ⟨i, h0, hi, .inl hq'⟩)
  · exact ⟨.inl (.inr hq), hp.reads_some (.inr hq)⟩
  · refine start hT (.inl ⟨i, h0, hi, .inl ?_⟩)
    rcases (L.woken hT).started (arr0 hT) hi hw with ⟨w0, e⟩ | ⟨-, e⟩
    · rwa [e, ((hPR.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).2.2.1 w0] at hq
    · rwa [e] at hq
  · exact ⟨.inr (.inl ⟨i, hi, .inr hq⟩), ((hPR.1.2.2.2.1 i hi).2.2.2.2.2.1 q (.inl hq)).1⟩
  · refine start hT ?_
    unfold StartMem at hq ⊢
    rwa [L.threads.2] at hq

/-- **What the next dispatch reads** is apart from a callee's stack and from the window (`SharedApart`), in this state's
terms. -/
theorem Call.LateM.sharedApart (h : c.LateM it σ ls m.dmem) (hp : Pre c) (hsh : c.OffShared it) (hin : c.InlShared it)
    (hs : c.PubShared it) (hS : Sr + 624 ≤ c.S) (hsp : rspOf m = c.fbase) :
    SharedApart σ Sr c.pool c.wp c.T c.cell { c.sc with lines := ls }
      [(c.a.w, 8 * (c.a.windowRows * c.a.numNtts))] m [] := by
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  obtain ⟨rs, ts, -, hwr, hsrc, -, -, hR, -, h1, h2, h3, h4, h5, h6⟩ := hp.argRegions
  have nw := fun {q} hx => hR.not_ro hwr (q := q) hx
  have ns := fun {q} hx => hR.not_ro hsrc (q := q) hx
  replace hwr := List.mem_append_left ts hwr
  replace hsrc := List.mem_append_left ts hsrc
  have L := h.core
  have arr0 : 2 ≤ c.T → ∀ q, InRange c.wp workerBytes q → m.dmem.get? q = c.m0.dmem.get? q := fun hT q hq =>
    L.mem q (hp.fixed_offS hsh hin (.inr (.inr ⟨hT, hq⟩)))
  -- a byte with the entry's facts, in this state's terms
  have off : ∀ {q : BitVec 64}, ¬ scratchRet c.m0 c.S q → ¬ c.σ.own q → ¬ InRegions (c.sc.regions c.T) q →
      (c.m0.dmem.get? q).isSome → ¬ scratchRet m Sr q ∧ ¬ σ.own q ∧
        ¬ InRegions (({ c.sc with lines := ls } : Scratches).regions c.T) q := fun a1 a2 a3 hm =>
    have hg := not_gone a2 hm a3
    ⟨fun hx => a1 (hp.callee_stk hS hsp hx).1, fun ho => hg (L.own _ ho),
      fun hx => (L.scr_back hx).elim a3 hg⟩
  have cells : ∀ {q : BitVec 64}, ¬ InRegions (c.sc.regions c.T ++ (rs ++ ts)) q → ¬ InRegions (c.sc.regions c.T) q :=
    fun hn ⟨r, hr, hx⟩ => hn ⟨r, List.mem_append_left _ hr, hx⟩
  refine ⟨fun q hq => ?_, h2, h3, fun q hq => ?_, fun hT q hq => ?_, ?_⟩
  · rcases PoolMem.back L.woken arr0 hq with hq' | ⟨i, h0, hi, hq'⟩
    · exact h1 q hq'
    · obtain ⟨-, -, l3, l4⟩ := hPR.2.2.1 hq.1 q (.inl (.inl ⟨i, h0, hi, .inl hq'⟩))
      rintro (hx | hx | hx | hx)
      · exact l3 (.inl hx)
      · exact l3 (.inr (.inl hx))
      · exact l3 (.inr (.inr hx))
      · exact l4 hx
  · obtain ⟨hb, hm⟩ := h.bytes_back hp hsh hin hq
    obtain ⟨a1, a2, a3, a4⟩ := h4 q hb
    obtain ⟨b1, b2, b3⟩ := off a1 a2 (cells a4) hm
    refine ⟨b1, b2, a3, fun ⟨r, hr, hx⟩ => ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact b3 ⟨r, hr, hx⟩
    · rw [List.mem_singleton.mp hr] at hx
      exact a4 ⟨_, List.mem_append_right _ hwr, hx⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h5 hT q hq
    obtain ⟨b1, b2, b3⟩ := off a1 a2 a4 ((h6 hT).1 q (.inr hq))
    refine ⟨b1, b2, a3, b3, fun r hr hx => ?_⟩
    rw [List.mem_singleton.mp hr] at hx
    exact absurd (a5 _ hwr hx) (nw hx)
  · have h6' : StartReady c.σ c.T c.sc.tbs m.dmem := StartReady.of_agree h6
      (fun hT q hq hm => L.kept q
        (have ⟨_, a2, _, a4⟩ := h4 q (.inr (.inr ⟨hT, hq⟩)); not_gone a2 hm (cells a4)) hm)
      fun hT q hq => by
        obtain ⟨a1, a2, -, a4, a5⟩ := h5 hT q hq
        obtain ⟨p1, p2⟩ := (hPR.2.2.2.1 hT).2.2 q hq
        refine L.mem q (hp.far_lateS a1 (not_gone a2 ((h6 hT).1 q (.inr hq)) a4) a4
          (fun hx => absurd (a5 _ hwr hx) (nw hx)) (fun hx => absurd (a5 _ hsrc hx) (ns hx))
          (fun e => hs.itRo hT (e ▸ hq)) fun _ hx => ?_)
        rcases hx with hx | hx | ⟨i, -, hi, hx⟩
        · exact p1 ⟨hT, .inl hx⟩
        · exact p2 hx
        · have hnw : c.wp.toNat + 24 * c.T ≤ 2 ^ 64 :=
            (ProverX64V3Clmul.Runtime.PoolAt.array (hPR.1.2.1 hT).pool).2
          have hx : InRange (c.wp + BitVec.ofNat 64 (24 * i)) 24 q := hx
          rw [po_in (by decide) (by omega)] at hx
          refine p1 ⟨hT, .inr (.inl ?_)⟩
          show InRange c.wp (24 * c.T) q
          rw [NativeRustcX64.Sym.inRange_iff hnw]
          omega
    show StartReady σ c.T c.sc.tbs m.dmem
    unfold StartReady StartApart StartMem at h6' ⊢
    rwa [L.threads.2]

end

end

#guard_axioms Pre.header_off
#guard_axioms Call.LateM.write
#guard_axioms Call.LateM.ready
#guard_axioms Call.LateM.sharedApart

end ProverX64V3Clmul.Ntt.Transform
