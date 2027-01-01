module

public import ProverX64V3Clmul.Ntt.Transform.WpSite
import ProverAsm.Heavy

/-!
# `transform`: the job of a pass whose source is in the window is a site of the closure

`DrainEntry.srcSite` proves `GatheredRun.SrcSite` of `Call.wjob` at `drain`'s entry on the pool's path: the environment,
the tables and the jump table in place, the window as at the dispatch, and each byte that a claim uses off what the
pool, the runtime and the other workers use. It is `DrainEntry.gsite` for the record between two passes.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.GatheredRun

set_option Elab.async false

public section

section
variable [Host] {k : Nat} {c : Call} {S s : Nat} {inP : Bool} {it ev tb : BitVec 64} {σ : RtState} {stream : Bool}
  {ls : Nat → BitVec 64 × Nat} {m0 m : MachineData} {o : MachineState}

omit [Host] in
/-- The regions that the job's claims read. -/
theorem wjob_reads [Kraken.Labels] : (c.wjob s inP ev tb stream).reads = [(c.fr 216, 32), (c.fr 328, 193),
    (c.a.win, windowBytes), (c.fr 88, 8), (addrOf srcTable, 16), (addrOf scratchTlsIndexLabel, 16)] ++
      (nttRegions (reg c.m0 .rsi) ev tb c.a.N ++ tableRegions transformTables) := by
  cases inP <;> rfl

/-- **A shared byte of the job**: one of the frame, one of the inputs off the window, one of the jump table, or one of
the `tls_index`. -/
theorem wreads_cases (hp : Pre c) (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N) {q : BitVec 64}
    (hq : InRegions (c.wjob s inP ev tb stream).reads q) :
    (InRange c.fbase 632 q ∧ c.fbase.toNat + 88 ≤ q.toNat) ∨ (InRegions (c.inRs ev tb) q ∧
      ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) ∨ TagByte q ∨ TlsByte q := by
  rw [wjob_reads] at hq
  obtain ⟨r, hr, hq⟩ := hq
  rcases List.mem_append.mp hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (fr_slot hp.fr_nw ⟨by decide, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ hq)
    · exact .inl (fr_slot hp.fr_nw ⟨by decide, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ hq)
    · exact .inr (.inl ⟨⟨_, List.mem_append_left _ List.mem_cons_self, hq⟩,
        fun hw => hp.window_apart hN hw (.inl rfl) hq⟩)
    · exact .inl (fr_slot hp.fr_nw ⟨by decide, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr hq))
  · exact .inr (.inl ⟨⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr), hq⟩,
      fun hw => hp.window_apart hN hw (.inr (List.mem_cons_of_mem _ hr)) hq⟩)

/-- **Each byte that a claim uses, but the GOT slots, is free.** -/
theorem DrainEntry.wfree (E : DrainEntry (winSite s) c it k S ls σ m0.dmem o m) (h : PoolSite (winSite s) c it ls σ m0)
    (hp : Pre c) (hs : c.PubShared it) (hin : c.InlShared it) (ht : c.ScratchTls it) (hps : c.PassShared it)
    (hS : S + drainFrame + 624 ≤ c.S) (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N) {q : BitVec 64}
    (hq : InRegions (c.wjob s inP ev tb stream).reads q ∨ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) :
    c.Free S ls σ m0.dmem m q := by
  have inp : InRegions (c.inRs ev tb) q → c.Free S ls σ m0.dmem m q := fun hq => by
    obtain ⟨ev', tb', hN', -, -, hI⟩ := hp.inputs hin
    obtain ⟨rfl, rfl⟩ := ntt_unique hN hN'
    obtain ⟨h1, h2, h3, h4, -, -, h7⟩ := hI q hq
    exact E.free_of h (winSite_ok s) hp hs hS h1 h2 h3 h4 (hp.input_pool hN hq).1 h7
  rcases hq with hq | hq
  · rcases wreads_cases hp hN hq with ⟨hq, h88⟩ | ⟨hq, -⟩ | hq | hq
    · exact E.free_frame h hp hs hS hq (by omega) (pass_inWr hp.fr_nw h88)
    · exact inp hq
    · exact E.free_of h (winSite_ok s) hp hs hS (hps.stack q hq) (hps.own q hq) (hps.got q hq) (hps.scr q hq)
        (hps.pool q hq) (tag_mapped hps.table hq)
    · exact E.free_of h (winSite_ok s) hp hs hS (ht.stack q hq) (ht.own q hq) (ht.got q hq) (ht.scr q hq) (ht.pool q hq)
        (BarFix.mapped ht.index.1 hq)
  · exact inp ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
      List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩

/-- **The window is apart from what the claims read.** -/
theorem Call.wwindow (hp : Pre c) (hin : c.InlShared it) (ht : c.ScratchTls it) (hps : c.PassShared it)
    (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N) {q : BitVec 64}
    (hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) : ¬ (c.wjob s inP ev tb stream).R q := by
  obtain ⟨ev', tb', hN', -, -, hI⟩ := hp.inputs hin
  obtain ⟨rfl, rfl⟩ := ntt_unique hN hN'
  obtain ⟨h1, -, h3, -⟩ := hI q ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
    List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩
  rintro (hx | ⟨l, hl, hx⟩)
  · rcases wreads_cases hp hN hx with ⟨hx, -⟩ | ⟨-, hx⟩ | hx | hx
    · exact h1 (hp.fr_stk hx)
    · exact hx hq
    · exact hps.window q hx hq
    · exact ht.window q hx hq
  · refine h3 l ?_ (q - gotAddr l).toNat hx ?_
    · simp only [GJob.gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp [runtimeSyms]
    · rw [BarFix.at_off]
      exact BarFix.self q

/-- The dispatch in the machine's terms, from `drain`'s entry `m`, the workers' lines `ls`. -/
abbrev Call.wdisp [Kraken.Labels] (c : Call) (s S : Nat) (σ : RtState) (ls : Nat → BitVec 64 × Nat) (m : MachineData)
    (slot : BitVec 64 → Prop) (stop : MachineState → Prop) (stk : Nat → BitVec 64) (mem : DataMem) : Disp :=
  dispOf c.rt S c.T c.sc.tbs c.sc.off (c.winJob s) c.cell σ ls 0 m slot (fun _ => False) stop stk mem

/-- The bytes that the job's claims use, but the GOT slots, as `JobOk`. -/
theorem DrainEntry.wjobOk (E : DrainEntry (winSite s) c it k S ls σ m0.dmem o m)
    (h : PoolSite (winSite s) c it ls σ m0) (hp : Pre c) (hs : c.PubShared it) (hin : c.InlShared it)
    (ht : c.ScratchTls it) (hps : c.PassShared it) (hS : S + drainFrame + 624 ≤ c.S)
    (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N) {slot : BitVec 64 → Prop} {stop : MachineState → Prop}
    {stk : Nat → BitVec 64} {mem : DataMem} :
    JobOk (c.wdisp s S σ ls m slot stop stk mem) (fun q => InRegions (c.wjob s inP ev tb stream).reads q ∨
      InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) (fun _ _ => False) (fun _ _ => False) := by
  have EO := hp.entryOk h.two hs
  have L := E.mem.since h (winSite_ok s) hp hs
  refine ⟨fun q hq => (E.wfree h hp hs hin ht hps hS hN hq).mapped, fun q hq => ?_, fun _ _ _ hq => hq.elim,
    fun _ _ _ hq => hq.elim⟩
  have f := E.wfree h hp hs hin ht hps hS hN hq
  obtain ⟨hbar, hid⟩ := free_byte (job := c.winJob s) (S' := S) (c0 := 0) (stk := stk) (mem := mem) (slot := slot)
    (priv := fun _ => False) (stop := stop) (md := m) h.two EO L E.rdi f.pool f.off.2.1 id
  exact ⟨f.stack, hid, hbar, f.off⟩

/-- **What a claim uses is its own** at each legal place of the claims' stacks. -/
theorem DrainEntry.wbytes (E : DrainEntry (winSite s) c it k S ls σ m0.dmem o m)
    (h : PoolSite (winSite s) c it ls σ m0) (hp : Pre c) (hs : c.PubShared it) (hin : c.InlShared it)
    (ht : c.ScratchTls it) (hps : c.PassShared it) (hS : S + drainFrame + 624 ≤ c.S)
    (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N) {slot : BitVec 64 → Prop} {stop : MachineState → Prop}
    {stk : Nat → BitVec 64} {mem : DataMem} {D : Disp} (hD : D = c.wdisp s S σ ls m slot stop stk mem)
    (EA : EntryAt D) (hB : BarFix D) (P : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) {q : BitVec 64}
    (hq : (c.wjob s inP ev tb stream).R q ∨ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) :
    ¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧
      ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q := by
  have hJ : JobOk D (fun q => InRegions (c.wjob s inP ev tb stream).reads q ∨
      InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) (fun _ _ => False) (fun _ _ => False) := by
    rw [hD]
    exact E.wjobOk h hp hs hin ht hps hS hN
  have reg : InRegions (c.wjob s inP ev tb stream).reads q ∨ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
      ¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧
        ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q := fun hq =>
    have hj := hJ.job EA P hq
    have ho := hJ.off q hq
    ⟨hj.1, hj.2.2.1, hj.2.2.2, ho.2.2.1, fun w hw hx => ho.2.2.2.2.2 w hw (.inl hx)⟩
  rcases hq with (hq | ⟨l, hl, hq⟩) | hq
  · exact reg (.inl hq)
  · -- a GOT slot
    have hsym : l ∈ runtimeSyms ∧ l ≠ "__tls_get_addr" := by
      simp only [GJob.gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [runtimeSyms], by decide⟩
    have hng : ¬ GotApart q 1 := fun ha => ha l hsym.1 (q - gotAddr l).toNat hq (by
      rw [BarFix.at_off]
      exact BarFix.self q)
    obtain ⟨h1, h2, h3⟩ := EA.fix q (.inr (.inr (.inr (.inr (.inr (.inl hng))))))
    have hm : (D.m.dmem.get? q).isSome := by
      rw [hD]
      exact BarFix.mapped (E.rtAt.2.2.1 l hsym.1).1.1 hq
    exact ⟨fun hx => hng ((EA.ok P).loc q hx).1.2.1, P.mapped hm, fun hr => h2 (P.rtMem hr),
      hB.got l hsym.1 hsym.2 q hq, h3⟩
  · exact reg (.inr hq)

/-- **No claim writes a byte that the pool's code reads.** -/
theorem DrainEntry.wfixed (E : DrainEntry (winSite s) c it k S ls σ m0.dmem o m)
    (h : PoolSite (winSite s) c it ls σ m0) (hp : Pre c) (hs : c.PubShared it) (hin : c.InlShared it)
    (ht : c.ScratchTls it) (hps : c.PassShared it) (hS : S + drainFrame + 624 ≤ c.S)
    (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N) {slot : BitVec 64 → Prop} (hslot : ∀ q, ¬ slot q)
    {stop : MachineState → Prop} {stk : Nat → BitVec 64} {mem : DataMem} {q : BitVec 64}
    (hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) :
    ¬ Disp.Fixed (c.wdisp s S σ ls m slot stop stk mem) q := by
  have f := E.wfree (inP := true) (stream := false) h hp hs hin ht hps hS hN (.inr hq)
  have hq' : InRegions (c.inRs ev tb) q := ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
    List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩
  refine free_write (rt := c.rt) (S' := S) (σ0 := c.σ) (σ := σ) (sc := c.sc) (md := m) (m := c.m0) (job := c.winJob s)
    (lines := ls) (c0 := 0) (stk := stk) (mem := mem) (priv := fun _ => False) (stop := stop) f.pool f.off.2.1
    (ht.windowVt q hq) (fun hr => ?_) (hslot q) ((hp.input_pool hN hq').2 h.two hq)
  obtain ⟨ev', tb', hN', -, -, hI'⟩ := hp.inputs hin
  obtain ⟨rfl, rfl⟩ := ntt_unique hN hN'
  rw [show rspOf m = c.fbase from E.rsp] at hr
  exact (hI' q hq').1 (hp.fr_stk (Nat.lt_of_lt_of_le hr (by decide)))

/-- **What a claim reads is as at the site's first directive.** -/
theorem DrainEntry.wuse (E : DrainEntry (winSite s) c it k S ls σ m0.dmem o m) (h : PoolSite (winSite s) c it ls σ m0)
    (hp : Pre c) (hs : c.PubShared it) (hin : c.InlShared it) (ht : c.ScratchTls it) (hps : c.PassShared it)
    (hS : S + drainFrame + 624 ≤ c.S) (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N) {slot : BitVec 64 → Prop}
    {stop : MachineState → Prop} {stk : Nat → BitVec 64} {mem : DataMem} {D : Disp}
    (hD : D = c.wdisp s S σ ls m slot stop stk mem) (EA : EntryAt D)
    (P : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) {q : BitVec 64}
    (hq : InRegions (c.wjob s inP ev tb stream).reads q ∨ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) :
    D.mem.get? q = D.m.dmem.get? q ∧ D.m.dmem.get? q = m0.dmem.get? q := by
  have hJ : JobOk D (fun q => InRegions (c.wjob s inP ev tb stream).reads q ∨
      InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) (fun _ _ => False) (fun _ _ => False) := by
    rw [hD]
    exact E.wjobOk h hp hs hin ht hps hS hN
  refine ⟨(hJ.job EA P hq).2.1, ?_⟩
  rw [hD]
  exact (E.wfree h hp hs hin ht hps hS hN hq).same

/-- **The job is a site of `GatheredPass::run`** at `drain`'s entry, between two passes. -/
theorem DrainEntry.wsite (E : DrainEntry (winSite s) c it k S ls σ m0.dmem o m) (h : PoolSite (winSite s) c it ls σ m0)
    (hp : Pre c) (hl : c.LayerOk s) (hs : c.PubShared it) (hin : c.InlShared it) (ht : c.ScratchTls it)
    (hps : c.PassShared it) (htl : ∀ q, TlsByte q → m0.dmem.get? q = c.m0.dmem.get? q)
    (hS : S + drainFrame + 624 ≤ c.S) (hroom : c.rt.budget + 568 ≤ S)
    (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N) (hI : (c.wjob s inP ev tb stream).Inv m0.dmem)
    {slot : BitVec 64 → Prop} (hslot : ∀ q, ¬ slot q) {stop : MachineState → Prop} {stk : Nat → BitVec 64}
    {mem : DataMem} {D : Disp} (hD : D = c.wdisp s S σ ls m slot stop stk mem) (EA : EntryAt D) (hB : BarFix D)
    (P : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) : Site D (c.wjob s inP ev tb stream) := by
  have hB2 : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  have hnw : ∀ {o n : Nat}, o + n ≤ 632 → 0 < n → NoWrap (c.fr o) n := fun {o n} hon hn => by
    unfold NoWrap
    show (c.fbase + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64
    rw [po_add (by omega)]
    omega
  have use : ∀ q, InRegions (c.wjob s inP ev tb stream).reads q ∨ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
      D.mem.get? q = m0.dmem.get? q := fun q hq =>
    have hu := E.wuse h hp hs hin ht hps hS hN hD EA P hq
    hu.1.trans hu.2
  have tls : ∀ q, TlsByte q → D.mem.get? q = c.m0.dmem.get? q := fun q hq =>
    (use q (.inl ⟨(addrOf scratchTlsIndexLabel, 16), GJob.tls_reads _, hq⟩)).trans (htl q hq)
  refine ⟨EA.ok P, by rw [hD]; exact runEntry_eq, by rw [hD]; rfl, hI.agree (fun q hq => use q (.inl hq)) fun i hi =>
      (E.wbytes (inP := inP) (stream := stream) h hp hs hin ht hps hS hN hD EA hB P
        (.inr (ProverAsm.Runtime.inRange_ofLt hi))).2.1,
    hnw (o := 216) (n := 32) (by decide) (by decide), hnw (o := 328) (n := 193) (by decide) (by decide),
    fun q hq => E.wbytes h hp hs hin ht hps hS hN hD EA hB P hq, ⟨fun i hi => ?_, ht.index.2.1,
      ht.index.2.2.of_agree fun i hi => ?_⟩, by rw [hD]; exact ht.dtp, hl.gp_ok hp, ?_,
    fun q hq => ⟨Call.wwindow hp hin ht hps hN hq, ?_⟩, ht.cxa, by rw [hD]; exact hroom⟩
  · rw [tls _ (ProverAsm.Runtime.inRange_ofLt hi)]
    exact ht.index.1 i hi
  · exact tls _ (LocalJob.inRange_add (k := 8) (n := 16) (by omega) (show 16 ≤ 2 ^ 32 by decide))
  · exact Nat.le_trans (Nat.le_add_left _ _) (hI.1.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · rw [hD]
    exact E.wfixed h hp hs hin ht hps hS hN hslot hq

/-- **What the closure's proof needs of its site**, for a pass whose source is in the window. -/
theorem DrainEntry.srcSite (E : DrainEntry (winSite s) c it k S ls σ m0.dmem o m)
    (h : PoolSite (winSite s) c it ls σ m0) (hp : Pre c) (hl : c.LayerOk s) (hs : c.PubShared it) (hin : c.InlShared it)
    (ht : c.ScratchTls it) (hps : c.PassShared it) (htl : ∀ q, TlsByte q → m0.dmem.get? q = c.m0.dmem.get? q)
    (hS : S + drainFrame + 624 ≤ c.S) {N0 : Nat} (hroom : c.rt.budget + 640 ≤ S) (hN0 : c.rt.budget + N0 + 560 ≤ S)
    (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N)
    (hal : stream = true → c.a.w.toNat % 64 = 0 ∧ c.a.numNtts % 8 = 0)
    (hI : (c.wjob s inP ev tb stream).Inv m0.dmem) {slot : BitVec 64 → Prop} (hslot : ∀ q, ¬ slot q)
    {stk : Nat → BitVec 64} {mem : DataMem} {D : Disp}
    (hD : D = c.wdisp s S σ ls m slot AtStop stk mem) (EA : EntryAt D) (hB : BarFix D)
    (P : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) : SrcSite D (c.wjob s inP ev tb stream) N0 := by
  have hSi := E.wsite h hp hl hs hin ht hps htl hS (by omega) hN hI hslot hD EA hB P
  obtain ⟨-, -, -, -, -, -, -, -, htab, -, _, _, -, -, -, -, hst1, hsN, h63, hrows, -, hdom, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, hR, -⟩ := hp.pre
  have hB2 : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  have hheld : 0 < c.a.windowRows := by
    rcases hrows with e | ⟨e, -⟩ <;> rw [e] <;> exact Nat.two_pow_pos _
  have hg : (c.wjob s inP ev tb stream).gp.g ≤ 18 := Nat.le_trans (Nat.min_le_right _ _)
    (Nat.le_of_lt_succ (ProverAsm.Commit.X64.Keep.planFit_lt (by decide)))
  refine ⟨hSi, ⟨by rw [hD]; exact hroom, by rw [hD]; exact E.cells, hg,
      GJob.need_window SrcKind.Win.ne (hl.gp_ok hp) hheld hSi.winNw⟩,
    ⟨hp.num_pos, fun e => (hal e).2, fun e => (hal e).1⟩, hheld, h63, Nat.lt_of_lt_of_le hst1 hsN, hdom,
    (hR.entry (r := (c.a.win, windowBytes)) (by simp [TransformArgs.regions])).1.1, ?_,
    (hR.entry (r := (reg c.m0 .rsi, nttBytes)) (by simp [TransformArgs.regions, nttRegions])).1.1,
    fun t ht => ⟨(htab t ht).2.2.1, (htab t ht).1.2⟩, by rw [hD]; rfl, by rw [hD]; exact hN0,
    fun _ hx => by rw [hD]; exact hx, fun q hq =>
      (E.wuse (inP := inP) (stream := stream) h hp hs hin ht hps hS hN hD EA P (.inr hq)).1⟩
  unfold NoWrap
  show (c.fbase + BitVec.ofNat 64 88).toNat + 8 ≤ 2 ^ 64
  rw [po_add (by omega)]
  omega

end

end

#guard_axioms DrainEntry.wsite
#guard_axioms DrainEntry.srcSite

end ProverX64V3Clmul.Ntt.Transform
