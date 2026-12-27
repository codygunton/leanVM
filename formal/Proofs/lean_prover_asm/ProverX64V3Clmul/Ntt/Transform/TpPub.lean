module

public import ProverX64V3Clmul.Ntt.Transform.TpSite
public import ProverX64V3Clmul.Ntt.Transform.TpLock
public import ProverX64V3Clmul.Mle.FillTab.Claims
public import ProverAsm.Runtime.BarFix
public import ProverAsm.Runtime.ThereOf
import ProverAsm.Heavy

/-!
# `transform`'s transpose: the pool and the memory around it, from the entry to `drain`'s call

`TcSite` is what directive 305 gives the dispatch: the registers, the runtime, the pool ready, and what has changed
since `transform`'s entry (`CallSince`). `Call.PoolT.site` proves it from the cut `c305`. `TcMem` is what the site
itself writes from 305 to `drain`'s call: its words of the frame, the return slot, and the `Pool` at the publication's
offsets.
They are `PoolSite` and `PubMem` for the transpose's job.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **At directive 305**, the runtime at `σ`: the registers, the pool ready with two threads or more, and memory since
`transform`'s entry. -/
structure TcSite (c : Call) (it : BitVec 64) (σ : RtState) (m : MachineData) : Prop where
  rsp : rspOf m = c.fbase + 8#64
  df : m.df = false
  rbx : reg m .rbx = it
  r14 : (reg m .r14).toNat = c.tpTasks
  two : 2 ≤ c.T
  rt : RtAt c.rt σ m.dmem
  live : σ.live = c.σ.live
  ready : PoolReady σ c.T c.pool c.wp c.cell c.sc m.dmem
  since : CallSince c.T c.pool c.wp [] c.σ c.sc.lines c.m0.dmem σ c.sc.lines m.dmem
  ro : ∀ q, ThreadRo q → m.dmem.get? q = c.m0.dmem.get? q
  vt : ∀ q, InRange (addrOf transposeLaneMajorVtableLabel + BitVec.ofNat 64 vtableCall) 8 q →
    m.dmem.get? q = c.m0.dmem.get? q
  stk : ∀ q, scratchRet c.m0 c.S q → (m.dmem.get? q).isSome

/-- The bytes that the site writes from 305 to `drain`'s call: the lock's address, the return slot with `IN_TASK`'s
address and the lock guard's flag above it, the `Pool`. -/
def Call.TcW (c : Call) (q : BitVec 64) : Prop :=
  InRange (c.fbase + BitVec.ofNat 64 104) 8 q ∨ InRange c.fbase 20 q ∨ InRange c.pool poolBytes q

/-- **What the site keeps of memory** `d`, from `d0` at 305 to `drain`'s call: changed only in `Call.TcW`, the `Pool`
only at the publication's offsets; the job's words, the counter and `exited` `0`, the dispatch lock taken. -/
structure TcMem (c : Call) (it : BitVec 64) (d0 d : DataMem) : Prop where
  kept : Kept d0 d
  same : SameOutside d0 d c.TcW
  pool : ∀ i < poolBytes, ¬ ProverX64V3Clmul.Runtime.PubOff i →
    d.get? (c.pool + BitVec.ofNat 64 i) = d0.get? (c.pool + BitVec.ofNat 64 i)
  data : WordAt d (c.pool + BitVec.ofNat 64 poolJob) 8 (c.fr 176).toNat
  vt : WordAt d (c.pool + BitVec.ofNat 64 (poolJob + 8)) 8 (addrOf transposeLaneMajorVtableLabel).toNat
  tasks : WordAt d (c.pool + BitVec.ofNat 64 (poolJob + 16)) 8 c.tpTasks
  counter : WordAt d (c.pool + BitVec.ofNat 64 poolCounter) 8 0
  exited : WordAt d (c.pool + BitVec.ofNat 64 poolExited) 8 0
  lock : WordAt d (c.pool + BitVec.ofNat 64 poolDispatchLock) 4 1
  itw : WordAt d (c.fbase + BitVec.ofNat 64 8) 8 it.toNat
  flag : WordAt d (c.fbase + BitVec.ofNat 64 16) 4 0

end

end

public section

/-- The cut's registers at 305: RSP the frame, RBX `IN_TASK`'s address, R14 the task count. -/
theorem c305_regs : c305.S.reg .rsp = some (.ptr 0 8) ∧ c305.S.reg .rbx = some itS ∧
    c305.S.reg .r14 = some (.var 31) := by
  decide +kernel

section
variable [Host] {k : Nat} {c : Call} {Sc : Nat} {it : BitVec 64} {σ : RtState}

/-! ## From the entry to 305 -/

/-- **A byte off all that the call writes** is the entry's. -/
theorem Call.MemAt.far_same {g : Nat → BitVec 64} {d : MachineData} (h : c.MemAt Sc it g d) (hp : Pre c)
    (hSc : Sc + 624 ≤ c.S) {q : BitVec 64} (h1 : ¬ scratchRet c.m0 c.S q) (h2 : ¬ c.σ.own q)
    (h3 : ¬ InRange (reg c.m0 .r8) 32 q) (h4 : q ≠ it) (hm : (c.m0.dmem.get? q).isSome) :
    d.dmem.get? q = c.m0.dmem.get? q := h.mem q fun hw => by
  rcases hw with (hw | hw | hw) | hw | hw | hw
  · exact h1 (hp.on_stack hSc (.inl hw))
  · exact h3 (Nat.lt_of_lt_of_le hw (by decide))
  · exact h4 (eq_one hw)
  · exact h2 hw
  · exact h1 (hp.on_stack hSc (.inr hw))
  · unfold Unm at hw
    rw [Option.isNone_iff_eq_none.mp hw] at hm
    cases hm

/-- The workers' array and its pointer are the entry's. -/
theorem Call.MemAt.arr_same {g : Nat → BitVec 64} {d : MachineData} (h : c.MemAt Sc it g d) (hp : Pre c)
    (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hT : 2 ≤ c.T) {q : BitVec 64}
    (hq : InRange (c.pool + BitVec.ofNat 64 poolWorkers) 8 q ∨ InRange c.wp (workerBytes * c.T) q) :
    d.dmem.get? q = c.m0.dmem.get? q := by
  have hP : PoolMem c.pool c.wp c.T c.m0.dmem q :=
    ⟨hT, hq.imp (fun hq => BarFix.sub hq (by decide) (by decide)) .inl⟩
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  have hm : (c.m0.dmem.get? q).isSome := (hPR.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.2.2.1 q hP
  have hr : PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off c.m0.dmem q := .inl (.inl hP)
  obtain ⟨h1, h2, h3⟩ := hp.reads_off hsh hr
  exact h.far_same hp hSc h1 h2 h3 (hsh.1 q hr) hm

/-- **Since the entry** the call gave the runtime nothing and started no worker. -/
theorem Call.MemAt.callSince {g : Nat → BitVec 64} {d : MachineData} (h : c.MemAt Sc it g d) (hp : Pre c)
    (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hT : 2 ≤ c.T) (hk : KeptOff c.σ.own c.m0.dmem d.dmem)
    (hth : SameThreads c.σ σ) (hown : ∀ p, σ.own p → c.σ.own p ∨ Unm c.m0 p) :
    CallSince c.T c.pool c.wp [] c.σ c.sc.lines c.m0.dmem σ c.sc.lines d.dmem := by
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  exact .of_agree (fun q hn hm => hk q (fun ho => hn (.inl (.inl ho))) hm)
    (fun q hq => .inl ((hown q hq).elim .inl fun hu => .inr (.inl hu)))
    (fun w hw _ hq => .inl (.inr (.inr ⟨w, hw, hq⟩))) hth
    (ProverX64V3Clmul.Runtime.PoolAt.array (hPR.1.2.1 hT).pool).2 fun q hq => h.arr_same hp hSc hsh hT hq

/-- The words that a worker's start only reads are the entry's. -/
theorem Call.MemAt.ro_same {g : Nat → BitVec 64} {d : MachineData} (h : c.MemAt Sc it g d) (hp : Pre c)
    (hSc : Sc + 624 ≤ c.S) (hs : c.PubShared it) (hT : 2 ≤ c.T) {q : BitVec 64} (hq : ThreadRo q) :
    d.dmem.get? q = c.m0.dmem.get? q := by
  obtain ⟨-, rs, hsrc, hSA⟩ := hp.sharedApart
  obtain ⟨h1, h2, -, -, h5⟩ := hSA.2.2.2.2.1 hT q hq
  exact h.far_same hp hSc h1 h2 (fun hin => absurd (h5 _ hsrc hin) List.not_mem_nil)
    (fun e => hs.itRo hT (by rw [← e]; exact hq)) ((hSA.2.2.2.2.2 hT).1 q (.inr hq))

/-- **Directive 305 is a site of the pool's dispatch.** -/
theorem Call.PoolT.site (hp : Pre c) (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hs : c.PubShared it)
    (hv : c.TpShared it) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c305 (c.PoolT Sc it) g s (rtRel c.σ.own)) :
    ∃ σ, TcSite c it σ s.data := by
  obtain ⟨hN, -, hT⟩ := hA.p
  have hD : c.MemAt Sc it g s.data := hN.mem
  have hk : KeptOff c.σ.own c.m0.dmem s.data.dmem := fun p h1 h2 => hA.kept.getRt h1 h2
  obtain ⟨σ', hat, hth, hlive, hown, hPR⟩ := hD.poolReady hp hSc hsh hk
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have b0 : (c305.envAt k g s.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz :=
    (Env.base_eq (regions_at (A := c305) (r := 0) (j := 17) (n := fsz + 8) rfl)).trans h17
  obtain ⟨r1, r2, r3⟩ := c305_regs
  have hsp : reg s.data .rsp = (c305.envAt k g s.data).base 0 + BitVec.ofInt 64 8 := hA.m.regs .rsp _ r1
  have hbx : reg s.data .rbx = BinOp.apply .add .W64 (g 30) (addrOf inTaskDtpoffLabel) := hA.m.regs .rbx _ r2
  have h14 : reg s.data .r14 = g 31 := hA.m.regs .r14 _ r3
  refine ⟨σ', ?_, hD.df, ?_, by rw [h14]; exact hN.tlm.tasks, hT, hat, hlive, hPR,
    hD.callSince hp hSc hsh hT hk hth hown, fun q hq => hD.ro_same hp hSc hs hT hq, fun q hq => ?_,
    fun q hq => hk q (hp.pre.2.2.1.2.2.2.1 q hq) (hp.stk_some hq)⟩
  · show reg s.data .rsp = _
    rw [hsp, b0]
    rfl
  · rw [hbx]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact hN.tls.trans hD.addr
  · obtain ⟨h1, h2, -, h4, h5, -⟩ := hv.vt hT q hq
    exact hD.far_same hp hSc h2 h1 h4 h5 (BarFix.mapped hp.tlmVt.1.1 hq)

/-! ## The bytes around the dispatch -/

namespace TcSite

variable {m : MachineData} {d : DataMem}

/-- The pool as between two dispatches, at 305. -/
theorem pool (h : TcSite c it σ m) :
    PoolPre c.pool c.wp c.T (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) c.cell σ m.dmem := h.ready.1.2.1 h.two

theorem facts (h : TcSite c it σ m) (hp : Pre c) (hs : c.PubShared it) :
    SinceFacts c.S c.σ σ c.T c.pool c.wp c.cell c.sc [] c.m0 c.sc.lines m.dmem :=
  since_facts h.two (hp.entryOk h.two hs) h.since fun b hb _ _ => by rw [h.live]; exact hb

/-- **A byte of the call's stack** is none of the pool's memory, no static, in no GOT slot, none of the runtime's and in
no worker's scratch. -/
theorem stack_off (h : TcSite c it σ m) (hp : Pre c) (hs : c.PubShared it) {q : BitVec 64}
    (hq : scratchRet c.m0 c.S q) : ¬ PoolMem c.pool c.wp c.T m.dmem q ∧ ¬ ProverX64V3Clmul.Runtime.Statics q ∧
      GotApart q 1 ∧ ¬ σ.own q ∧ ∀ i < c.T, ¬ InScratch (scratchCell (c.sc.tbs i) c.sc.off) (c.sc.lines i) q := by
  have E := hp.entryOk h.two hs
  have F := h.facts hp hs
  have line : ∀ i < c.T, ¬ InRange (lineBlock (c.sc.lines i)).1 (lineBlock (c.sc.lines i)).2 q := fun i hi hl =>
    hs.scr q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hl⟩ hq
  refine ⟨fun hm => ?_, fun hst => ?_, fun l hl i hi hin => ?_, fun ho => ?_, fun i hi hc => ?_⟩
  · obtain ⟨h1, h2⟩ := F.poolB q hm
    exact (F.shared q h1 h2).2.1 hq
  · have hr : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := by
      rcases hst with h1 | h1 | h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inl h1))
      · exact .inr (.inr (.inr (.inr h1)))
    exact (E.shared.2.2.2.1 q (.inl hr)).1 hq
  · refine E.rt.2.2.2.2.2 l hl i hi ?_
    rw [BarFix.one hin]
    exact hq
  · rcases h.since.own q ho with (h1 | h1 | ⟨w, hw, h1⟩) | ⟨_, h1, -⟩
    · exact E.rt.2.2.2.1 q hq h1
    · exact not_none_of_some (hp.stk_some hq) h1
    · exact line w hw h1
    · cases h1
  · rcases hc with hc | hc
    · exact hs.scr q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩ hq
    · exact line i hi hc

/-- What the site writes is none of the runtime's and in no GOT slot. -/
theorem pubW_off (h : TcSite c it σ m) (hp : Pre c) (hs : c.PubShared it) {q : BitVec 64} (hq : c.TcW q) :
    ¬ σ.own q ∧ GotApart q 1 := by
  have fr : InRange c.fbase 632 q → ¬ σ.own q ∧ GotApart q 1 := fun hin =>
    have ho := h.stack_off hp hs (hp.fr_stk hin)
    ⟨ho.2.2.2.1, ho.2.2.1⟩
  rcases hq with hq | hq | hq
  · exact fr (BarFix.sub hq (by decide) (by decide))
  · exact fr (Nat.lt_of_lt_of_le hq (by decide))
  · have hP : PoolMem c.pool c.wp c.T m.dmem q := ⟨h.two, .inl hq⟩
    refine ⟨h.pool.own q hP, fun l hl i hi hin => h.pool.got l hl i hi ?_⟩
    rw [BarFix.one hin]
    exact hP

end TcSite

/-! ## The site's own writes -/

namespace TcMem

variable {m : MachineData} {d0 d d' : DataMem}

/-- **At the opening**, after the lock. -/
theorem of_out {R : Reg64 → BitVec 64} (h : TcOut c.fbase c.pool R d0 m) (hb : R .rbx = it)
    (hR : (R .r14).toNat = c.tpTasks) : TcMem c it d0 m.dmem := by
  refine ⟨h.kept, fun q hq => h.same q fun hw => hq ?_, fun i hi hn => h.poolKeep i hi fun ho => hn ?_, h.data, h.vt,
    by rw [← hR]; exact h.tasks, h.counter, h.exited, h.lock, by rw [← hb]; exact h.itw, h.flag⟩
  · rcases hw with hw | hw | hw
    · exact .inr (.inl (BarFix.sub hw (by decide) (by decide)))
    · exact .inl hw
    · exact .inr (.inr hw)
  · unfold PoOff at ho
    unfold ProverX64V3Clmul.Runtime.PubOff
    omega

/-- A byte off the call's stack and the `Pool` is as at 305. -/
theorem far (h : TcMem c it d0 d) (hp : Pre c) {q : BitVec 64} (h1 : ¬ scratchRet c.m0 c.S q)
    (h2 : ¬ InRange c.pool poolBytes q) : d.get? q = d0.get? q := h.same q fun hw => by
  rcases hw with hw | hw | hw
  · exact h1 (hp.fr_stk (BarFix.sub hw (by decide) (by decide)))
  · exact h1 (hp.fr_stk (Nat.lt_of_lt_of_le hw (by decide)))
  · exact h2 hw

/-- **In the sequential view of `drain`'s call**: from the opening the window writes the generation and `Pool::entry`,
and the view the call's return slot. -/
theorem view (h : TcMem c it d0 d) (hp : Pre c) (hnw : NoWrap c.pool poolBytes)
    (hfr : ∀ q, scratchRet c.m0 c.S q → ¬ InRange c.pool poolBytes q) (hk : Kept d d')
    (hs : SameOutside d d' fun q => InRange c.fbase 8 q ∨ InRange c.pool 8 q ∨
      InRange (c.pool + BitVec.ofNat 64 256) 8 q) : TcMem c it d0 d' := by
  obtain ⟨g1, g2, g3, g4⟩ := hp.geo
  have hb : poolBytes = 640 := rfl
  have hP : c.pool.toNat + 640 ≤ 2 ^ 64 := hnw
  have inP : ∀ i < 640, InRange c.pool poolBytes (c.pool + BitVec.ofNat 64 i) := fun i hi =>
    ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
  have slot : ∀ q, InRange c.fbase 8 q → scratchRet c.m0 c.S q := fun q hq =>
    hp.fr_stk (Nat.lt_of_lt_of_le hq (by decide))
  have sub : ∀ q, InRange c.pool 8 q ∨ InRange (c.pool + BitVec.ofNat 64 256) 8 q → InRange c.pool poolBytes q := by
    rintro q (hq | hq)
    · exact Nat.lt_of_lt_of_le hq (by decide)
    · exact BarFix.sub hq (by decide) (by decide)
  have pk : ∀ i < 640, 8 ≤ i → (i < 256 ∨ 264 ≤ i) →
      d'.get? (c.pool + BitVec.ofNat 64 i) = d.get? (c.pool + BitVec.ofNat 64 i) := fun i hi h8 h2 => hs _ fun hq => by
    rcases hq with hq | hq | hq
    · exact hfr _ (slot _ hq) (inP i hi)
    · rw [NativeRustcX64.Sym.inRange_iff (by omega), po_add (by omega)] at hq
      omega
    · rw [po_in (by decide) (by omega), po_add (by omega)] at hq
      omega
  have pw : ∀ {o n v : Nat}, 8 ≤ o ∧ o + n ≤ 640 ∧ (o + n ≤ 256 ∨ 264 ≤ o) →
      WordAt d (c.pool + BitVec.ofNat 64 o) n v → WordAt d' (c.pool + BitVec.ofNat 64 o) n v := fun ho hw =>
    hw.of_agree fun i hi => by
      rw [po_off]
      exact pk _ (by omega) (by omega) (by omega)
  -- the site's words of the frame
  have fk : ∀ o i : Nat, 8 ≤ o → o + i < 632 → d'.get? (c.fbase + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (c.fbase + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o i h8 hi => hs _ fun hw => by
    rw [po_off] at hw
    rcases hw with hw | hw
    · rw [NativeRustcX64.Sym.inRange_iff (by omega), po_add (by omega)] at hw
      omega
    · exact hfr _ (hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega))) (sub _ hw)
  refine ⟨fun q hq => hk q (h.kept q hq), fun q hq => (hs q fun hw => hq ?_).trans (h.same q hq), fun i hi hn => ?_,
    pw (by decide) h.data, pw (by decide) h.vt, pw (by decide) h.tasks, pw (by decide) h.counter,
    pw (by decide) h.exited, pw (by decide) h.lock, h.itw.of_agree fun i hi => fk 8 i (by omega) (by omega),
    h.flag.of_agree fun i hi => fk 16 i (by omega) (by omega)⟩
  · exact hw.elim (fun hw => .inr (.inl (Nat.lt_of_lt_of_le hw (by decide)))) fun hw => .inr (.inr (sub q hw))
  · unfold ProverX64V3Clmul.Runtime.PubOff at hn
    exact (pk i (by omega) (by omega) (by omega)).trans
      (h.pool i hi (by unfold ProverX64V3Clmul.Runtime.PubOff; exact hn))

/-- The runtime's state after the site's writes. -/
theorem rtAt (h : TcMem c it m.dmem d) (hS : TcSite c it σ m) (hp : Pre c) (hs : c.PubShared it) :
    RtAt c.rt σ d :=
  ProverX64V3Clmul.Runtime.RtAt.of_same hS.rt h.kept h.same (fun _ hq => (hS.pubW_off hp hs hq).1)
    fun l hl i hi hq => (hS.pubW_off hp hs hq).2 l hl i hi (BarFix.self _)

/-- The workers' scratches after the site's writes. -/
theorem tls (h : TcMem c it m.dmem d) (hS : TcSite c it σ m) (hp : Pre c) (hs : c.PubShared it) :
    TlsScratch σ c.T c.sc.tbs c.sc.off c.sc.lines d := by
  refine ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside hS.ready.1.2.2.2.1 h.kept h.same fun i hi q hq hw => ?_
  have hc : InRegions (c.sc.regions c.T) q :=
    ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
  rcases hw with hw | hw | hw
  · exact hs.scr q hc (hp.fr_stk (BarFix.sub hw (by decide) (by decide)))
  · exact hs.scr q hc (hp.fr_stk (Nat.lt_of_lt_of_le hw (by decide)))
  · refine ((hp.entryOk hS.two hs).shared.2.2.2.1 q (.inl (.inl ⟨hS.two, .inl hw⟩))).2.2.2 ?_
    rw [List.append_nil]
    exact hc

/-- The workers' array is as at 305. -/
theorem arr (h : TcMem c it m.dmem d) (hS : TcSite c it σ m) (hp : Pre c) (hs : c.PubShared it) {q : BitVec 64}
    (hq : InRange c.wp (workerBytes * c.T) q) : d.get? q = m.dmem.get? q := by
  have PP := hS.pool
  refine h.far hp (fun hst => (hS.stack_off hp hs hst).1 ⟨hS.two, .inr (.inl hq)⟩) ?_
  exact ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2
    (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2 hq

/-- **From the entry to the published job** nothing was handed out and no worker started. -/
theorem since (h : TcMem c it m.dmem d) (hS : TcSite c it σ m) (hp : Pre c) (hs : c.PubShared it) :
    CallSince c.T c.pool c.wp [] c.σ c.sc.lines c.m0.dmem σ c.sc.lines d := by
  refine hS.since.trans (.write h.kept (ProverX64V3Clmul.Runtime.PoolAt.array hS.pool.pool).2 fun q hq =>
    hq.elim (fun hq => ?_) fun hq => h.arr hS hp hs hq)
  obtain ⟨j, hj, rfl⟩ : ∃ j < 8, q = c.pool + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 j :=
    ⟨_, hq, (ProverX64V3Clmul.Runtime.addr_of_sub' _ _).symm⟩
  rw [po_off]
  exact h.pool _ (by unfold poolWorkers poolBytes; omega)
    (by unfold ProverX64V3Clmul.Runtime.PubOff poolWorkers; omega)

/-- The words that a worker's start only reads are the entry's. -/
theorem ro (h : TcMem c it m.dmem d) (hS : TcSite c it σ m) (hp : Pre c) (hs : c.PubShared it) {q : BitVec 64}
    (hq : ThreadRo q) : d.get? q = c.m0.dmem.get? q := by
  refine (h.far hp ((hS.facts hp hs).ro q hq).2.1 fun hin => ?_).trans (hS.ro q hq)
  exact ((hS.ready.2.2.2 hS.two).2.2 q hq).1 ⟨hS.two, .inl hin⟩

/-- The `call` slot of the job's vtable is the entry's. -/
theorem vtSame (h : TcMem c it m.dmem d) (hS : TcSite c it σ m) (hp : Pre c) (hv : c.TpShared it) {q : BitVec 64}
    (hq : InRange (addrOf transposeLaneMajorVtableLabel + BitVec.ofNat 64 vtableCall) 8 q) :
    d.get? q = c.m0.dmem.get? q := by
  obtain ⟨-, h2, -, -, -, h6, -⟩ := hv.vt hS.two q hq
  exact (h.far hp h2 fun hin => h6 ⟨hS.two, .inl hin⟩).trans (hS.vt q hq)

/-- **The job is published**: its environment, vtable, task count, and the trampoline in the vtable's slot. -/
theorem jobAt (h : TcMem c it m.dmem d) (hS : TcSite c it σ m) (hp : Pre c) (hv : c.TpShared it) :
    JobAt c.pool c.tlmJob d := by
  obtain ⟨g1, g2, g3, g4⟩ := hp.geo
  refine ⟨fun h0 => ?_, h.data, h.vt, h.tasks, hp.tlmVt.1.of_agree fun i hi => h.vtSame hS hp hv ?_, hp.tlmVt.2⟩
  · have e : (c.fr 176).toNat = c.fbase.toNat + 176 := po_add (a := c.fbase) (o := 176) (by omega)
    have h1 : c.fr 176 = 0 := h0
    rw [h1] at e
    have : (0 : BitVec 64).toNat = 0 := rfl
    omega
  · exact ProverX64V3Clmul.Runtime.inRange_add (by decide) hi

/-- The topology is as at the entry. -/
theorem topo (h : TcMem c it m.dmem d) (hS : TcSite c it σ m) (hp : Pre c) (hs : c.PubShared it) :
    TopologyAt c.T d := by
  refine ProverX64V3Clmul.Runtime.TopologyAt.of_agree hS.ready.1.1 fun i hi => ?_
  have hst : ProverX64V3Clmul.Runtime.Statics (addrOf topologyLabel + BitVec.ofNat 64 i) :=
    .inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)
  exact h.far hp (fun hq => (hS.stack_off hp hs hq).2.1 hst) fun hin => hS.pool.not_statics ⟨hS.two, .inl hin⟩ hst

/-- The dispatcher's `WORKER_ID` is `0`. -/
theorem cell (h : TcMem c it m.dmem d) (hS : TcSite c it σ m) (hp : Pre c) (hs : c.PubShared it) :
    WordAt d c.cell 8 0 := by
  refine hS.ready.1.2.2.1.of_agree fun i hi => ?_
  have hin : InRange c.cell 8 (c.cell + BitVec.ofNat 64 i) := ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
  refine h.far hp (((hp.entryOk hS.two hs).shared.2.2.2.1 _ (.inl (.inr (.inr (.inr (.inl hin)))))).1) fun hq => ?_
  exact hS.pool.cellApart i hi ⟨hS.two, .inl hq⟩

end TcMem

end

end

#guard_axioms Call.PoolT.site
#guard_axioms TcMem.jobAt

end ProverX64V3Clmul.Ntt.Transform
