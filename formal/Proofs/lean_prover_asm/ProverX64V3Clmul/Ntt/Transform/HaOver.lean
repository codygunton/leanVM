module

public import ProverX64V3Clmul.Ntt.Transform.HaPool
public import ProverX64V3Clmul.Ntt.Transform.MdRecord
public import ProverX64V3Clmul.Ntt.Transform.PoWait
public import ProverX64V3Clmul.Ntt.Transform.TpLate
public import ProverAsm.Contract.Commit.SinkDispatch
import ProverAsm.Contract.Commit.BlockLog
import ProverAsm.Heavy

/-!
# `transform`'s `hand_over`, the pool's path: from directive 1246 to the end of the wait

- `Call.HandSet`: what the code before 1246 leaves: the closure's words, the finished rows, the record of the runtime
  and memory (`Call.LateM`), and the words of the frame that the return reads. `Call.HandAt`: with the site.
- `Call.HandAt.handed`: from there the site opens the dispatch, `drain`'s contract runs the sink's claims, and at 1306
  the wait is over with `Call.Handed`: the runtime's step, the job's heap, and memory as the sink's effects on
  `transform`'s entry (`rel`), one call for each block of the window (`order`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

@[expose] public section

/-- **`hand_over`'s setup is over**, the runtime at `σ`, the workers' lines `ls`: the task count in R14, `IN_TASK`'s
address at `(%rsp)`, and the frame's words for the return, too. No deep pass was deferred, so the window is the whole
domain. -/
structure Call.HandSet [Kraken.Labels] (c : Call) (Ss : Nat) (it : BitVec 64) (ls : Nat → BitVec 64 × Nat)
    (σ : RtState) (m : MachineData) : Prop where
  rsp : rspOf m = c.fbase + 8#64
  df : m.df = false
  tasks : (reg m .r14).toNat = c.a.windowRows / 2 ^ c.a.blockLog c.T
  itw : WordAt m.dmem (c.fbase + BitVec.ofNat 64 8) 8 it.toNat
  flag : (reg m .rbp).toNat % 256 = 0
  win : c.HandWin Ss m.dmem
  late : c.LateM it σ ls m.dmem
  whole : c.a.windowRows = 2 ^ c.a.N
  ret : ∀ q, InRange (rspOf c.m0) 8 q → m.dmem.get? q = c.m0.dmem.get? q
  saved : ∀ y ∈ [(Reg64.rbx, 576), (.r12, 584), (.r13, 592), (.r14, 600), (.r15, 608), (.rbp, 616)],
    WordAt m.dmem (c.fr y.2) 8 (reg c.m0 y.1).toNat
  res : WordAt m.dmem (c.fr 528) 8 (reg c.m0 .rdi).toNat
  plan : ∃ deep maxG, c.a.start ≤ deep ∧ deep ≤ c.a.N ∧ maxG < 2 ^ 64 ∧
    ∀ y ∈ [(32, c.a.N), (72, c.a.numNtts), (136, c.a.start), (64, deep), (168, maxG)], WordAt m.dmem (c.fr y.1) 8 y.2

/-- **At directive 1246**: the setup is over, and the pool is ready for the dispatch. -/
structure Call.HandAt [Kraken.Labels] (c : Call) (Ss : Nat) (it : BitVec 64) (ls : Nat → BitVec 64 × Nat) (σ : RtState)
    (m : MachineData) : Prop extends c.HandSet Ss it ls σ m where
  site : PoolSite handSite c it ls σ m

/-- **The bytes that the dispatch of the sink's claims may change** beside the job's, in the terms of `drain`'s entry
`m`. -/
def Call.WaitFree [Kraken.Labels] (c : Call) (S : Nat) (σ : RtState) (ls : Nat → BitVec 64 × Nat) (m : MachineData)
    (q : BitVec 64) : Prop :=
  scratch m (S + drainFrame) q ∨ InRange (c.pool + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts c.pool q ∨
    LateFree σ c.wp c.T c.sc.tbs q ∨ RtMem σ c.T ls m.dmem q ∨
      ∃ w < c.T, InRange (scratchCell (c.sc.tbs w) c.sc.off) scratchCellBytes q

/-- **At the end of the wait** (1306), `m` `drain`'s entry, `d0` the memory at 1246, `bs` the blocks in the order of the
sink's calls. -/
structure Call.Handed [Host] (c : Call) (it : BitVec 64) (k S : Nat) (ls : Nat → BitVec 64 × Nat) (σ : RtState)
    (d0 : DataMem) (m : MachineData) (σ' : RtState) (ls' : Nat → BitVec 64 × Nat) (bs : List Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + handSite.ret + handSite.out)
  regs : Quiet.Inv (handSite.waitCtx c.pool m) (k + handSite.ret) handSite.waitTable st
  waited : ∃ j, Waited (reg m .rdi) j st.data.dmem
  entry : ∃ o, DrainEntry handSite c it k S ls σ d0 o m
  step : RtStep c.rt c.T c.sc.tbs c.sc.off σ ls σ' ls' m { m with dmem := st.data.dmem }
  new : NewLiveIn σ σ' c.T ls ls' (c.H st.data.dmem)
  heap : JobHeap σ' c.T c.sc.tbs c.sc.off ls' c.H st.data.dmem
  grown : ∀ q, HeapAt c.H st.data.dmem q → HeapAt c.H c.m0.dmem q ∨ c.j.Fresh q
  hole : HoleKept m { m with dmem := st.data.dmem }
  kept : KeptOff (RtMem σ c.T ls m.dmem) m.dmem st.data.dmem
  woken : Woken c.T c.wp σ.thr m.dmem st.data.dmem
  order : bs.Perm ((List.range (c.a.windowRows / 2 ^ c.a.blockLog c.T)).map fun i =>
    c.a.firstRow + i * 2 ^ c.a.blockLog c.T)
  same : c.WaitSame S σ ls (fun q => JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q) m st.data.dmem
  rel : SinkRel c.j (fun q => (m.dmem.get? q ≠ c.m0.dmem.get? q ∨ c.WaitFree S σ ls m q) ∧
    ¬ JobByte c.J c.H st.data.dmem q) st.data.dmem (runBlocks c.j c.blk bs c.m0.dmem)

end

public section

section
variable [Host] {k kh S Ss : Nat} {c : Call} {it : BitVec 64} {ls : Nat → BitVec 64 × Nat} {σ : RtState}
  {Bad : BitVec 64 → Prop}

omit [Host] in
/-- A block's number of words. -/
theorem Call.blk_length (b : Nat) : (c.blk b).length = 2 ^ c.a.blockLog c.T * c.a.numNtts := by
  unfold Call.blk blockRows
  rw [List.length_map, List.length_range]

/-- **The job is ready** in each memory that has the job's bytes of `transform`'s entry. -/
theorem Pre.job_ready (hp : Pre c) (hC : c.j.Composes c.J c.H) {mem : DataMem}
    (ha : ∀ q, JobByte c.J c.H c.m0.dmem q → mem.get? q = c.m0.dmem.get? q) :
    c.j.Ready c.a.firstRow c.a.windowRows (c.a.blockLog c.T) c.blk mem ∧ c.j.Inv mem ∧
      ∀ i < c.a.windowRows / 2 ^ c.a.blockLog c.T,
        BlockReady c.j c.a.firstRow (c.a.blockLog c.T) c.blk i mem := by
  obtain ⟨-, -, -, -, ⟨r1, r2, r3⟩, -, -, hF, -⟩ := hp.pre
  have ag : AgreeJH c.J c.H c.m0.dmem mem := fun p hq => (ha p hq).symm
  have i1 : c.j.Inv mem := hC.inv _ _ ag r1
  have i2 : ∀ f, c.a.firstRow ≤ f → f < c.a.firstRow + c.a.windowRows → ¬ c.j.Done mem f := fun f h1 h2 =>
    hC.notDone _ _ ag f (r2 f h1 h2)
  have i3 : ∀ i < c.a.windowRows / 2 ^ c.a.blockLog c.T, c.j.Pre (c.a.firstRow + i * 2 ^ c.a.blockLog c.T)
      (c.blk (c.a.firstRow + i * 2 ^ c.a.blockLog c.T)) mem := fun i hi => hC.pre _ _ ag _ _ (r3 i hi)
  refine ⟨⟨i1, i2, i3⟩, i1, fun i hi => ⟨i3 i hi, i2 _ (Nat.le_add_right _ _) ?_, ?_⟩⟩
  · have h : i * 2 ^ c.a.blockLog c.T < c.a.windowRows := (hp.handNum (Ss := 0)).mul_lt_held hi
    omega
  · rw [Call.blk_length]
    exact hC.fits _ _ ag _ _ _ (hF i hi)

/-- **`transform`'s `hand_over` on the pool**, from directive 1246 to the end of the wait. -/
theorem Call.HandAt.handed (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    (hkh : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0.code kh) (hp : Pre c)
    (hP : TransformPreOnce Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hBad : ∀ q, Bad q → InHole q) (hs : c.PubShared it) (hv : c.VtOff it handOverVtableLabel) (hin : c.InlShared it)
    (hso : c.SinkOff it) (hS : S + drainFrame + 624 ≤ c.S) (hbud : c.rt.budget ≤ S) (hSs : Ss + 32 ≤ S)
    (hd : DrainSpecMachine c.rt S c.cell c.sc.off) (hst : c.j.Steps) (hC : c.j.Composes c.J c.H)
    (hfr : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q) {s : MachineState}
    (h : c.HandAt Ss it ls σ s.data) (hpc : s.pc = Host.addrOf (k + 1246)) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ m σ' ls' bs, c.Handed it k S ls σ s.data.dmem m σ' ls' bs st)
      s := by
  obtain ⟨Loc, steps, l0, L, W, hlin, hready, hwords, hreal⟩ := hP.2.2.2.2.2.2.2.2.2
  have SO : ∀ {P : SinkParts Loc}, P.j = c.j → P.J = c.J → P.H = c.H →
      SinkStart P c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := fun e1 e2 e3 =>
    SinkStart.of_pre (by rw [e1, e2, e3]; exact hP)
  have S0 := SO (P := siteParts Loc Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
    rfl rfl rfl
  have two := h.site.two
  refine (h.site.to_drain hk handSite_ok hp hs hv hS hbud hpc).bind fun o ⟨_, E⟩ => ?_
  generalize c.poView handSite k S σ.thr o.data = m at E
  have hDA := E.dispatchAt hk handSite_ok hp hs hv hS h.site
  have hsl : ∀ q, ¬ (handSite.waitCtx c.pool m).Slot q := fun q ⟨_, ho, _⟩ => absurd ho List.not_mem_nil
  have hA : SiteOn c.m0 m c.S S c.pool (handSite.waitCtx c.pool m).Slot fun _ => False :=
    ⟨E.rdi, E.pre.1, fun q hq => (hp.callee_stk hS E.rsp hq).1,
      fun q hq => hq.elim (fun hq => absurd hq (hsl q)) False.elim⟩
  -- the job's bytes at `drain`'s entry
  have jm : ∀ q, JobByte c.J c.H c.m0.dmem q → m.dmem.get? q = c.m0.dmem.get? q := fun q hq =>
    (E.mem.far handSite_ok hp (fun hx => (S0.stk q hx).2 hq)
      fun hx => (S0.job q hq).2.1 (.inl ⟨two, .inl hx⟩)).trans (h.win.job q hq)
  obtain ⟨eH, hiff⟩ := jobByte_same S0.reads jm
  have JE : ∀ {P : SinkParts Loc}, P.j = c.j → P.J = c.J → P.H = c.H → P.Ro = dispatchRo c.T → ∀ stk mem,
      JobEntry (dispOf c.rt S c.T c.sc.tbs c.sc.off (handSite.job c) c.cell σ ls 0 m (handSite.waitCtx c.pool m).Slot
        (fun _ => False) AtStop stk mem) P := fun e1 e2 e3 e4 stk mem =>
    (SO e1 e2 e3).jobEntry (by rw [e1, e2, e3]; exact hC) e4 two (hp.entryAt handVt_mem two hs hv)
      (E.mem.since h.site handSite_ok hp hs) hA ⟨_, handVt_mem, rfl⟩ E.rtAt (fun b hb h1 _ => h.site.live b hb h1)
      (by rw [e2, e3]; exact jm) fun _ ⟨_, hr, _⟩ => absurd hr List.not_mem_nil
  have ready : ReadySteps (c.j.Ready c.a.firstRow c.a.windowRows (c.a.blockLog c.T) c.blk) c.j.Inv l0
      (fun cl d => ∀ i, cl.start ≤ i → i < cl.stop → BlockReady c.j c.a.firstRow (c.a.blockLog c.T) c.blk i d) steps
      (c.a.windowRows / 2 ^ c.a.blockLog c.T) := by
    have e : (fun cl d => ∀ i, cl.start ≤ i → i < cl.stop →
        BlockReady c.j c.a.firstRow (c.a.blockLog c.T) c.blk i d) = c.a.claimReady c.j (c.a.blockLog c.T) := by
      funext cl d
      refine propext ⟨fun h i h1 h2 => ?_, fun h i h1 h2 => ?_⟩
      · obtain ⟨a1, a2, a3⟩ := h i h1 h2
        rw [Call.blk_length] at a3
        exact ⟨a2, a3, a1⟩
      · obtain ⟨a1, a2, a3⟩ := h i h1 h2
        refine ⟨a3, a1, ?_⟩
        rw [Call.blk_length]
        exact a2
    rw [e]
    exact hready
  have safe : ∀ stk mem, ProverAsm.Runtime.Placed S c.T stk σ m mem → ∃ (X : Type) (Inv : X → Conf → Prop)
      (fp : X → Conf → Nat → Foot), Safe (dispOf c.rt S c.T c.sc.tbs c.sc.off (handSite.job c) c.cell σ ls 0 m
        (handSite.waitCtx c.pool m).Slot (fun _ => False) AtStop stk mem)
      (SinkEnd (dispOf c.rt S c.T c.sc.tbs c.sc.off (handSite.job c) c.cell σ ls 0 m (handSite.waitCtx c.pool m).Slot
        (fun _ => False) AtStop stk mem) (siteParts Loc Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow
          (c.a.blockLog c.T) c.blk) steps l0 c.j.Same) Inv fp := fun stk mem Pl => by
    have J0 := JE (P := siteParts Loc Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
      rfl rfl rfl rfl stk mem
    have hmem : ∀ q, JobByte c.J c.H c.m0.dmem q → mem.get? q = c.m0.dmem.get? q := fun q hq => by
      have hq' := J0.off q ((hiff q).2 hq)
      exact (Pl.eq (Pl.off hq'.2.2.2.1 hq'.1)).trans (jm q hq)
    obtain ⟨g1, -, g3⟩ := hp.job_ready hC hmem
    have En := hDA.entry stk mem
    refine sink_safe (D := dispOf c.rt S c.T c.sc.tbs c.sc.off (handSite.job c) c.cell σ ls 0 m
      (handSite.waitCtx c.pool m).Slot (fun _ => False) AtStop stk mem) (Bad := Bad) (L := L) (W := W)
      (blk := c.blk) hreal ready g1 g3 (fun w hw => ⟨ls w, ((En.ok Pl).tls w hw).1, rfl⟩) ?_
    intro bsteps Op Rep Bl Rd Wr Priv segs At hlen hc Q
    refine ⟨_, ProverX64V3Clmul.Ntt.HandOver.hoTrampOk ((JE rfl rfl rfl rfl stk mem).place En Pl)
      (E.hoAt h.site hp hs hv hin hso hP.2.2.2.2.2.2.1 hS h.win hkh hfr hSs hC hBad
        (fun q hq => (hP.1 q hq).1) (SO rfl rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl En (hDA.pool stk mem) Pl)
      (ProverX64V3Clmul.Ntt.HandOver.HoSinkRep.of_code hc S0.reads) hlen hwords⟩
  refine (sink_dispatch (P := siteParts Loc Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T)
    c.blk) hd hDA safe).mono fun st h' => h'.imp_right fun ⟨h1, h2, h3, γ, h4⟩ => ?_
  -- the job's numbers
  have hB := ProverAsm.Contract.Commit.BlockLog.blockLog_of_pre hp.pre
  have hdv : 2 ^ c.a.blockLog c.T ∣ c.a.windowRows := Nat.dvd_of_mod_eq_zero hB.2.1
  have hfirst : c.a.firstRow % c.a.windowRows = 0 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, hm, -⟩ := hp.pre
    exact hm
  have hn : 0 < c.a.windowRows / 2 ^ c.a.blockLog c.T := by
    refine Nat.div_pos (Nat.le_of_dvd ?_ hdv) (Nat.two_pow_pos _)
    rw [h.whole]
    exact Nat.two_pow_pos _
  have fin := fun {G : BitVec 64 → Prop} {e : DataMem} => sink_end (P := siteParts Loc Ss c.a.sink c.j c.J
      (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk) hDA h4 (JE rfl rfl rfl rfl)
    (be := c.a.blockEff c.j (c.a.blockLog c.T)) hlin (fun mem hm => hp.job_ready hC fun q hq =>
      (hm q ((hiff q).2 hq)).trans (jm q hq)) (fun _ _ => rfl) hC hst S0.trans S0.agree hn
    (Nat.dvd_trans hdv (Nat.dvd_of_mod_eq_zero hfirst)) (G := G) (e := e)
  have ew := there_wp hDA.there
  have free : ∀ q, DispFree (dispOf c.rt S c.T c.sc.tbs c.sc.off (handSite.job c) c.cell σ ls 0 m
      (handSite.waitCtx c.pool m).Slot (fun _ => False) AtStop (fun _ => 0) m.dmem) q → c.WaitFree S σ ls m q :=
    fun q hq => by
      have hq : scratch m (S + drainFrame) q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨
          Counts (reg m .rdi) q ∨ LateFree σ (BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers)
            8)) c.T c.sc.tbs q ∨ RtMem σ c.T ls m.dmem q ∨
          ∃ w < c.T, InRange (scratchCell (c.sc.tbs w) c.sc.off) scratchCellBytes q := hq
      rw [ew, E.rdi] at hq
      exact hq
  obtain ⟨_, _, -, -, -, -, -, -, -, -, a8⟩ := fin (G := fun _ => False) (e := m.dmem) (fun _ hq => hq.elim)
    ⟨m.dmem, hC.refl _, fun _ _ => rfl⟩
  obtain ⟨ls', bs, b1, b2, b3, b3', b4, b5, b6, b7, d, b8, b9⟩ := fin (G := fun q => m.dmem.get? q ≠ c.m0.dmem.get? q)
    (e := c.m0.dmem) (fun q hq => ⟨fun hj => hq (jm q (.inl hj)), fun hj => hq (jm q ((hiff q).1 (.inr hj)))⟩)
    ⟨c.m0.dmem, hC.refl _, fun q hq => Classical.not_not.mp hq⟩
  refine ⟨m, γ.rt, ls', bs, h1, h2, h3, ⟨o, E⟩, b1, b2, b3,
    fun q hq => (b3' q hq).imp_left fun ⟨b, hb, hx⟩ => ⟨b, (congrArg (b ∈ ·) eH).mp hb, hx⟩, b4, b5, b6, b7,
    fun q q1 q2 q3 q4 q5 q6 q7 => ?_, d, b8,
    fun q hq => b9 q fun hx => hq ⟨hx.1.imp_right (free q), hx.2⟩⟩
  refine sinkRel_same hC S0.agree a8 (fun hx => q7 (.inl ((hiff q).1 hx))) (fun hx => q7 (.inr hx))
    (fun ⟨w, hw, hx⟩ => q2 w hw (.inl hx)) fun ⟨hx, _⟩ => ?_
  rcases free q (hx.resolve_left id) with hx | hx | hx | hx | (hx | hx | ⟨w, hw, hx⟩) | ⟨w, hw, hx⟩
  · exact q4 hx
  · exact q5.1 hx
  · exact q5.2 hx
  · exact q6 hx
  · exact q1 hx
  · exact ProverAsm.Runtime.not_none_of_some q3 hx
  · exact q2 w hw (.inr hx)
  · exact q2 w hw (.inl hx)

end

end

#guard_axioms Call.HandAt.handed

end ProverX64V3Clmul.Ntt.Transform
