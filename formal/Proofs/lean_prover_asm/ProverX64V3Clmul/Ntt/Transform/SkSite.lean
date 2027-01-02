module

public import ProverX64V3Clmul.Ntt.Transform.HaEnd
public import ProverAsm.Contract.Commit.SinkDispatch
import ProverAsm.Contract.Commit.BlockLog
import ProverAsm.Heavy

/-!
# A dispatch of `transform` whose job calls the sink

`transform` has two of them, with one task for each block of the window: `hand_over` (`handSite`) and the deep pass
(`deepSite`).

- `Call.SinkAt`: at the site's first directive: the site, the record of the runtime and memory (`Call.LateM`), and the
  job's bytes as at `transform`'s entry.
- `Call.TrampAt`: what the claims' own code gives, `TrampOk` at each legal place of the claims' stacks.
- `Call.SinkAt.handed`: the site opens the dispatch, `drain`'s contract runs the sink's claims, and the wait is over
  with `Call.Handed`: the runtime's step, the job's heap, and memory as the sink's effects on `transform`'s entry
  (`rel`), one call for each block of the window (`order`).
- `Call.Handed.record`: after the release of the locks, the runtime's record (`Call.LateRt`), the `Pool`'s words
  (`PoolWords`), and the new live blocks: the job's heap and the workers' lines.
- `Call.Handed.endAt`: the state after the sink's last call (`Call.EndAt`), from the words of the frame for the return
  (`Call.EndWords`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

@[expose] public section

/-- **At the first directive of a site whose job calls the sink**, a task for each block of the window. -/
structure Call.SinkAt [Host] (c : Call) (X : PubSite) (it : BitVec 64) (ls : Nat → BitVec 64 × Nat)
    (σ : RtState) (m : MachineData) : Prop where
  site : PoolSite X c it ls σ m
  late : c.LateM it σ ls m.dmem
  tasks : X.tasks c = c.a.windowRows / 2 ^ c.a.blockLog c.T
  job : ∀ q, JobByte c.J c.H c.m0.dmem q → m.dmem.get? q = c.m0.dmem.get? q

/-- **The claims' own code**, for `drain`'s entry `m` and each legal place of the claims' stacks: `TrampOk` for each
form `P` of the sink's code. The dispatch names its stops `Stp`; the code's own, `own`, name them for each cause of a refused request (`CauseStops`), and its walks hold for each set `stop`
that has them. -/
def Call.TrampAt [Host] (c : Call) (Stp : MachineState → Prop) (X : PubSite) (it : BitVec 64) (k S Ss : Nat) (ls : Nat → BitVec 64 × Nat)
    (σ : RtState) (d0 : DataMem) (Bad : BitVec 64 → Prop) : Prop :=
  ∃ own : Prop → MachineState → Prop, CauseStops own Stp ∧ ∀ m o, DrainEntry X c it k S ls σ d0 o m → ∀ stk mem,
    let D := dispOf c.rt S c.T c.sc.tbs c.sc.off (X.job c) c.cell σ ls 0 m (X.waitCtx c.pool m).Slot (fun _ => False)
      Stp stk mem
    EntryAt D → BarFix D → ProverAsm.Runtime.Placed S c.T stk σ m mem → ∀ {Loc : Type} (P : SinkParts Loc), P.S = Ss →
      P.sink = c.a.sink → P.j = c.j → P.J = c.J → P.H = c.H → P.first = c.a.firstRow → P.k = c.a.blockLog c.T →
      P.blk = c.blk → JobPlace D P → ProverX64V3Clmul.Ntt.HandOver.HoSinkRep D P →
      (∀ c i, 0 < (P.segs c i).length) → (∀ d, AlignedWords (P.L d)) → ∀ Q steps l0,
      ∀ (short : Prop) (stop : MachineState → Prop), (∀ st, own short st → stop st) →
        let D' := dispOf c.rt S c.T c.sc.tbs c.sc.off (X.job c) c.cell σ ls 0 m (X.waitCtx c.pool m).Slot (fun _ => False) stop stk mem
        ∃ T, @TrampOk _ D' P T Q (Host.because short) Bad steps l0 c.j.Same (SinkEnd D' P steps l0 c.j.Same)

/-- **The bytes that the dispatch of the sink's claims may change** beside the job's, in the terms of `drain`'s entry
`m`. -/
def Call.WaitFree [Host] (c : Call) (S : Nat) (σ : RtState) (ls : Nat → BitVec 64 × Nat) (m : MachineData)
    (q : BitVec 64) : Prop :=
  scratch m (S + drainFrame) q ∨ InRange (c.pool + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts c.pool q ∨
    LateFree σ c.wp c.T c.sc.tbs q ∨ RtMem σ c.T ls m.dmem q ∨
      ∃ w < c.T, InRange (scratchCell (c.sc.tbs w) c.sc.off) scratchCellBytes q

/-- **At the end of the wait** of the site `X`, `m` `drain`'s entry, `d0` the memory at the site's start, `bs` the
blocks in the order of the sink's calls. -/
structure Call.Handed [Host] (c : Call) (X : PubSite) (it : BitVec 64) (k S : Nat) (ls : Nat → BitVec 64 × Nat)
    (σ : RtState) (d0 : DataMem) (m : MachineData) (σ' : RtState) (ls' : Nat → BitVec 64 × Nat) (bs : List Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + X.ret + X.out)
  regs : Quiet.Inv (X.waitCtx c.pool m) (k + X.ret) X.waitTable st
  waited : ∃ j, Waited (reg m .rdi) j st.data.dmem
  entry : ∃ o, DrainEntry X c it k S ls σ d0 o m
  step : RtStep c.rt c.T c.sc.tbs c.sc.off σ ls σ' ls' m { m with dmem := st.data.dmem }
  new : NewLiveIn σ σ' c.T ls ls' (c.H st.data.dmem)
  heap : JobHeap σ' c.T c.sc.tbs c.sc.off ls' c.H st.data.dmem
  grown : ∀ q, HeapAt c.H st.data.dmem q → HeapAt c.H c.m0.dmem q ∨ c.j.Fresh q
  hole : HoleKept m { m with dmem := st.data.dmem }
  kept : KeptOff (RtMem σ c.T ls m.dmem) m.dmem st.data.dmem
  woken : Woken c.T c.wp σ.thr m.dmem st.data.dmem
  ids : WorkerIdsSet c.T c.wp c.sc.tbs m.dmem → WorkerIdsSet c.T c.wp c.sc.tbs st.data.dmem
  order : bs.Perm ((List.range (c.a.windowRows / 2 ^ c.a.blockLog c.T)).map fun i =>
    c.a.firstRow + i * 2 ^ c.a.blockLog c.T)
  same : c.WaitSame S σ ls (fun q => JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q) m st.data.dmem
  rel : SinkRel c.j (fun q => (m.dmem.get? q ≠ c.m0.dmem.get? q ∨ c.WaitFree S σ ls m q) ∧
    ¬ JobByte c.J c.H st.data.dmem q) st.data.dmem (runBlocks c.j c.blk bs c.m0.dmem)

/-- The offsets of the frame's words for the return. -/
def endOffs : List Nat := [32, 72, 136, 64, 168, 528, 576, 584, 592, 600, 608, 616, 624]

/-- **The words of the frame for the return**, and the window's rows, `f` the defer flag: `Call.EndAt`'s fields. -/
structure Call.EndWords [Host] (c : Call) (f : Bool) (d : DataMem) : Prop where
  half : c.a.windowRows < 2 ^ c.a.N → f = true
  ret : ∀ q, InRange (rspOf c.m0) 8 q → d.get? q = c.m0.dmem.get? q
  saved : ∀ y ∈ [(Reg64.rbx, 576), (.r12, 584), (.r13, 592), (.r14, 600), (.r15, 608), (.rbp, 616)],
    WordAt d (c.fr y.2) 8 (reg c.m0 y.1).toNat
  res : WordAt d (c.fr 528) 8 (reg c.m0 .rdi).toNat
  plan : planFit (2 ^ 17) c.a.numNtts < 2 ^ 64 ∧ (f = true ↔ c.ds < c.a.N) ∧
    (∀ y ∈ [(32, c.a.N), (72, c.a.numNtts), (136, c.a.start), (64, c.ds), (168, planFit (2 ^ 17) c.a.numNtts)],
      WordAt d (c.fr y.1) 8 y.2) ∧
    ∀ r < c.a.windowRows, ∀ l < c.a.numNtts, BytesAt d (off c.a.w (8 * (r * c.a.numNtts + l)))
      (if f = true then beforeDeepAt c.a.N c.a.start c.ds c.a.lane (c.a.firstRow + r) l
        else codewordAt c.a.N c.a.start c.a.lane (c.a.firstRow + r) l).toBytes

end

public section

section
variable [Host] {Stp StpS : MachineState → Prop} {k S Ss : Nat} {c : Call} {it : BitVec 64} {ls ls' : Nat → BitVec 64 × Nat} {σ σ' : RtState}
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

/-- **The sink's job on the pool**, from the site's first directive to the end of the wait. -/
theorem Call.SinkAt.handed (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {X : PubSite} (hX : X.Ok)
    (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hs : c.PubShared it) (hv : c.VtOff it X.vtl) (hS : S + drainFrame + 624 ≤ c.S) (hbud : c.rt.budget ≤ S)
    (hd : DrainSpecMachine c.rt S c.cell c.sc.off) (hok : StopsOk Stp) (hstp : ∀ st, StpS st → Stp st)
    (hst : c.j.Steps) (hC : c.j.Composes c.J c.H) {s : MachineState}
    (h : c.SinkAt X it ls σ s.data) (ht : c.TrampAt Stp X it k S Ss ls σ s.data.dmem Bad)
    (hpc : s.pc = Host.addrOf (k + X.start)) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ ∃ m σ' ls' bs, c.Handed X it k S ls σ s.data.dmem m σ' ls' bs st)
      s := by
  obtain ⟨Loc, steps, l0, L, W, hlin, hready, hwords, sS, hSC, hreal⟩ := hP.2.2.2.2.2.2.2.2.2.1
  obtain ⟨tS, hTC, ht⟩ := ht
  have SO : ∀ {P : SinkParts Loc}, P.j = c.j → P.J = c.J → P.H = c.H →
      SinkStart P c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := fun e1 e2 e3 =>
    SinkStart.of_pre (by rw [e1, e2, e3]; exact hP)
  have S0 := SO (P := siteParts Loc Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
    rfl rfl rfl
  have two := h.site.two
  refine (h.site.to_drain hk hX hp hs hv hS hbud hpc).bind fun o ⟨_, E⟩ => ?_
  generalize c.poView X k S σ.thr o.data = m at E
  have hDA := E.dispatchStop hok hk hX hp hs hv hS h.site
  have hsl : ∀ q, ¬ (X.waitCtx c.pool m).Slot q := fun q ⟨_, ho, _⟩ => absurd ho List.not_mem_nil
  have hA : SiteOn c.m0 m c.S S c.pool (X.waitCtx c.pool m).Slot fun _ => False :=
    ⟨E.rdi, E.pre.1, fun q hq => (hp.callee_stk hS E.rsp hq).1,
      fun q hq => hq.elim (fun hq => absurd hq (hsl q)) False.elim⟩
  -- the job's bytes at `drain`'s entry
  have jm : ∀ q, JobByte c.J c.H c.m0.dmem q → m.dmem.get? q = c.m0.dmem.get? q := fun q hq =>
    (E.mem.far hX hp (fun hx => (S0.stk q hx).2 hq)
      fun hx => (S0.job q hq).2.1 (.inl ⟨two, .inl hx⟩)).trans (h.job q hq)
  obtain ⟨eH, hiff⟩ := jobByte_same S0.reads jm
  have JE : ∀ {P : SinkParts Loc}, P.j = c.j → P.J = c.J → P.H = c.H → P.Ro = dispatchRo c.T → ∀ stk mem,
      JobEntry (dispOf c.rt S c.T c.sc.tbs c.sc.off (X.job c) c.cell σ ls 0 m (X.waitCtx c.pool m).Slot
        (fun _ => False) Stp stk mem) P := fun e1 e2 e3 e4 stk mem =>
    (SO e1 e2 e3).jobEntry (by rw [e1, e2, e3]; exact hC) e4 two (hp.entryAt hX.vt two hs hv)
      (E.mem.since h.site hX hp hs) hA ⟨_, hX.vt, rfl⟩ E.rtAt (fun b hb h1 _ => h.site.live b hb h1)
      (by rw [e2, e3]; exact jm) fun _ ⟨_, hr, _⟩ => absurd hr List.not_mem_nil
  have ready : ReadySteps (c.j.Ready c.a.firstRow c.a.windowRows (c.a.blockLog c.T) c.blk) c.j.Inv l0
      (fun cl d => ∀ i, cl.start ≤ i → i < cl.stop → BlockReady c.j c.a.firstRow (c.a.blockLog c.T) c.blk i d) steps
      (X.tasks c) := by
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
    rw [e, h.tasks]
    exact hready
  have hreal : ∀ short, @SinkStepsRealizedAt (Host.because short) (sS short) Bad (dispatchRo c.T) Host.exe c.rt Ss c.a.sink c.j c.J c.H c.T (X.tasks c)
      c.a.firstRow (c.a.blockLog c.T) c.blk L W _ steps l0
      (c.j.Ready c.a.firstRow c.a.windowRows (c.a.blockLog c.T) c.blk) c.j.Same := by
    rw [h.tasks]
    exact hreal
  have safe : ∀ short stk mem, ProverAsm.Runtime.Placed S c.T stk σ m mem → ∃ (Y : Type) (Inv : Y → Conf → Prop)
      (fp : Y → Conf → Nat → Foot), @Safe (Host.because short) (dispOf c.rt S c.T c.sc.tbs c.sc.off (X.job c) c.cell σ ls 0 m
        (X.waitCtx c.pool m).Slot (fun _ => False) (fun st => (sS short st ∨ tS short st) ∨ Stp st) stk mem)
      (SinkEnd (dispOf c.rt S c.T c.sc.tbs c.sc.off (X.job c) c.cell σ ls 0 m (X.waitCtx c.pool m).Slot
        (fun _ => False) Stp stk mem) (siteParts Loc Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow
          (c.a.blockLog c.T) c.blk) steps l0 c.j.Same) Y Inv fp := fun short stk mem Pl => by
    have J0 := JE (P := siteParts Loc Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
      rfl rfl rfl rfl stk mem
    have hmem : ∀ q, JobByte c.J c.H c.m0.dmem q → mem.get? q = c.m0.dmem.get? q := fun q hq => by
      have hq' := J0.off q ((hiff q).2 hq)
      exact (Pl.eq (Pl.off hq'.2.2.2.1 hq'.1)).trans (jm q hq)
    obtain ⟨g1, -, g3⟩ := hp.job_ready hC hmem
    have En := hDA.entry stk mem
    suffices h : ∃ (Y : Type) (Inv : Y → Conf → Prop) (fp : Y → Conf → Nat → Foot), @Safe (Host.because short) (dispOf c.rt S c.T c.sc.tbs c.sc.off (X.job c) c.cell σ ls 0 m
        (X.waitCtx c.pool m).Slot (fun _ => False) (fun st => (sS short st ∨ tS short st) ∨ Stp st) stk mem) (SinkEnd (dispOf c.rt S c.T c.sc.tbs c.sc.off (X.job c) c.cell σ ls 0 m
        (X.waitCtx c.pool m).Slot (fun _ => False) (fun st => (sS short st ∨ tS short st) ∨ Stp st) stk mem) (siteParts Loc Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow
          (c.a.blockLog c.T) c.blk) steps l0 c.j.Same) Y Inv fp by
      obtain ⟨Y, Inv, fp, h⟩ := h
      exact ⟨Y, Inv, fp, h.post_mono fun _ _ h => h.toStop Stp⟩
    refine @sink_safe _ steps l0 (Host.because short) (sS short) (dispOf c.rt S c.T c.sc.tbs c.sc.off (X.job c) c.cell σ ls 0 m
      (X.waitCtx c.pool m).Slot (fun _ => False) (fun st => (sS short st ∨ tS short st) ∨ Stp st) stk mem) Bad _ _ _ _ _ _ _ _ c.blk L W _ (hreal short) (fun _ h => .inl (.inl h)) ready g1 (fun i hi => g3 i (Nat.lt_of_lt_of_eq hi h.tasks))
      (fun w hw => ⟨ls w, ((En.ok Pl).tls w hw).1, rfl⟩) ?_
    intro bsteps Op Rep Bl Rd Wr Priv segs At hlen hc Q
    exact ht m o E stk mem En (hDA.pool stk mem) Pl
      ⟨Ss, c.a.sink, c.j, c.J, dispatchRo c.T, c.H, c.a.firstRow, c.a.blockLog c.T, c.blk, L, W, bsteps, Op, Rep, Bl,
        Rd, Wr, Priv, segs, At⟩ rfl rfl rfl rfl rfl rfl rfl rfl
      ((JE rfl rfl rfl rfl stk mem).place En Pl) (by
        have r : @ProverX64V3Clmul.Ntt.HandOver.HoSinkRep (Host.because short) Loc (dispOf c.rt S c.T c.sc.tbs c.sc.off (X.job c) c.cell σ ls 0 m (X.waitCtx c.pool m).Slot (fun _ => False) Stp stk mem)
          ⟨Ss, c.a.sink, c.j, c.J, dispatchRo c.T, c.H, c.a.firstRow, c.a.blockLog c.T, c.blk, L, W, bsteps, Op, Rep, Bl, Rd, Wr, Priv, segs, At⟩ :=
          @ProverX64V3Clmul.Ntt.HandOver.HoSinkRep.of_code (Host.because short) _ _ _ _ _ _ _ _ _ _ _ _ hc S0.reads
        cases r
        constructor <;> assumption) hlen
      hwords Q steps l0 short _ fun _ h => .inl (.inr h)
  refine (sink_dispatch (P := siteParts Loc Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T)
    c.blk) (stops := fun short st => sS short st ∨ tS short st) hd hDA ((hSC.mono hstp).or hTC) safe).mono fun st h' => h'.imp_right fun ⟨h1, h2, h3, γ, h4⟩ => ?_
  -- the job's numbers
  have hB := ProverAsm.Contract.Commit.BlockLog.blockLog_of_pre hp.pre
  have hdv : 2 ^ c.a.blockLog c.T ∣ c.a.windowRows := Nat.dvd_of_mod_eq_zero hB.2.1
  have hfirst : c.a.firstRow % c.a.windowRows = 0 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, hm, -⟩ := hp.pre
    exact hm
  have hn : 0 < X.tasks c := by
    rw [h.tasks]
    exact Nat.div_pos (Nat.le_of_dvd hp.rows_pos hdv) (Nat.two_pow_pos _)
  have fin := fun {G : BitVec 64 → Prop} {e : DataMem} => sink_end (P := siteParts Loc Ss c.a.sink c.j c.J
      (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk) hDA h4 (JE rfl rfl rfl rfl)
    (be := c.a.blockEff c.j (c.a.blockLog c.T)) hlin (fun mem hm => by
      obtain ⟨g1, g2, g3⟩ := hp.job_ready hC fun q hq => (hm q ((hiff q).2 hq)).trans (jm q hq)
      exact ⟨g1, g2, fun i hi => g3 i (Nat.lt_of_lt_of_eq hi h.tasks)⟩) (fun _ _ => rfl) hC hst
    S0.trans S0.agree hn (Nat.dvd_trans hdv (Nat.dvd_of_mod_eq_zero hfirst)) (G := G) (e := e)
  have ew := there_wp hDA.there
  have free : ∀ q, DispFree (dispOf c.rt S c.T c.sc.tbs c.sc.off (X.job c) c.cell σ ls 0 m
      (X.waitCtx c.pool m).Slot (fun _ => False) Stp (fun _ => 0) m.dmem) q → c.WaitFree S σ ls m q :=
    fun q hq => by
      have hq : scratch m (S + drainFrame) q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨
          Counts (reg m .rdi) q ∨ LateFree σ (BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers)
            8)) c.T c.sc.tbs q ∨ RtMem σ c.T ls m.dmem q ∨
          ∃ w < c.T, InRange (scratchCell (c.sc.tbs w) c.sc.off) scratchCellBytes q := hq
      rw [ew, E.rdi] at hq
      exact hq
  obtain ⟨_, _, -, -, -, -, -, -, -, -, -, a8⟩ := fin (G := fun _ => False) (e := m.dmem) (fun _ hq => hq.elim)
    ⟨m.dmem, hC.refl _, fun _ _ => rfl⟩
  obtain ⟨ls', bs, b1, b2, b3, b3', b4, b5, b6, bid, b7, d, b8, b9⟩ := fin (G := fun q => m.dmem.get? q ≠ c.m0.dmem.get? q)
    (e := c.m0.dmem) (fun q hq => ⟨fun hj => hq (jm q (.inl hj)), fun hj => hq (jm q ((hiff q).1 (.inr hj)))⟩)
    ⟨c.m0.dmem, hC.refl _, fun q hq => Classical.not_not.mp hq⟩
  refine ⟨m, γ.rt, ls', bs, h1, h2, h3, ⟨o, E⟩, b1, b2, b3,
    fun q hq => (b3' q hq).imp_left fun ⟨b, hb, hx⟩ => ⟨b, (congrArg (b ∈ ·) eH).mp hb, hx⟩, b4, b5, b6, bid,
    by rw [← h.tasks]; exact b7, fun q q1 q2 q3 q4 q5 q6 q7 => ?_, d, b8,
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

variable {X : PubSite} {bs : List Nat} {s m : MachineData} {st : MachineState} {d : DataMem}

/-- What the runtime may change from `drain`'s entry on may be released since `transform`'s entry. -/
theorem Call.LateRt.gone_of {W : BitVec 64 → Prop} {m : MachineData} (L : c.LateRt W σ ls s.dmem)
    (hk : Kept s.dmem m.dmem) {p : BitVec 64} (hx : RtMem σ c.T ls m.dmem p) : c.RtGone p := by
  rcases hx with hx | hx | ⟨i, hi, hx⟩
  · exact L.own p hx
  · refine Classical.byContradiction fun hn => ProverAsm.Runtime.not_none_of_some (hk p (L.kept p hn ?_)) hx
    cases hm : c.m0.dmem.get? p with
    | none => exact absurd (.inr (.inl (by unfold Unm; rw [hm]; rfl))) hn
    | some v => rfl
  · exact L.lines i hi p hx

/-- **A block of the entry** that was no worker's line is no line later. -/
theorem Call.LateRt.old_ne {W : BitVec 64 → Prop} (L : c.LateRt W σ ls d) (hp : Pre c) {b : BitVec 64 × Nat}
    (hb : b ∈ c.σ.live) (hne : ∀ i < c.T, b ≠ lineBlock (c.sc.lines i)) {i : Nat} (hi : i < c.T) :
    b ≠ lineBlock (ls i) := fun e => by
  have hla : LiveApart c.σ c.m0.dmem := hp.pre.2.2.1.2.2.1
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

/-- **After the wait and the release**, `d` the memory: the record, the `Pool`'s words and the new live blocks. -/
theorem Call.Handed.record (H : c.Handed X it k S ls σ s.dmem m σ' ls' bs st) (h : c.SinkAt X it ls σ s) (hX : X.Ok)
    (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hs : c.PubShared it) (hS : S + drainFrame + 624 ≤ c.S) (hrel : Released c.pool st.data.dmem d) :
    c.LateRt (c.HandW it) σ' ls' d ∧ PoolWords c.pool c.wp c.T d ∧
      NewLiveIn c.σ σ' c.T c.sc.lines ls' (c.H st.data.dmem) := by
  obtain ⟨_, E⟩ := id H.entry
  have two := h.site.two
  have L := h.late.core
  have PP := h.site.pool
  have hb := ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := H.step
  have rtm : ∀ p, RtMem σ c.T ls m.dmem p → c.RtGone p := fun p hx => L.gone_of E.mem.kept hx
  have some : ∀ p, ¬ c.RtGone p → (c.m0.dmem.get? p).isSome := fun p hn => by
    cases hm : c.m0.dmem.get? p with
    | none => exact absurd (.inr (.inl (by unfold Unm; rw [hm]; rfl))) hn
    | some v => rfl
  have core : c.LateRt (c.HandW it) σ' ls' st.data.dmem := by
    refine ⟨r1, r2, fun p hx => rtm p (r5 p hx), fun i hi p hx => rtm p (r3 i hi p hx),
      ⟨r7.1.trans L.threads.1, r7.2.trans L.threads.2⟩,
      fun b hb hne => r4 b (L.live b hb hne) fun i hi => L.old_ne hp hb hne hi, fun b hb hnb p hx => ?_,
      fun p hg hm => H.kept p (fun hx => hg (rtm p hx)) (E.mem.kept p (L.kept p hg hm)),
      fun p hp0 hu => H.hole p hp0 ?_, fun q hq => ?_, fun _ => ?_, H.ids E.there.vals⟩
    · by_cases hl : b ∈ σ.live
      · exact L.fresh b hl hnb p hx
      · exact rtm p (r6 b hb hl p hx)
    · rw [E.mem.same p fun hx => ?_]
      · exact L.hole p hp0 hu
      · rcases hx with hx | hx
        · exact ProverAsm.Runtime.not_none_of_some (hp.stk_some (hp.fr_stk (hX.inWr hx))) hu
        · exact ProverAsm.Runtime.not_none_of_some (hp.reads_some (.inl ⟨two, .inl hx⟩)) hu
    · have n1 : ¬ c.LateW it q := fun hx => hq (.inl (.inl hx))
      have ng : ¬ c.RtGone q := fun hx => n1 (.inr (.inr (.inr (.inl hx))))
      have nst : ¬ scratchRet c.m0 c.S q := fun hx => n1 (.inr (.inr (.inl hx)))
      have npl : ¬ InRange c.pool poolBytes q := fun hx => n1 (.inr (.inr (.inr (.inr (.inr ⟨two, .inl hx⟩)))))
      have low : ∀ {o : Nat}, o + 8 ≤ 640 → ¬ InRange (c.pool + BitVec.ofNat 64 o) 8 q := fun ho hx =>
        npl (BarFix.sub hx ho (by decide))
      refine (H.same q (fun hx => ng (L.own q hx)) (fun i hi hx => hx.elim
        (fun hx => n1 (.inr (.inr (.inr (.inr (.inl (cell_region hi hx))))))) fun hx => ng (L.lines i hi q hx))
        (E.mem.kept q (L.kept q ng (some q ng))) (fun hx => nst (hp.callee_stk hS E.rsp (BarFix.toRet hx)).1)
        ⟨low (by decide), fun hx => hx.elim (low (by decide)) (low (by decide))⟩ (fun hx => n1 (.inr (.inr (.inr (.inr
          (.inr ⟨two, .inr (hx.imp_left fun hx => lateMem_same L.threads hx)⟩)))))) fun hx => hq (.inr
            (hx.imp_right .inl))).trans ((E.mem.same q fun hx => ?_).trans (L.mem q fun hx => hq (.inl hx)))
      exact hx.elim (fun hx => nst (hp.fr_stk (hX.inWr hx))) npl
    · have hw := H.woken
      rw [L.threads.2] at hw
      exact (L.woken two).trans ((Woken.of_kept fun q hq => E.mem.arr h.site hX hp hs hq).trans hw)
  refine ⟨core.write hrel.kept (W' := InRange c.pool poolBytes) hrel.far (fun q hq => ?_) (fun _ hq => hp.pool_not_id two hq),
    H.same.words E h.site hX hp hs hS (fun _ hq => hp.job_off hP two (.inl hq)) H.waited hrel,
    fun b hb hn => ?_⟩
  · have hr : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := .inl ⟨two, .inl hq⟩
    obtain ⟨-, a2, a3, a4, -⟩ := hp.pool_off (.inl hr)
    exact ⟨not_gone a2 (hp.reads_some hr) a4, a3, a4, fun _ hx =>
      ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers hb.2
        (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2 hx hq,
      .inl (.inl (.inr (.inr (.inr (.inr (.inr ⟨two, .inl hq⟩))))))⟩
  · by_cases hl : b ∈ σ.live
    · exact H.new b hb (.inr ((h.late.new b hl hn).resolve_left List.not_mem_nil))
    · exact H.new b hb (.inl hl)

/-! ## The end -/

/-- A byte of the frame's words for the return is in none of the site's words. -/
theorem end_inWr (hX : X.Ok) (hoff : ∀ o ∈ endOffs, ∀ w ∈ X.wr, o + 8 ≤ w.1 ∨ w.1 + w.2 ≤ o)
    {B : BitVec 64} (hnw : NoWrap B 632) {o i : Nat} (ho : o ∈ endOffs) (hi : i < 8) :
    ¬ X.InWr B (B + BitVec.ofNat 64 (o + i)) := by
  rintro ⟨w, hw, hq⟩
  have h632 : o + 8 ≤ 632 := (show ∀ o ∈ endOffs, o + 8 ≤ 632 by decide) o ho
  have hB : B.toNat + 632 ≤ 2 ^ 64 := hnw
  obtain ⟨h1, h2⟩ := hX.wr w hw
  rw [po_in h1 (by omega), po_add (by omega)] at hq
  have := hoff o ho w hw
  omega

/-- **The state after the sink's last call**, from the end of the wait and the release of the locks: `m1` is the state
there, `f` the defer flag. The site writes none of the frame's words for the return (`hoff`). -/
theorem Call.Handed.endAt {m1 : MachineData} {f : Bool}
    (H : c.Handed X it k S ls σ s.dmem m σ' ls' bs st) (h : c.SinkAt X it ls σ s) (hX : X.Ok)
    (hoff : ∀ o ∈ endOffs, ∀ w ∈ X.wr, o + 8 ≤ w.1 ∨ w.1 + w.2 ≤ o) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hs : c.PubShared it) (hin : c.InlShared it) (hS : S + drainFrame + 624 ≤ c.S)
    (hfr : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q) (hw : c.EndWords f s.dmem)
    (hrel : Released c.pool st.data.dmem m1.dmem) (h2 : rspOf m1 = c.fbase + 8#64) (h3 : m1.df = false)
    (h4 : (reg m1 .rbp).toNat % 256 = if f then 1 else 0) : c.EndAt it f bs ls' σ' m1 := by
  obtain ⟨_, E⟩ := id H.entry
  have two := h.site.two
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  have S0 : SinkStart (siteParts Unit Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
      c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  have hWP : ∀ q, PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q →
      ¬ (JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q) := fun _ hq => hp.job_off hP two (.inl hq)
  have hWS : ∀ q, scratchRet c.m0 c.S q → ¬ (JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q) := fun _ hq =>
    hp.job_off hP two (.inr hq)
  obtain ⟨R, hPW, hnew⟩ := H.record h hX hp hP hs hS hrel
  -- a byte of the frame's words for the return
  have fs : ∀ o ∈ endOffs, ∀ i < 8,
      m1.dmem.get? (c.fbase + BitVec.ofNat 64 (o + i)) = s.dmem.get? (c.fbase + BitVec.ofNat 64 (o + i)) :=
    fun o ho i hi => by
      have hb : 8 ≤ o ∧ o + 8 ≤ 632 := (show ∀ o ∈ endOffs, 8 ≤ o ∧ o + 8 ≤ 632 by decide) o ho
      have hfr := ProverX64V3Clmul.Runtime.inRange_add (a := c.fbase) (n := 632) (i := o + i) (by decide) (by omega)
      have hnp : ¬ InRange c.pool poolBytes (c.fbase + BitVec.ofNat 64 (o + i)) := fun hx =>
        (h.site.stack_off hp hs (hp.fr_stk hfr)).1 ⟨two, .inl hx⟩
      exact (hrel.far _ hnp).trans ((H.same.frame E h.site hX hp hs hS hWS (by omega) (by omega)).trans
        (E.mem.same _ fun hx => hx.elim (end_inWr hX hoff hp.fr_nw ho hi) hnp))
  have word : ∀ {o v : Nat}, o ∈ endOffs → WordAt s.dmem (c.fr o) 8 v → WordAt m1.dmem (c.fr o) 8 v :=
    fun {o v} ho hw => hw.of_agree fun i hi => by
      rw [show c.fr o = c.fbase + BitVec.ofNat 64 o from rfl, po_off]
      exact fs o ho i hi
  -- the job's bytes at the end of the wait
  have jOff : ∀ {q}, JobByte c.J c.H st.data.dmem q → JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q := fun hq =>
    hq.elim (fun hq => .inl (.inl hq)) fun hq => (H.grown _ hq).imp_left .inr
  obtain ⟨eH, hiff⟩ := jobByte_same S0.reads fun q (hq : JobByte c.J c.H st.data.dmem q) =>
    hrel.far q fun hx => hWP q (.inl (.inl ⟨two, .inl hx⟩)) (jOff hq)
  have eH : c.H m1.dmem = c.H st.data.dmem := eH
  obtain ⟨d, e1, e2⟩ := H.rel
  obtain ⟨g3, g5, g4, hrows⟩ := hw.plan
  have top : c.fbase + BitVec.ofNat 64 624 = rspOf c.m0 := BitVec.sub_add_cancel _ _
  refine ⟨h2, h3, h4, R, fun _ => hPW, by rw [eH]; exact hnew, fun b hb => H.heap b (by rw [← eH]; exact hb),
    fun q ⟨b, hb, hx⟩ => H.grown q ⟨b, by rw [← eH]; exact hb, hx⟩,
    ⟨H.order, (ProverAsm.Contract.Commit.BlockLog.blockLog_of_pre hp.pre).2.1⟩, ⟨d, e1, fun q hq => ?_⟩, hw.half,
    fun q hq => ?_, fun y hy => word ?_ (hw.saved y hy), word (by decide) hw.res, g3, g5,
    fun y hy => word ?_ (g4 y hy), fun r hr l hl j hj => ?_⟩
  · by_cases hj : JobByte c.J c.H st.data.dmem q
    · exact (hrel.far q fun hx => hWP q (.inl (.inl ⟨two, .inl hx⟩)) (jOff hj)).trans (e2 q fun hx => hx.2 hj)
    have hq : ¬ c.EndW it q := fun hx => hq ⟨fun h => hj ((hiff q).1 h), hx⟩
    have hD : ¬ DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q := fun hx => hq (.inl hx)
    have hi : q ≠ it := fun hx => hq (.inr (.inr (.inr hx)))
    have npl : ¬ InRange c.pool poolBytes q := fun hx => hD (.inr (.inr (.inr (.inl (.inl ⟨two, .inl hx⟩)))))
    have nW : c.LateS it q → InRange (rspOf c.m0) 8 q := fun hx => Classical.byContradiction fun hn =>
      (hx.free hp hn hi).elim hD fun hx => hq (.inr (hx.imp_right .inl))
    have low : ∀ {o : Nat}, o + 8 ≤ 640 → ¬ InRange (c.pool + BitVec.ofNat 64 o) 8 q := fun ho hx =>
      npl (BarFix.sub hx ho (by decide))
    -- not a byte of the return address, for what the dispatch frees
    have nRet : InRange (rspOf c.m0) 8 q → ¬ q.toNat < c.fbase.toNat + 8 := fun hx => by
      rw [← top] at hx
      have hx : InRange (c.fbase + BitVec.ofNat 64 624) 8 q := hx
      rw [po_in (by decide) (by omega)] at hx
      omega
    refine (hrel.far q npl).trans (e2 q fun ⟨hx, _⟩ => ?_)
    rcases hx with hx | hx | hx | hx | hx | hx | ⟨w, hw, hx⟩
    · refine hx ?_
      by_cases hr : InRange (rspOf c.m0) 8 q
      · refine (E.mem.same q fun hx => hx.elim (fun hx => ?_) npl).trans (hw.ret q hr)
        rw [← top] at hr
        obtain ⟨i, hi', rfl⟩ := Fragment.off_of_inRange (by
          show (c.fbase + BitVec.ofNat 64 624).toNat + 8 ≤ 2 ^ 64
          rw [po_add (by omega)]
          omega) hr
        rw [po_off] at hx
        exact end_inWr hX hoff hp.fr_nw (o := 624) (by decide) hi' hx
      · have n1 : ¬ c.LateS it q := fun hx => hr (nW hx)
        refine (E.mem.same q fun hx => hx.elim (fun hx => ?_) npl).trans (h.late.core.mem q n1)
        exact n1 (.inl (.inr (.inr (.inl (hp.fr_stk (hX.inWr hx))))))
    · obtain ⟨x1, x2⟩ := hp.callee_stk hS E.rsp (BarFix.toRet hx)
      exact nRet (nW (.inl (.inr (.inr (.inl x1))))) x2
    · exact low (by decide) hx
    · exact hx.elim (low (by decide)) (low (by decide))
    · rcases (lateFree_mem (c := c) hp two (hx.imp_left fun hx => lateMem_same h.late.core.threads hx)) with hx | hx
      · exact hD (.inr (.inr (.inr (.inl (.inl hx)))))
      · exact hD (.inr (.inr (.inr (.inl (.inr ⟨two, hx⟩)))))
    · rcases h.late.core.gone_of E.mem.kept hx with hx | hx | ⟨i, hi, hx⟩
      · exact hD (.inr (.inl hx))
      · exact hD (.inr (.inr (.inl hx)))
      · exact hD (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩)))))
    · exact hD (.inr (.inr (.inr (.inr (.inl ⟨w, hw, .inl hx⟩)))))
  · refine Eq.trans ?_ (hw.ret q hq)
    rw [← top] at hq
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (by
      show (c.fbase + BitVec.ofNat 64 624).toNat + 8 ≤ 2 ^ 64
      rw [po_add (by omega)]
      omega) hq
    rw [po_off]
    exact fs 624 (by decide) i hi
  · exact (show ∀ y ∈ [(Reg64.rbx, 576), (.r12, 584), (.r13, 592), (.r14, 600), (.r15, 608), (.rbp, 616)],
      y.2 ∈ endOffs by decide) y hy
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> exact of_decide_eq_true rfl
  · -- the rows
    refine Eq.trans ?_ (hrows r hr l hl j hj)
    have hj8 : j < 8 := by
      have hj := hj
      rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at hj
    have hlt : 8 * (r * c.a.numNtts + l) + j < 8 * (c.a.windowRows * c.a.numNtts) := by
      have := Nat.mul_le_mul_right c.a.numNtts (Nat.succ_le_of_lt hr)
      rw [Nat.succ_mul] at this
      omega
    obtain ⟨f, f1, f2⟩ := window_free E h.site hX hp hs hin hS hfr
      (q := off c.a.w (8 * (r * c.a.numNtts + l)) + BitVec.ofNat 64 j) (by
        rw [show ∀ x, off c.a.w x = c.a.w + BitVec.ofNat 64 x from fun _ => rfl, po_off]
        exact ProverAsm.Runtime.inRange_ofLt hlt)
    exact (hrel.far _ fun hx => f.pool (.inl (.inl ⟨two, .inl hx⟩))).trans
      ((H.same.far E h.site hX hp hs f.pool f.off.1 f.off.2.2 f.mapped f.stack fun hx => hx.elim f1 f2).trans f.same)

end

end

#guard_axioms Call.SinkAt.handed
#guard_axioms Call.Handed.record
#guard_axioms Call.Handed.endAt

end ProverX64V3Clmul.Ntt.Transform
