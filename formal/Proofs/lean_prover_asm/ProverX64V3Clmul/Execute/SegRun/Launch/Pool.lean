module

public import ProverX64V3Clmul.Execute.SegRun.Launch.Counts
public import ProverX64V3Clmul.Execute.SegRun.Launch.Serial
public import ProverX64V3Clmul.Ntt.Transform.ValKit

/-!
# `segments::run` part (c), the pool's path: `Launch` (2006) to `Ran` (2131) with two threads or more

With `num_threads() ≥ 2`, `dispatch`'s `map_collect` publishes the segment worker's job and drains it:
the kit's head (`head_stepT`), the lock, the wake loop and `drain`'s call (`pool_drainT`), `drain`, the
join and the clear (`pool_doneT`), to `Ran`. `launch_pool` proves it from `Launch` and:

- the dispatch's context as for the serial path (`dc`, `HeadInv`, `hitW`, `hFr`), two threads below
  `2 ^ 64` (`hT2`, `hTlt`), the stacks (`hSd`, `hSw`), the futex wake's contract (`hwake`);
- `drain`'s contract on the segment worker's job in the kit's shape (`hdrain`, `hpreD`) with the
  site's facts `ValP`: the workers' scratch lines kept, the hole kept, nothing given to the runtime,
  the table built (`tb → tb'`, its new blocks not live before) and in place, every segment run
  (`SegRan`), the new live blocks the outputs' and the table's, handed out (`Handed`).
  `launch_pool_spec` derives it from `DrainSpecRaceFree` (`drain_in`) and the
  job's obligations, explicit and open: `JobSpecIn`, `UpToBlocks`, `Confined`, `RaceFree`, `CommuteUpTo` and
  the rest of the race-free side conditions, the pool's precondition at the call (`hpreJ`), the site's
  facts from the claims' effects (`hVal`, with `SegDone`'s invariance under `Same`);
- the call's blocks and `TABLE`'s bytes off the call's stack and the dispatch's shared bytes (`hBf`;
  the job writes only the outputs and the segments' own cells of them, `WorkerW`);
- the entry's address facts and precondition (`hLy`, `hpre0`), and what the dispatch keeps for the
  merge (`hK`, `LaunchKeep`: part (b)'s producer), the pool's memory none of it (`hPo`, `PoolOff`:
  `PoolSite`'s placement);
- the pool's environment: the pool's memory among what `c.E` may write (`hWpW`), `c.E` after the
  dispatch (`hEnv`): `DispatchEnv`'s pool field, ProofFinishLink;
- the join's writes (`PubSet`) none of the workers' kit's reads and read-only data (`hFoot`); the
  outputs and the segments' cells lie in the call's blocks (`hBf`) and the outputs' blocks are new,
  so the join keeps the segments' results (`SegRan.keep`). (The pool's memory lies in live blocks,
  `PoolLive`, so no hypothesis may put all live blocks off `PubSet`.)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Launch

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun (OutLen runBytes
  WorkerEnv WorkerW SegRan SegDone WalkKit cellAddr slot outBytes
  KitFixups)
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame SegRunPre)
open ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (WalkState Plan)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Runtime (LiveApart.of_kept GotSlots.of_sameOutside)

@[expose] public section

/-- **The site's facts of `drain`'s call on the segment worker's job** (`DispPost`'s `Val`), from
`m` to `m'`, the runtime from `σ` to `σ'`, the scratches from `lines` to `lines'`: the scratches'
lines kept and their bytes unchanged; the hole kept; nothing given to the runtime; the table built
from `tb` to some `tb'` (`TableStep`), in place, the blocks it built not live at `m`; each segment
`j < segs` run (`SegRan`, its output owning the blocks `bl j`, with as many bytecode counts as the
run's `Vec` at `cv`: `OutLen`), the new live blocks the outputs' and
the table's, each handed out; the outputs' blocks pairwise apart, within an output and between two.
Producer of the last: the drain's clause on the claims' kept blocks (`Pool.DrainKeepsClaims`, open),
`WorkerPost`'s within a claim. -/
def ValP [Kraken.Labels] (K : WalkKit GPow) (plan : Plan) (yp : WalkState GPow) (p : Prediction Arg)
    (bs : List Nat) (segs : Nat) (base cv : BitVec 64) (pg : Nat → BitVec 64) (T : Nat)
    (tb : Option GPowHdr) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (σ' : RtState)
    (lines' : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  lines' = lines ∧
    (∀ i < T, ∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q →
      m'.dmem.get? q = m.dmem.get? q) ∧
    HoleKept m m' ∧ NoGift σ σ' m ∧
    ∃ tb' : Option GPowHdr, TableStep tb tb' ∧ DlogTableAt σ' m'.dmem tb' ∧
      (∀ b ∈ tableNew tb tb', b ∉ σ.live) ∧
    ∃ bl : Nat → List Region, (∀ j < segs, SegRan K plan yp p bs j base pg (bl j) m'.dmem ∧
        ∀ k, WordAt m.dmem (cv + 16#64) 8 k → OutLen base j k m'.dmem) ∧
      (∀ b, b ∈ σ'.live ↔ b ∈ σ.live ∨ (∃ j < segs, b ∈ bl j) ∨ b ∈ tableNew tb tb') ∧
      (∀ b ∈ σ'.live, b ∉ σ.live → Handed 0 σ σ' (fun _ ↦ False) m m' b.1 b.2) ∧
      (∀ j < segs, ∀ b ∈ bl j, b ∉ σ.live ∧ b ∉ tableNew tb tb') ∧ Disjoint (outsBlocks bl segs)

end


/-! ## `drain`'s contract from the pool's -/

section
variable [Host] {rt : Runtime} {T : Nat} {cell : BitVec 64} {tbs : Nat → BitVec 64} {off : Nat}
  {job : Job} {w0 : Nat} {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
  {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {W R : Claim → BitVec 64 → Prop}
  {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop}
  {Free : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {Bf : BitVec 64 → Prop}
  {σ : RtState} {lines : Nat → BitVec 64 × Nat}

open ProverX64V3Clmul.Ntt.Transform (JobVal DrainIn) in
/-- **`drain`'s contract for an allocating job**: `Ntt.Transform.kit_drain` with the trampoline's
contract on claims from runtime states whose free memory is among `Fresh` (`JobSpecIn`) and any job
heap `H`, the memory the runtime could change at `drain`'s entry among `Fresh`. -/
theorem drain_in {Sd : Nat} {A Fresh : BitVec 64 → Prop} (hd : DrainSpecRaceFree rt Sd cell off)
    (hu : UpToBlocks eff Same B P)
    (hjob : JobSpecIn rt Sd T tbs off job cell Inv J Ready eff Same H Fresh)
    (hHR : HeapReads J H) (hcf : Confined eff W R cell) (hif : InvFrame Inv W) (hrf : ReadyFrame Ready W)
    (his : InvSame Same Inv) (hrs : ReadySame Same Ready) (hff : FreeFrame eff Inv Ready Free)
    (hrace : RaceFree W R A) (hat : AtomicWords A) (hcom : CommuteUpTo Same eff)
    (hBf : ∀ q, ¬ Bf q → (∀ c, ¬ W c q) ∧ ¬ Free q ∧ (∀ d, ¬ B d q) ∧ ¬ P q)
    (hcg : CellsGot T tbs off) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd T job cell 0 w0 m ∧ (DrainIn rt Sd T tbs off job Inv J Ready H Bf σ lines m ∧
        ∀ p, RtMem σ T lines m.dmem p → Fresh p))
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8) Bf rt σ
        T tbs off lines
        (JobVal T job.tasks eff Same Bf Free tbs off H (KeepsLiveJob rt Sd T tbs off job cell Inv J Ready eff Same H))
        m m') := by
  rintro m ⟨hpre, ⟨hinv, hall, hhp, hrt, htls, hoff, hsJ, hstk, hcnt⟩, hfr⟩
  refine (hd T job 0 w0 eff Same B P W R A Inv J Ready Free σ tbs lines H Fresh hu hjob hHR hcf
    hif hrf his hrs hff hrace hat hcom hcg m ⟨hpre, hinv, hall, hhp, hrt, htls, hoff, hsJ, hfr⟩).mono
    fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost⟩
  have hran := (ProverX64V3Clmul.Runtime.DrainPost.ranInOrder hu hcom hpost).1
  have hget := fun {q : BitVec 64} ↦ ProverX64V3Clmul.Runtime.DrainPost.get?_eq (q := q) hu hcf.1 hpost
  obtain ⟨⟨-, -, -, σ', lines', -, -, -, -, hst, hjh, hkeep, -⟩, hsv, hdf⟩ := hpost
  obtain ⟨cs, d, ht, hs, hso⟩ := hran
  refine ⟨hpc, hsp, hsv, hdf, σ', lines', hst, fun q hq ↦ ?_,
    ⟨cs, d, ht, hs, fun q hb hF hR ↦ hso q ?_⟩, hjh, hkeep⟩
  · obtain ⟨hW, hF, hB, hP⟩ := hBf q fun h ↦ hq (.inr (.inr (.inl h)))
    refine hget ?_ hF hW hB hP
    rintro (h | h | h)
    · exact hq (.inl h)
    · exact hq (.inr (.inl h))
    · exact hq (.inr (.inr (.inr h)))
  · rintro ((h | h | h) | h)
    · exact hstk q h hb
    · exact hcnt q h hb
    · exact hR h
    · exact hF h

end

public section

variable [Host] {c : Ctx}

/-- **Part (c), the pool's path**: from `Launch` (2006) with two threads or more, the machine stops
or reaches `Ran` (2131), the outputs' blocks added to the call's own; with what the merge needs
(`RanKept`). -/
theorem launch_pool (hp : Placed code c.k) {s t yp : WalkState GPow} {p : Prediction Arg}
    {n : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState}
    (hL : Launch c s t yp p n es' bl own σ tb st) (hLy : Layout c)
    (hpre0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    {ob : BitVec 64} {pg : Nat → BitVec 64}
    (hK : LaunchKeep c yp p n ob pg (c.es0 ++ es') bl own σ tb st.data.dmem)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads))
    {dc : DispCtx} (hFr : LaunchFrame c dc) (hrt : dc.rt = c.rt)
    {lines : Nat → BitVec 64 × Nat}
    (hI : HeadInv segK dc σ lines st.data) (hT2 : 2 ≤ dc.X.T) (hTlt : dc.X.T < 2 ^ 64)
    (hitW : WordAt st.data.dmem (dc.base + BitVec.ofNat 64 80) 8 dc.X.it.toNat)
    {Sd Sw : Nat} (hSd : Sd + drainFrame + 8 ≤ dc.S) (hSw : Sw + 8 ≤ dc.S)
    (hwake : FutexWakeSpec Sw)
    (hBf : ∀ q, InRegions (bl ++ own) q ∨ TableMem tb q →
      ¬ segK.Stk dc q ∧ ¬ dc.X.Shared lines st.data.dmem q)
    (hPo : PoolOff c (bl ++ own) st.data.dmem (PoolMem dc.X.p dc.X.wp dc.X.T st.data.dmem))
    {Kr : BitVec 64 → Prop}
    {KE : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop}
    {PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hdrain : CallOrStop AtStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd dc.X.T (segK.job dc (segmentCount n c.threads)) dc.X.cell 0 dc.X.w0 m ∧
        PreD σ lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        (fun q ↦ WorkerW yp p (Pass.bs n c.threads) ob 0 (segmentCount n c.threads) pg yp.1.pages q ∨
          TableMem tb q)
        dc.rt σ dc.X.T dc.X.tbs dc.X.off lines
        (ValP (SegWalk.Kit.workerKit Kr KE) c.plan yp p (Pass.bs n c.threads) (segmentCount n c.threads)
          ob (c.ra + 24#64) pg dc.X.T tb)
        m m'))
    (hpreD : ∀ st', AtDrain segK c.k dc (segmentCount n c.threads) Sd st.data st' →
      PreD σ lines st'.data)
    (hWpW : ∀ q, PoolMem dc.X.p dc.X.wp dc.X.T st.data.dmem q → c.E.writes c.m0 q)
    (hEnv : ∀ (σ' : RtState) (tb' : Option GPowHdr) (d' : DataMem), PoolAt dc.X.p dc.X.wp dc.X.T d' →
      Kept st.data.dmem d' → SameOutside st.data.dmem d' (fun q ↦ σ.own q ∨
        scratch c.m0 (c.S + segRunFrame) q ∨ InRegions (bl ++ own) q ∨ TableMem tb' q ∨
        PoolMem dc.X.p dc.X.wp dc.X.T st.data.dmem q ∨ (st.data.dmem.get? q).isNone) →
      (∀ q, σ'.own q → σ.own q ∨ (st.data.dmem.get? q).isNone) → (∀ b ∈ σ.live, b ∈ σ'.live) →
      LiveApart σ' d' → (∀ b ∈ σ'.live, b ∉ σ.live → ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
        (st.data.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone) →
      HoleKept (c.virt st.data.dmem) (c.virt d') →
      c.E.Ok σ' (c.virt d') c.threads ∧
        (∀ q, c.E.reads (c.virt d') q → c.E.reads (c.virt st.data.dmem) q) ∧
        (∀ b, c.E.needs (c.virt d') b → c.E.needs (c.virt st.data.dmem) b) ∧ DispOff c d')
    (hWpR : ∀ q, RoByte c q → ¬ PoolMem dc.X.p dc.X.wp dc.X.T st.data.dmem q)
    (hFoot : ∀ q, Kr q ∨ InRegions (SegWalk.Kit.workerKit Kr KE).ro q → ¬ PubSet segK dc st.data q)
    (hitRa : ¬ InRange c.ra runBytes dc.X.it) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ own' σ' tb', RanKept c s t yp p n es' bl own' σ' tb' st' ∧
        ∀ ob', WordAt st'.data.dmem (c.R + 536#64) 8 ob'.toNat →
          RanCounts c ob' (segmentCount n c.threads) st'.data.dmem) st := by
  obtain ⟨hbase, hstk⟩ := hFr
  have hb := hL.base
  have hso := hb.sofar
  have htb0 := hpre0.table.1
  have hob := hK.keep.out
  -- what the job writes: the call's blocks and `TABLE`'s memory
  have hWW : ∀ q, WorkerW yp p (Pass.bs n c.threads) ob 0 (segmentCount n c.threads) pg yp.1.pages q →
      InRegions (bl ++ own) q := fun q hq ↦ hK.workerW_in hq
  have hBf' : ∀ q, WorkerW yp p (Pass.bs n c.threads) ob 0 (segmentCount n c.threads) pg yp.1.pages q ∨
      TableMem tb q → ¬ segK.Stk dc q ∧ ¬ dc.X.Shared lines st.data.dmem q :=
    fun q hq ↦ hBf q (hq.imp_left (hWW q))
  have hf := hI.fr
  have hfsz : segK.fsz = 2464 := rfl
  have hR : dc.base + 16#64 = c.R := by rw [hbase]; exact BitVec.sub_add_cancel _ _
  have hn2 : 2 ≤ segmentCount n c.threads := by
    obtain ⟨v, hv, -⟩ := hL.pass
    exact (ProverAsm.Model.Segments.prep_segs hv.prep).1
  have hh := launch_head hL hbase hI hitW
  have hit0 : st.data.dmem.get? dc.X.it = some 0 := get?_of_word1 hI.pub.inTask
  refine Eventually.bind (head_stepT segH hp hh hn2) fun s1 h1 ↦ ?_
  rcases h1 with ⟨-, hTm⟩ | hpl
  · rw [Nat.mod_eq_of_lt hTlt] at hTm
    exact absurd hT2 (by omega)
  refine Eventually.bind (pool_drainT segD hp hh hSd hSw hwake hpl) fun s2 h2 ↦ ?_
  refine (pool_doneT segD hp hh hBf' hSd hdrain hpreD h2.1 h2.2.1 h2.2.2).mono fun s4 h4 ↦ ?_
  rcases h4 with hstop | ⟨σ', lines', hD⟩
  · exact .inl hstop
  refine .inr ?_
  obtain ⟨m, m', hV, hfin, hE⟩ := hD.eff
  obtain ⟨hl', hlk, hhole, hgift, tb', hstep, htw', htN, bl', hran, hlive, hnew, hfresh,
    hOd⟩ := hV
  subst lines'
  -- the shared bytes and the stack: mapped, none of the runtime's
  have pubM : ∀ q, PubSet segK dc st.data q → (st.data.dmem.get? q).isSome ∧ ¬ σ.own q ∧
      GotApart q 1 := fun q hq ↦ by
    rcases hq with hq | hq | hq | hq
    · subst hq
      exact ⟨by rw [hit0]; rfl, hI.pub.itOwn, hI.pub.itGot⟩
    · have hs := hf.frame_stk hq
      refine ⟨hI.stkMapped _ hs, hI.stkOwn _ hs, fun l hl i hi hin ↦ hI.stkGot l hl i hi ?_⟩
      have e : gotAddr l + BitVec.ofNat 64 i = q := by unfold InRange at hin; bv_omega
      rw [e]; exact hs
    · have hs : dc.X.Shared lines st.data.dmem q := .inl (.inl hq)
      exact ⟨hI.mapped q hs, (hI.own q hs).1, hI.got (.inr hq)⟩
    · have hs := (hf.out_stack hq).1
      refine ⟨hI.stkMapped _ hs, hI.stkOwn _ hs, fun l hl i hi hin ↦ hI.stkGot l hl i hi ?_⟩
      have e : gotAddr l + BitVec.ofNat 64 i = q := by unfold InRange at hin; bv_omega
      rw [e]; exact hs
  have pubStk : ∀ q, PubSet segK dc st.data q → q = dc.X.it ∨ segK.Stk dc q ∨
      (2 ≤ dc.X.T ∧ PoolMem dc.X.p dc.X.wp dc.X.T st.data.dmem q) := fun q hq ↦ by
    rcases hq with hq | hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl (hf.frame_stk hq))
    · exact .inr (.inr hq)
    · exact .inr (.inl (hf.out_stack hq).1)
  -- one call from the head's memory to the end's
  let G : BitVec 64 → Prop := fun q ↦ scratch c.m0 (c.S + segRunFrame) q ∨ InRegions (bl ++ own) q ∨
    TableMem tb' q ∨ PoolMem dc.X.p dc.X.wp dc.X.T st.data.dmem q
  let M : MachineData := { s4.data with dmem := st.data.dmem }
  have hk : Kept st.data.dmem s4.data.dmem := fun q hq ↦ hE.k3 q (hE.k2 q (hE.k1 q hq))
  have hsame : SameOutside st.data.dmem s4.data.dmem (fun q ↦ σ.own q ∨
      scratch c.m0 (c.S + segRunFrame) q ∨
      WorkerW yp p (Pass.bs n c.threads) ob 0 (segmentCount n c.threads) pg yp.1.pages q ∨
      TableMem tb' q ∨ PoolMem dc.X.p dc.X.wp dc.X.T st.data.dmem q ∨
      (st.data.dmem.get? q).isNone) := by
    intro q hq
    by_cases hqi : q = dc.X.it
    · subst hqi; rw [hE.it, hit0]
    by_cases hnst : segK.Stk dc q
    · -- the return address, which nothing writes
      obtain ⟨j, hj, e⟩ := LaunchFrame.ret_word ⟨hbase, hstk⟩ hnst fun h ↦ hq (.inr (.inl h))
      rw [e]
      exact frame_of_done hbase hI (fun q hq ↦ (hBf' q hq).1) hD.same.2 (by omega) (by omega)
    have hnp : ¬ PoolMem dc.X.p dc.X.wp dc.X.T st.data.dmem q :=
      fun h ↦ hq (.inr (.inr (.inr (.inr (.inl h)))))
    have hnpub : ¬ PubSet segK dc st.data q := fun h ↦ by
      rcases pubStk q h with h | h | h
      · exact hqi h
      · exact hnst h
      · exact hnp h.2
    rw [hE.s3 q hnpub, ← hE.s1 q hnpub]
    by_cases hln : ∃ i < dc.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q
    · obtain ⟨i, hi, hin⟩ := hln
      exact hlk i hi q hin
    refine hE.s2 q ?_
    rintro (hx | hx | hx | hx | hx)
    · exact hnst (hf.frame_stk (low_frame hf hx))
    · exact hnst (hf.out_stack hx).1
    · exact hnp ⟨hx.1, .inl hx.2⟩
    · rcases hx with hx | hx
      · exact hq (.inr (.inr (.inl hx)))
      · exact hq (.inr (.inr (.inr (.inl (tableMem_mono hstep hx)))))
    · rcases hx with hx | hx | hx
      · exact hq (.inl hx)
      · exact hq (.inr (.inr (.inr (.inr (.inr (isNone_of_kept hE.k1 hx))))))
      · exact hln hx
  have hsoC : SameOutside st.data.dmem s4.data.dmem
      (fun q ↦ σ.own q ∨ scratch M 0 q ∨ G q ∨ (st.data.dmem.get? q).isNone) := fun q hq ↦
    hsame q fun hx ↦ hq (by
      rcases hx with h | h | h | h | h | h
      · exact .inl h
      · exact .inr (.inr (.inl (.inl h)))
      · exact .inr (.inr (.inl (.inr (.inl (hWW q h)))))
      · exact .inr (.inr (.inl (.inr (.inr (.inl h)))))
      · exact .inr (.inr (.inl (.inr (.inr (.inr h)))))
      · exact .inr (.inr (.inr h)))
  have hgift' : ∀ q, σ'.own q → σ.own q ∨ (M.dmem.get? q).isNone := fun q hq ↦
    (hgift q hq).imp_right (isNone_of_kept hE.k1)
  obtain ⟨⟨hinv', hla', hgot'⟩, -⟩ := hE.step
  have hpostC : CallPost c.rt 0 σ σ' G M s4.data := by
    refine ⟨⟨fun _ _ ↦ rfl, hk⟩, ?_, LiveApart.of_kept hla' hE.k3, hsoC,
      fun q hq ↦ (hgift' q hq).imp_right .inl, ?_⟩
    · refine c.rt.inv_frame σ' _ _ (by rw [← hrt]; exact hinv') fun q hq ↦ hE.s3 q fun hpb ↦ ?_
      rcases hgift q hq with h | h
      · exact (pubM q hpb).2.1 h
      · exact not_isNone_of_isSome (hE.k1 q (pubM q hpb).1) h
    · exact GotSlots.of_sameOutside hgot' hE.s3 fun l hl i hi hpb ↦
        (pubM _ hpb).2.2 l hl i hi (inRange_self _)
  have hholeC : HoleKept M s4.data := fun q hq hn ↦ by
    have hn' : (st.data.dmem.get? q).isNone := hn
    have hnp : ¬ PubSet segK dc st.data q := fun h ↦ not_isNone_of_isSome (pubM q h).1 hn'
    have h2 := hhole q hq (by rw [hE.s1 q hnp]; exact hn')
    rw [hE.s3 q hnp]; exact h2
  have hRet : ∀ q, scratchRet M 0 q → segK.Stk dc q := fun q hq ↦ by
    have := hf.lo; have := hf.top; have := hf.f16
    have hb16 : (dc.base + 16#64).toNat = dc.base.toNat + 16 := hf.base_add (by omega)
    have hrm : rspOf M = dc.base + 16#64 := hD.rsp
    unfold scratchRet at hq
    rw [hrm, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero,
      ProverX64V3Clmul.Runtime.inRange_iff (by rw [hb16]; rw [hfsz] at *; omega),
      hb16] at hq
    rw [hf.stk_iff]
    rw [hfsz] at *
    omega
  -- the blocks the job handed out but the table's: the call's
  let nb : List Region := σ'.live.filter fun b ↦ decide (b ∉ σ.live ∧ b ∉ tableNew tb tb')
  have hnbN : ∀ b ∈ nb, b ∉ σ.live ∧ b ∉ tableNew tb tb' := fun b hb ↦
    of_decide_eq_true (List.mem_filter.mp hb).2
  have hliveC : ∀ x, x ∈ σ'.live ↔ x ∈ nb ∨ x ∈ σ.live ∨ x ∈ tableNew tb tb' := fun x ↦ by
    constructor
    · intro hx
      by_cases h1 : x ∈ σ.live
      · exact .inr (.inl h1)
      by_cases h2 : x ∈ tableNew tb tb'
      · exact .inr (.inr h2)
      exact .inl (List.mem_filter.mpr ⟨hx, decide_eq_true ⟨h1, h2⟩⟩)
    · rintro (h | h | h)
      · exact (List.mem_filter.mp h).1
      · exact (hlive x).2 (.inl h)
      · exact (hlive x).2 (.inr (.inr h))
  have hnewC : ∀ b ∈ σ'.live, b ∉ σ.live → Handed 0 σ σ' (fun _ ↦ False) M s4.data b.1 b.2 := by
    intro b hb hn
    have hH := hnew b hb hn
    refine ⟨fun i hi ↦ hE.k3 _ (hH.1 i hi), hH.2.1, fun i hi ↦ ?_⟩
    obtain ⟨hsrc, hno, -⟩ := hH.2.2 i hi
    have hsrc' : σ.own (b.1 + BitVec.ofNat 64 i) ∨
        (st.data.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone :=
      hsrc.elim .inl fun h ↦ h.elim (fun h' ↦ .inr (isNone_of_kept hE.k1 h')) False.elim
    refine ⟨hsrc'.elim .inl (.inr ∘ .inl), hno, fun hs ↦ ?_⟩
    have hst := hRet _ hs
    rcases hsrc' with h | h
    · exact hI.stkOwn _ hst h
    · exact not_isNone_of_isSome (hI.stkMapped _ hst) h
  -- `TABLE`'s memory the job leaves: `Launch`'s, or bytes of blocks it handed out
  have hT' : ∀ q, TableMem tb' q → TableMem tb q ∨ σ.own q ∨ (m.dmem.get? q).isNone := by
    rintro q (ht | ⟨g, e, x, hx, hin⟩)
    · exact .inl (.inl ht)
    by_cases hs : tb.isSome
    · exact .inl (.inr ⟨g, (hstep hs).symm.trans e, x, hx, hin⟩)
    have hxl := table_live htw' e hx
    have hxo : x ∉ σ.live := htN x (by rw [Option.not_isSome_iff_eq_none.mp hs, e]; exact hx)
    obtain ⟨hi, he⟩ := ProverX64V3Clmul.Execute.SegRun.Top.eq_add_of_inRange hin
    have h1 := ((hnew x hxl hxo).2.2 _ hi).1
    rw [he] at h1
    exact .inr (h1.elim .inl fun h ↦ h.elim .inr False.elim)
  have htb4 : DlogTableAt σ' s4.data.dmem tb' :=
    DlogTableAt.of_agree htw' hE.k3 fun q hq ↦ hE.s3 q fun hpb ↦ by
      rcases hT' q hq with hq | ho | hn
      · obtain ⟨h1, h2⟩ := hBf q (.inr hq)
        rcases pubStk q hpb with h | h | h
        · exact h2 (shared_it h)
        · exact h1 h
        · exact h2 (.inl (.inl h))
      · exact (pubM q hpb).2.1 ho
      · exact not_isNone_of_isSome (hE.k1 q (pubM q hpb).1) hn
  have hG : ∀ q, G q → Wable c (bl ++ own) q ∨ TableMem tb' q ∨
      PoolMem dc.X.p dc.X.wp dc.X.T st.data.dmem q := fun q hq ↦ by
    rcases hq with h | ⟨r, hr, hin⟩ | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨r, List.mem_append_right _ hr, hin⟩)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have hsc0 : ∀ q, scratch M 0 q → False := fun q hq ↦ by unfold scratch InRange at hq; omega
  obtain ⟨hpool', hreads, hneeds, hdo'⟩ := hEnv σ' tb' s4.data.dmem (hE.pool hT2).1 hk (fun q hq ↦
    hsoC q fun hx ↦ hq (by
      rcases hx with h | h | h | h
      · exact .inl h
      · exact (hsc0 q h).elim
      · rcases h with h | h | h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact .inr (.inr (.inr (.inr (.inr h))))))
    hgift' (fun b hb ↦ (hliveC b).2 (.inr (.inl hb))) hpostC.2.2.1
    (fun b hb hn i hi ↦ ((hnewC b hb hn).2.2 i hi).1.elim .inl fun h ↦ h.elim .inr False.elim) hholeC
  have hS := hso.callE (S' := 0) (G := G) (m := M) (m' := s4.data) rfl (fun q hq ↦ (hsc0 q hq).elim)
    hG hWpW htb0 hstep htb4 hpool' hreads hneeds hWpR hdo' hpostC hgift' hholeC hnewC hnbN htN hliveC
  -- a byte of the call's blocks is none of the join's writes
  have hpubB : ∀ q, InRegions (bl ++ own) q → ¬ PubSet segK dc st.data q := fun q hq hpb ↦ by
    obtain ⟨h1, h2⟩ := hBf q (.inl hq)
    rcases pubStk q hpb with h | h | h
    · exact h2 (shared_it h)
    · exact h1 h
    · exact h2 (.inl (.inl h))
  -- the segments' results, kept by the join
  have hran4 : ∀ j < segmentCount n c.threads,
      SegRan (SegWalk.Kit.workerKit Kr KE) c.plan yp p (Pass.bs n c.threads) j
      ob pg (bl' j) s4.data.dmem := fun j hj ↦ (hran j hj).1.keep fun q hq ↦ hE.s3 q fun hpb ↦ by
    unfold SegFoot at hq
    rcases hq with h | ⟨b, hb, hin⟩ | h | h | ⟨k, hk, hin⟩
    · exact hpubB q (hWW q (.inl ⟨j, Nat.zero_le _, hj, h⟩)) hpb
    · have hbl : b ∈ σ'.live := (hlive b).2 (.inr (.inl ⟨j, hj, hb⟩))
      have hbo : b ∉ σ.live := (hfresh j hj b hb).1
      obtain ⟨hi, he⟩ := ProverX64V3Clmul.Execute.SegRun.Top.eq_add_of_inRange hin
      have h1 := ((hnew b hbl hbo).2.2 _ hi).1
      rw [he] at h1
      rcases h1 with h1 | h1 | h1
      · exact (pubM q hpb).2.1 h1
      · exact not_isNone_of_isSome (hE.k1 q (pubM q hpb).1) h1
      · exact h1
    · exact hFoot q (.inl h) hpb
    · exact hFoot q (.inr h) hpb
    · obtain ⟨v, hv, hyp⟩ := hL.pass
      exact hpubB q (hK.cell_in (hv.owns_lt hyp hj hk) hin) hpb
  -- the outputs' counts are as many as the run's
  obtain ⟨kn, hkn⟩ := hK.runLen
  have hraO : (c.ra, runBytes) ∈ objRegions c := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hpubR : ∀ q, InRange c.ra runBytes q → ¬ PubSet segK dc st.data q := fun q hq hpb ↦ by
    rcases pubStk q hpb with h | h | h
    · exact hitRa (h ▸ hq)
    · exact (hso.obj_safe hLy hraO hq).2 (hstk _ h)
    · exact (hPo q h.2).2.1 ⟨_, List.mem_append_left _ hraO, hq⟩
  have hlen4 : ∀ j < segmentCount n c.threads, OutLen ob j kn s4.data.dmem := fun j hj ↦
    ((hran j hj).2 kn (hkn.of_agree fun i hi ↦ hE.s1 _ (hpubR _ (runLen_in hi)))).keep fun q hq ↦
      hE.s3 q (hpubB q (hWW q (.inl ⟨j, Nat.zero_le _, hj, hq⟩)))
  -- the frame's words, kept from the head
  have fw : ∀ {o v : Nat}, o + 8 ≤ 2448 → (o + 8 ≤ 16 ∨ 24 ≤ o) →
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 8 v →
      WordAt s4.data.dmem (c.R + BitVec.ofNat 64 o) 8 v := fun ho hlo' hw ↦
    hw.of_agree fun i hi ↦ by
      rw [add_add_ofNat]
      exact frame_of_done hbase hI (fun q hq ↦ (hBf' q hq).1) hD.same.2 (by omega) (by omega)
  have hsaved : Saved c s4.data.dmem := by
    obtain ⟨hs1, hs2⟩ := hb.saved
    refine ⟨fun i hi ↦ fw (by simp [savedRegs] at hi; omega) (by omega) (hs1 i hi), ?_⟩
    exact fw (o := 2440) (by decide) (by decide) hs2
  have hslots : ∃ it, HeadSlots c it s4.data.dmem := by
    obtain ⟨it0, h⟩ := hL.slots
    exact ⟨it0, ⟨fw (o := 8) (by decide) (by decide) h.ma, fw (o := 120) (by decide) (by decide) h.ra,
      fw (o := 272) (by decide) (by decide) h.la, fw (o := 320) (by decide) (by decide) h.res,
      fw (o := 440) (by decide) (by decide) h.pl, fw (o := 1016) (by decide) (by decide) h.plan8,
      fw (o := 760) (by decide) (by decide) h.plan16, fw (o := 752) (by decide) (by decide) h.plan40,
      fw (o := 1008) (by decide) (by decide) h.plan32, fw (o := 976) (by decide) (by decide) h.links,
      fw (o := 656) (by decide) (by decide) h.g, fw (o := 968) (by decide) (by decide) h.prog,
      fw (o := 1000) (by decide) (by decide) h.counts, fw (o := 992) (by decide) (by decide) h.rows,
      fw (o := 64) (by decide) (by decide) h.inTask, fw (o := 744) (by decide) (by decide) h.zero,
      fw (o := 984) (by decide) (by decide) h.mask, fw (o := 432) (by decide) (by decide) h.anon⟩⟩
  -- for the call's kit, which has the worker's kit's heap
  have hranK : ∀ j < segmentCount n c.threads, SegRan c.KS c.plan yp p (Pass.bs n c.threads) j
      ob pg (bl' j) s4.data.dmem := fun j hj ↦ (hran4 j hj).of_heap rfl
  -- the outputs and their blocks end below `2 ^ 64`: live blocks after the call (`LiveMapped`)
  have hblk : ∀ j < segmentCount n c.threads, ∀ b ∈ bl' j, b.1.toNat + b.2 < 2 ^ 64 :=
    fun j hj b hb ↦ (hla'.2.2 b ((hlive b).2 (.inr (.inl ⟨j, hj, hb⟩)))).2.2.2.2.2
  -- the dispatch's effect, for the merge
  have E : LaunchEff c yp p n ob pg bl own nb (PoolMem dc.X.p dc.X.wp dc.X.T st.data.dmem) σ tb
      st.data.dmem σ' tb' s4.data.dmem :=
    { kept := hk
      same := hsame
      frame := fun o ho hav ↦ frame_of_done hbase hI (fun q hq ↦ (hBf' q hq).1) hD.same.2 ho hav
      own := hgift'
      live := fun x hx ↦ (hliveC x).2 (.inr (.inl hx))
      fresh := fun x hx hn ↦ ⟨(hpostC.2.2.1.2.2 x hx).2.2.2.2.1, fun q hq ↦
        handed_src (hnewC x hx hn) hq⟩
      apart := hpostC.2.2.1
      nb := ⟨fun b hb ↦ ⟨(List.mem_filter.mp hb).1, (hnbN b hb).1⟩,
        List.Pairwise.filter _ hpostC.2.2.1.2.1⟩
      step := hstep
      table := htb4
      tableNew := htN }
  have hnbm : ∀ j < segmentCount n c.threads, ∀ b ∈ bl' j, b ∈ nb := fun j hj b hb ↦
    List.mem_filter.mpr ⟨(hlive b).2 (.inr (.inl ⟨j, hj, hb⟩)), decide_eq_true (hfresh j hj b hb)⟩
  have hsegs : RanSegs c yp p n ob pg bl' (own ++ nb) s4.data.dmem :=
    ⟨List.mem_append_left _ hob, fun j hj b hb ↦ List.mem_append_right _ (hnbm j hj b hb),
      (hla'.2.2 _ ((hliveC _).2 (.inr (.inl (hL.ownLive _ hob).1)))).2.2.2.2.2, hblk,
      fun j hj ↦ ⟨hranK j hj,
        (hranK j hj).fixups (workerKit_fixups c.KSreads c.KSentries) (hblk j hj)⟩⟩
  have hRK : RanKept c s t yp p n es' bl (own ++ nb) σ' tb' s4 := by
    refine ⟨⟨⟨⟨hD.pc, by rw [hD.rsp, hR]⟩, hD.df, hsaved, ?_⟩, hL.pass, hL.passE,
      hslots, ⟨ob, pg, bl', hsegs⟩, fun b hb ↦ ?_⟩, ob, pg, bl',
      (hD.regs (.rbx, .kept .rbx) (List.mem_singleton.mpr rfl)).trans hbx, hsegs,
      hK.ran hLy hpre0 hso E hPo hS hnbm (fun b hb ↦ ((hlive b).1 (List.mem_filter.mp hb).1).elim
        (fun h ↦ absurd h (hnbN b hb).1) fun h ↦ h.elim (fun ⟨j, hj, hb'⟩ ↦ ⟨j, hj, hb'⟩) fun h ↦
          absurd h (hnbN b hb).2) hOd⟩
    · rw [← List.append_assoc]; exact hS
    · rcases List.mem_append.mp hb with hb | hb
      · exact ⟨(hliveC b).2 (.inr (.inl (hL.ownLive b hb).1)), (hL.ownLive b hb).2⟩
      · have hbl := (List.mem_filter.mp hb).1
        exact ⟨hbl, (hla'.2.2 b hbl).2.2.2.2.1⟩
  exact ⟨_, _, _, hRK, ranCounts_of (hK.agree hLy hpre0 hso E hPo) hkn
    (fw (o := 536) (by decide) (by decide) hK.keep.outVec.2) hlen4⟩

#guard_axioms launch_pool

open ProverX64V3Clmul.Ntt.Transform (JobVal DrainIn) in
/-- **Part (c), the pool's path, from the pool's contract**: `launch_pool` with `drain`'s contract on
the segment worker's job from `DrainSpecRaceFree` (`drain_in`) and the job's obligations, each explicit
and open: the race-free side conditions (`hu` … `hcom`); the job's claims writing only the
outputs, the segments' own cells and `TABLE`'s memory (`hBfJ`); at `drain`'s call, the pool's
precondition on the job (`hpreJ`: the `Launch` cut lacks the worker's inputs);
the site's facts from the claims' effects (`hVal`: each segment run, the new live
blocks the outputs', handed out, from the claims in index order up to `Same`). -/
theorem launch_pool_spec (hp : Placed code c.k) {s t yp : WalkState GPow} {p : Prediction Arg}
    {n : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState}
    (hL : Launch c s t yp p n es' bl own σ tb st) (hLy : Layout c)
    (hpre0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    {ob : BitVec 64} {pg : Nat → BitVec 64}
    (hK : LaunchKeep c yp p n ob pg (c.es0 ++ es') bl own σ tb st.data.dmem)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads))
    {dc : DispCtx} (hFr : LaunchFrame c dc) (hrt : dc.rt = c.rt)
    {lines : Nat → BitVec 64 × Nat}
    (hI : HeadInv segK dc σ lines st.data) (hT2 : 2 ≤ dc.X.T) (hTlt : dc.X.T < 2 ^ 64)
    (hitW : WordAt st.data.dmem (dc.base + BitVec.ofNat 64 80) 8 dc.X.it.toNat)
    {Sd Sw : Nat} (hSd : Sd + drainFrame + 8 ≤ dc.S) (hSw : Sw + 8 ≤ dc.S)
    (hwake : FutexWakeSpec Sw) (hd : DrainSpecRaceFree dc.rt Sd dc.X.cell dc.X.off)
    (hcg : CellsGot dc.X.T dc.X.tbs dc.X.off)
    (hBf : ∀ q, InRegions (bl ++ own) q ∨ TableMem tb q →
      ¬ segK.Stk dc q ∧ ¬ dc.X.Shared lines st.data.dmem q)
    (hPo : PoolOff c (bl ++ own) st.data.dmem (PoolMem dc.X.p dc.X.wp dc.X.T st.data.dmem))
    {Kr : BitVec 64 → Prop}
    {KE : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop}
    {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
    {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {W R : Claim → BitVec 64 → Prop}
    {A : BitVec 64 → Prop} {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    {Ready : Claim → DataMem → Prop} {Free Fresh : BitVec 64 → Prop}
    {H : DataMem → List (BitVec 64 × Nat)}
    (hu : UpToBlocks eff Same B P)
    (hjob : JobSpecIn dc.rt Sd dc.X.T dc.X.tbs dc.X.off (segK.job dc (segmentCount n c.threads))
      dc.X.cell Inv J Ready eff Same H Fresh)
    (hHR : HeapReads J H) (hcf : Confined eff W R dc.X.cell) (hif : InvFrame Inv W)
    (hrf : ReadyFrame Ready W) (his : InvSame Same Inv) (hrs : ReadySame Same Ready)
    (hff : FreeFrame eff Inv Ready Free) (hrace : RaceFree W R A) (hat : AtomicWords A)
    (hcom : CommuteUpTo Same eff)
    (hBfJ : ∀ q, ¬ (WorkerW yp p (Pass.bs n c.threads) ob 0 (segmentCount n c.threads) pg yp.1.pages q ∨
        TableMem tb q) →
      (∀ c, ¬ W c q) ∧ ¬ Free q ∧ (∀ d, ¬ B d q) ∧ ¬ P q)
    (hpreJ : ∀ st', AtDrain segK c.k dc (segmentCount n c.threads) Sd st.data st' →
      DrainIn dc.rt Sd dc.X.T dc.X.tbs dc.X.off (segK.job dc (segmentCount n c.threads)) Inv J Ready H
        (fun q ↦ WorkerW yp p (Pass.bs n c.threads) ob 0 (segmentCount n c.threads) pg yp.1.pages q ∨
          TableMem tb q) σ lines st'.data ∧
      ∀ q, RtMem σ dc.X.T lines st'.data.dmem q → Fresh q)
    (hVal : ∀ σ' lines' m m', RtStep dc.rt dc.X.T dc.X.tbs dc.X.off σ lines σ' lines' m m' →
      JobVal dc.X.T (segK.job dc (segmentCount n c.threads)).tasks eff Same
        (fun q ↦ WorkerW yp p (Pass.bs n c.threads) ob 0 (segmentCount n c.threads) pg yp.1.pages q ∨
          TableMem tb q) Free dc.X.tbs dc.X.off H
        (KeepsLiveJob dc.rt Sd dc.X.T dc.X.tbs dc.X.off (segK.job dc (segmentCount n c.threads))
          dc.X.cell Inv J Ready eff Same H) σ lines σ' lines' m m' →
      ValP (SegWalk.Kit.workerKit Kr KE) c.plan yp p (Pass.bs n c.threads) (segmentCount n c.threads)
        ob (c.ra + 24#64) pg dc.X.T tb σ lines σ' lines' m m')
    (hWpW : ∀ q, PoolMem dc.X.p dc.X.wp dc.X.T st.data.dmem q → c.E.writes c.m0 q)
    (hEnv : ∀ (σ' : RtState) (tb' : Option GPowHdr) (d' : DataMem), PoolAt dc.X.p dc.X.wp dc.X.T d' →
      Kept st.data.dmem d' → SameOutside st.data.dmem d' (fun q ↦ σ.own q ∨
        scratch c.m0 (c.S + segRunFrame) q ∨ InRegions (bl ++ own) q ∨ TableMem tb' q ∨
        PoolMem dc.X.p dc.X.wp dc.X.T st.data.dmem q ∨ (st.data.dmem.get? q).isNone) →
      (∀ q, σ'.own q → σ.own q ∨ (st.data.dmem.get? q).isNone) → (∀ b ∈ σ.live, b ∈ σ'.live) →
      LiveApart σ' d' → (∀ b ∈ σ'.live, b ∉ σ.live → ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
        (st.data.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone) →
      HoleKept (c.virt st.data.dmem) (c.virt d') →
      c.E.Ok σ' (c.virt d') c.threads ∧
        (∀ q, c.E.reads (c.virt d') q → c.E.reads (c.virt st.data.dmem) q) ∧
        (∀ b, c.E.needs (c.virt d') b → c.E.needs (c.virt st.data.dmem) b) ∧ DispOff c d')
    (hWpR : ∀ q, RoByte c q → ¬ PoolMem dc.X.p dc.X.wp dc.X.T st.data.dmem q)
    (hFoot : ∀ q, Kr q ∨ InRegions (SegWalk.Kit.workerKit Kr KE).ro q → ¬ PubSet segK dc st.data q)
    (hitRa : ¬ InRange c.ra runBytes dc.X.it) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ own' σ' tb', RanKept c s t yp p n es' bl own' σ' tb' st' ∧
        ∀ ob', WordAt st'.data.dmem (c.R + 536#64) 8 ob'.toNat →
          RanCounts c ob' (segmentCount n c.threads) st'.data.dmem) st :=
  launch_pool hp hL hLy hpre0 hK hbx hFr hrt hI hT2 hTlt hitW hSd hSw hwake hBf hPo
    (PreD := fun _ _ m ↦ DrainIn dc.rt Sd dc.X.T dc.X.tbs dc.X.off (segK.job dc (segmentCount n c.threads))
        Inv J Ready H (fun q ↦ WorkerW yp p (Pass.bs n c.threads) ob 0 (segmentCount n c.threads) pg yp.1.pages q ∨
          TableMem tb q) σ lines m ∧
      ∀ q, RtMem σ dc.X.T lines m.dmem q → Fresh q)
    (fun m hm ↦ (drain_in (w0 := dc.X.w0) (σ := σ) (lines := lines) hd hu hjob hHR hcf hif hrf his hrs
        hff hrace hat hcom hBfJ hcg m hm).mono fun _ h ↦ h.imp_left (by
      rintro ⟨hpc, hsp, hsv, hdf, σ', lines', hst, hso, hjv⟩
      exact ⟨hpc, hsp, hsv, hdf, σ', lines', hst, hso, hVal σ' lines' m _ hst hjv⟩))
    hpreJ hWpW hEnv hWpR hFoot hitRa

#guard_axioms launch_pool_spec

end

end ProverX64V3Clmul.Execute.SegRun.Launch
