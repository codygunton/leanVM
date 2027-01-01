module

public import ProverAsm.Contract.Prove.Handoff.FromEntry
public import ProverAsm.Contract.Prove.Handoff.Retained
public import ProverAsm.Contract.Prove.Handoff.RunsProgAt
public import ProverAsm.Contract.Prove.PublishToExecution
import ProverAsm.Contract.Prove.Handoff.RetainedAll
import ProverAsm.Contract.Prove.ReadyVocab
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Contract.Prove.WarmRestart
import ProverAsm.Heavy

/-!
# The ready state at 118 in the actual run, and the memory that the process keeps from there

`packets_retained_all` takes the ready state at 118 with a safe memory `M`. Here they come from `prove_execution`'s entry in `cpu::prove`'s run:

- `ReadyFrom`: the ready state with the memory `M`, `M` safe, and where its bytes come from: at `cpu::prove`'s entry each was the runtime's, unmapped, in a live block, or one that
  the call may write (`src`), and so are the bytes that the heap has or can get (`heap`);
- `At118At.quiet_mem`: the walk from the entry to 118 leaves the ready state's memory and the statics alone;
- `ReadyState.workersOff`: the thread-locals of the pool's workers are none of the image's statics (`WorkersOff`);
- `ReadyState.offStatics`: the ready state holds less memory, without the image's statics;
- `SharedEntry.heap118`: the heap at 118 comes from the bytes that the run from `cpu::prove`'s entry may write or give to the heap;
- **`SharedEntry.ready118`**: `ReadyFrom` at 118. The memory is that of the entry's shared state, without the statics;
- `BuildFrom`, **`SharedEntry.build118`**: at 118 the bytes that the run from `cpu::prove`'s entry may not change are as there, `TABLE` is as `bounded_dlog` leaves it, off the ready
  state's memory, and none of its blocks is one that the build or the trace's drop frees;
- `RetainedWith`, **`prove_execution_retained_blocks`**: the same with blocks that `prove_execution`'s entry has as at `cpu::prove`'s, such as the caller's own: they are so at 118, off the ready
  state's memory, and the build and the trace's drop do not hand them back;
- **`prove_execution_retained`**: `prove_execution_packets` with `RetainedCuts` for that memory. It has no condition on the state at 118.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Shim.ProveExec (hF headPre_of headRepr_run scratch_ret frame_in)
open ProverX64V3Clmul.DispKit (Runs)
open LeanVM LeanVM.Prover

@[expose] public section

/-- **The workers' thread-locals are off the image's statics**: for each pool that the memory `d` shows, `SCRATCH`, `WORKER_ID` and the words that a thread's start writes, of each
worker but the dispatcher. It speaks of addresses only. -/
def WorkersOff [Kraken.Labels] (σ : RtState) (tb : BitVec 64) (tlsOff : Nat) (d : DataMem) : Prop :=
  ∀ T pool wp (sc : Scratches), sc.tbs 0 = tb → sc.off = tlsOff → PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc d →
    ∀ i, 0 < i → i < T → ∀ q, TlsByte sc i q → ¬ InRegions proveImageAll.writable q

/-- **The ready state at `m` with the memory `M`**, which is safe, and whose bytes come from the state `m0` with the runtime at `σ0`: each was the runtime's, unmapped, in a live
block, or in `Z`, what the call from `m0` may write. `heap`: so are the bytes that the heap has or can get at `m`. -/
structure ReadyFrom [Kraken.Labels] (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat) (M : BitVec 64 → Prop)
    (m : MachineData) : Prop where
  ready : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem
  safe : MemSafe proveImageAll σ M
  src : ∀ q, M q → HeapByte Z σ0 m0 q
  heap : ∀ q, SrcByte σ m q → HeapByte Z σ0 m0 q

/-- **What else the run from `cpu::prove`'s entry `m0` gives at the build's start `m`**, for the ready state's memory `M` and `TABLE`'s blocks `t`:

- `same`, `code`: a byte that the call from `m0` may neither write nor give to the heap is as at `m0`, and none of the stack and the frame;
- `live`: the live blocks are mapped and apart;
- `table`, `tableOff`, `apart`: `bounded_dlog`'s `TABLE`, built or not, data memory off the runtime and the GOT slots, off `M` and off the statics that the calls share;
- `blocks`: the build and the trace's drop hand none of its blocks back. -/
structure BuildFrom [Kraken.Labels] (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (S : Nat) (σ : RtState) (tb : BitVec 64) (M : BitVec 64 → Prop)
    (t : Option ProverX64V3Clmul.Hints.GPowHdr) (a : BuildArgs) (m : MachineData) : Prop where
  same : ∀ q, ¬ HeapByte Z σ0 m0 q → m.dmem.get? q = m0.dmem.get? q
  code : ∀ q, InRange (frameRegion S m).1 (frameRegion S m).2 q → HeapByte Z σ0 m0 q
  table : ProverX64V3Clmul.Hints.DlogTableAt σ m.dmem t
  live : LiveApart σ m.dmem
  tableOff : ∀ p, ProverX64V3Clmul.Hints.TableMem t p → (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ GotApart p 1
  apart : ∀ p, ProverX64V3Clmul.Hints.TableMem t p → ¬ M p ∧ ¬ StatByte tb p
  blocks : ∀ h, t = some h → ∀ b ∈ h.blocks ProverAsm.Model.Hints.babyTable, b ∉ buildFreed a m

/-- **The blocks `Bs` at the build's start `m`**, for the ready state's memory `M`: each is live, the build and the trace's drop do not hand it back, and it has no byte of `M` and the bytes of
`m0`. -/
def BlocksFrom [Kraken.Labels] (Bs : HeapBlock → Prop) (m0 : MachineData) (σ : RtState) (M : BitVec 64 → Prop) (a : BuildArgs) (m : MachineData) : Prop :=
  ∀ c, Bs c → c ∈ σ.live ∧ c ∉ buildFreed a m ∧ ∀ q, InRange c.1 c.2 q → ¬ M q ∧ m.dmem.get? q = m0.dmem.get? q

end

public section

section
variable [Kraken.Labels] {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {M : BitVec 64 → Prop} {d : DataMem}

/-- **The workers' thread-locals are off the image's statics**, in a ready state whose memory `M` has no byte of `TABLE` (`hT`). -/
theorem ReadyState.workersOff (h : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M d)
    (hT : ∀ q, M q → ¬ InRange (addrOf ProverX64V3Clmul.Hints.tableLabel) ProverX64V3Clmul.Hints.tableBytes q) : WorkersOff σ tb tlsOff d := by
  intro T pool wp sc _ ho hr i i0 hi q hq ⟨r, hm, hx⟩
  have h2 : 2 ≤ T := by omega
  rcases h.pool with hc | ⟨T', p', wp', sc', e1, e2, h3, h5, h4⟩
  · exact absurd (hc.threads 1 Nat.one_pos) ((hr.2.2.2.1 h2).2.1 1 Nat.one_pos h2)
  obtain ⟨rfl, rfl, rfl, eo, hs⟩ := PoolNames.unique hr ho (⟨e1, e2, h3, h5, h4⟩ : PoolNames σ tb _ tlsOff M d T' p' wp' sc') h2
  have hq' : TlsByte sc' i q := by
    unfold TlsByte ThreadWord at hq ⊢
    rwa [(hs i hi).1, eo]
  obtain ⟨hM, hS⟩ := h4 q (hq'.elim (fun hx ↦ .inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hx⟩)) fun hx ↦ .inr (.inr (.inl ⟨i, hi, hx⟩)))
  have hw : ¬ SetupStatic tb q := e1 ▸ (h5 h2).words i i0 hi q hq'
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
  rcases statics_shared l hl with hl | hl | rfl | rfl | rfl
  · exact hS (.inr (.inl ⟨l, hl, hx⟩))
  · exact hw (.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩), hx⟩)
  · exact hw (.inl ⟨(addrOf statxStateLabel, 1), by simp [topoStatics], hx⟩)
  · exact hw (.inl ⟨(addrOf hrkOsFunctions, 8), by simp [topoStatics, hrkOsFunctions], hx⟩)
  · exact hT q hM hx

/-- **The ready state holds its memory without the image's statics**, if the workers' thread-locals are off these: all else that it holds is in live blocks or in the dispatcher's
thread-locals. -/
theorem ReadyState.offStatics (h : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M d) (hl : ImageLink proveImageAll tb) (ho : ScratchDtpoff tlsOff)
    (himg : ∀ r ∈ imageList tb, ∀ q, InRange r.1 r.2 q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) (hw : WorkersOff σ tb tlsOff d) :
    ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff (fun q ↦ M q ∧ ¬ InRegions proveImageAll.writable q) d := by
  have live : ∀ {b : BitVec 64 × Nat} {q}, b ∈ σ.live → InRange b.1 b.2 q → ¬ InRegions proveImageAll.writable q := fun hb hq ⟨r, hr, hx⟩ ↦
    himg r (List.mem_append_left _ (List.mem_append_right _ hr)) _ hx _ hb hq
  have cell : ∀ {c : BitVec 64 × Nat} {q}, c ∈ proveImageAll.cells tb → InRange c.1 c.2 q → ¬ InRegions proveImageAll.writable q := fun hc hq ⟨r, hr, hx⟩ ↦
    hl.cellsOff r (List.mem_append_right _ hr) _ hc _ hx hq
  have own : ∀ {q}, OwnThread tb (tb + addrOf workerIdDtpoffLabel) tlsOff q → ¬ InRegions proveImageAll.writable q := fun hq ↦
    let ⟨_, hc, hx⟩ := ownThread_cell proveImageAll_statics ho hq
    cell hc hx
  exact { h with
    pool := by
      rcases h.pool with hc | ⟨T, pool, wp, sc, e1, e2, hr, hpl, hin⟩
      · obtain ⟨line, h1, h2⟩ := hc.scratch
        exact .inl { hc with
          scratch := ⟨line, h1, fun p hp ↦ ⟨⟨(h2 p hp).1, live ((h1 0 Nat.one_pos).2.1 (line_ne hp)) hp⟩, (h2 p hp).2⟩⟩ }
      · refine .inr ⟨T, pool, wp, sc, e1, e2, hr, hpl, fun p hp ↦ ⟨⟨(hin p hp).1, ?_⟩, (hin p hp).2⟩⟩
        rcases warmMem_kind hr h.tables (.inl hp) with ⟨b, hb, hx⟩ | ⟨i, hi, hx⟩ | ⟨r, hc, hx⟩
        · exact live hb hx
        · rcases Nat.eq_zero_or_pos i with rfl | h0
          · unfold TlsByte ThreadWord at hx
            rw [e1, e2] at hx
            exact own (hx.imp_right fun hx ↦ .inl (hx.resolve_right fun h ↦ absurd h.1 (Nat.lt_irrefl 0)))
          · exact hw T pool wp sc e1 e2 hr i h0 hi p hx
        · rw [e1] at hc
          exact cell hc hx
    tablesMem := fun p hp ↦ ⟨h.tablesMem p hp, let ⟨_, hb, hx⟩ := hp; live (gPow_live h.tables hb) hx⟩
    thread := fun p hp ↦ ⟨h.thread p hp, own hp⟩ }

end

variable [Host] {Block : Type} {cold : Option Nat} {rt : Runtime} {Z : BitVec 64 → Prop} {σ0 σs σ σ1 : RtState} {m0 ms mx me d m1 : MachineData} {H : BitVec 64 → Prop}
  {HS : HoldSet} {S S' T : Nat} {tb cell pool wp : BitVec 64} {off n unit : Nat} {sc : Scratches} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
  {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks} {ρ : Nat}

/-- **The walk from `prove_execution`'s entry to 118 leaves the shared memory alone** (`Quiet`): bytes `X` of data memory that are not the runtime's and off the call's stack. -/
theorem At118At.quiet_mem [CallShape] {X : BitVec 64 → Prop} (h1 : At118At cold rt HS me (S + 8) σ T pool wp cell tb sc mx d σ1 m1)
    (h : ProveExecutionFreedPre callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hX : ∀ q, X q → (mx.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet mx (S + hF.P + 8) q) : Quiet σ σ1 mx.dmem m1.dmem X := by
  obtain ⟨_, _, hh, -, -⟩ := headPre_of (headRepr_run Block) h
  have hd : ∀ {q}, X q → (d.dmem.get? q).isSome := fun {q} hq ↦ by
    rw [h1.head.same q fun hx ↦ (hX q hq).2.2 (scratch_ret (frame_in hh.run hx))]
    exact (hX q hq).1
  obtain ⟨bs, ⟨-, hrt, hkeep, -⟩, hgift, hthr, -, -, -, -, hfresh, hleft, -⟩ := id h1.layout
  exact {
    threads := hthr
    live := hrt.2.1
    same := fun q hq ↦ h1.kept_byte hh (hX q hq).1 (hX q hq).2.1 (hX q hq).2.2
    own := fun q hq hx ↦ (hgift q hx).elim (hX q hq).2.1 (ProverAsm.Runtime.not_none_of_some (hd hq))
    keep := fun b hb _ ↦ hkeep b hb
    new := fun b hb ↦ (hleft.live b hb).imp_right fun hb ⟨q, hq, hin⟩ ↦ by
      obtain ⟨i, hi, rfl⟩ := range_offset hin
      rcases ((hfresh b hb).1.2.2 i hi).1 with h | h | h
      · exact (hX _ hq).2.1 h
      · exact ProverAsm.Runtime.not_none_of_some (hd hq) h
      · exact h }

/-- **A byte that the call from `cpu::prove`'s entry `m0` may neither write nor give to the heap** is at 118 as at `m0`, and the heap neither has nor can get it. -/
theorem SharedEntry.away118 [CallShape] {cell' : BitVec 64}
    (h : SharedEntry (runRepr Block) rt tb cell' off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (h1 : At118At cold rt HS me (S + 8) σ T pool wp cell tb sc mx d σ1 m1) {q : BitVec 64} (hn : ¬ HeapByte Z σ0 m0 q) :
    m1.dmem.get? q = m0.dmem.get? q ∧ ¬ SrcByte σ1 m1 q := by
  obtain ⟨hm, ho, hl⟩ := h.2.2.2.1.1.offHeap fun hx ↦ hn hx.heap
  have Q := h1.quiet_mem (X := (· = q)) h.1 fun p hp ↦ by
    subst hp
    exact ⟨hm, ho, fun hx ↦ hn (h.2.2.2.1.2 p (.inl hx))⟩
  refine ⟨(Q.same q rfl).trans (h.2.2.2.1.1.same q hn), ?_⟩
  rintro (hq | hq | ⟨b, hb, hx⟩)
  · exact Q.own q rfl hq
  · rw [Q.same q rfl] at hq
    exact ProverAsm.Runtime.not_none_of_some hm hq
  · exact (Q.new b hb).elim (fun hb ↦ hl b hb hx) fun hn ↦ hn ⟨q, rfl, hx⟩

/-- **Where the heap at 118 comes from**: each byte that is the runtime's, unmapped or in a live block there was so at `cpu::prove`'s entry `m0`, or is one that the call may write. -/
theorem SharedEntry.heap118 [CallShape] {cell' : BitVec 64}
    (h : SharedEntry (runRepr Block) rt tb cell' off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (h1 : At118At cold rt HS me (S + 8) σ T pool wp cell tb sc mx d σ1 m1) : ∀ q, SrcByte σ1 m1 q → HeapByte Z σ0 m0 q := fun _ hq ↦
  by_contra fun hn ↦ (h.away118 h1 hn).2 hq

/-- **The ready state at 118 in `cpu::prove`'s run from `m0`, with `TABLE`**, for each state that the walk from `prove_execution`'s entry reaches. `himg`, `hZ`: the image at `m0`, and
that the call writes no byte that it fixes. `I`: the image at 118. -/
theorem SharedEntry.table118 [CallShape]
    (h : SharedEntry (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q)
    (h1 : At118At cold rt HS me (S + 8) σ T pool wp cell tb sc mx d σ1 m1) (I : WideImage S' σ1 tb off m1) :
    ∃ M t, ReadyFrom Z σ0 m0 σ1 tb off M m1 ∧ (∀ q, M q → H q) ∧ ProverX64V3Clmul.Hints.DlogTableAt σ1 m1.dmem t ∧
      (∀ p, ProverX64V3Clmul.Hints.TableMem t p → (m1.dmem.get? p).isSome ∧ ¬ σ1.own p ∧ GotApart p 1) ∧
      ∀ p, ProverX64V3Clmul.Hints.TableMem t p → H p ∧ ¬ M p ∧ ¬ StatByte tb p := by
  have hsh : (readyVocab tb (tb + addrOf workerIdDtpoffLabel) off σs ms).Sh.At σ mx.dmem H := h.2.1.1
  obtain ⟨M, t, hv, hH⟩ := vocab_iff.1 hsh
  have hin : ∀ {q}, M q ∨ StatByte tb q → H q := fun hq ↦ (hH _).2 (.inl hq)
  have hq := h1.quiet_mem (X := fun q ↦ M q ∨ StatByte tb q) h.1 fun q hq ↦ ⟨(hv.off q hq).1, (hv.off q hq).2.1, (h.2.1.2 q (.inl (hin hq))).1⟩
  have hsrc : ∀ q, M q → HeapByte Z σ0 m0 q := fun q hM ↦ h.2.2.2.2.2 q (.inl (hin (.inl hM)))
  have hr := hv.ready.step hq (fun _ ↦ Iff.rfl) rfl
  have hT : ∀ {q}, ProverX64V3Clmul.Hints.TableMem t q → H q := fun hq ↦ (hH _).2 (.inr hq)
  obtain ⟨t', ht, he, ho⟩ := table_of_quiet hv.table hv.tableOff
    (h1.quiet_mem h.1 fun q hq ↦ ⟨(hv.tableOff q hq).1, (hv.tableOff q hq).2.1, (h.2.1.2 q (.inl (hT hq))).1⟩)
  refine ⟨_, t', ⟨hr.offStatics I.link I.loader.scratch (fun r hr q hx ↦ ((I.image r hr).2 q hx).2) (hr.workersOff fun q hM hx ↦ hv.apart q (.inl hM) (.inl hx)), fun q hM ↦
    ⟨hq.own q (.inl hM.1), (hv.off q (.inl hM.1)).2.2, fun ⟨r, hr, hx⟩ ↦ ?_⟩, fun q hM ↦ hsrc q hM.1, h.heap118 h1⟩, fun q hM ↦ hin (.inl hM.1), ht, ho, fun q hq ↦
    have hq := (he q).1 hq
    ⟨hT hq, fun hM ↦ hv.apart q (.inl hM.1) hq, fun hs ↦ hv.apart q (.inr hs) hq⟩⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact fixed_new himg.held hZ (hsrc q hM.1) ⟨r, hr, hx⟩
  · exact hM.2 ⟨r, hr, hx⟩

/-- **A pool that is set up at the start `ms` of the shared memory is set up at 118.** -/
theorem SharedEntry.pool118 [CallShape] {cell' : BitVec 64}
    (h : SharedEntry (runRepr Block) rt tb cell' off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (h1 : At118At cold rt HS me (S + 8) σ T pool wp cell tb sc mx d σ1 m1) (hu : ¬ PoolUninit ms.dmem) : ¬ PoolUninit m1.dmem := fun hx ↦ by
  obtain ⟨M, t, hv, hH⟩ := vocab_iff.1 (show (readyVocab tb cell' off σs ms).Sh.At σ mx.dmem H from h.2.1.1)
  have hp : ∀ q, InRange (addrOf poolLabel) 16 q → StatByte tb q := fun q hq ↦ stat_ready (l := (poolLabel, 16)) (by decide +kernel) hq
  have Q := h1.quiet_mem (X := InRange (addrOf poolLabel) 16) h.1 fun q hq ↦
    ⟨(hv.off q (.inr (hp q hq))).1, (hv.off q (.inr (hp q hq))).2.1, (h.2.1.2 q (.inl ((hH q).2 (.inl (.inr (hp q hq)))))).1⟩
  refine (hv.thr.2 hu).2 (WordAt.of_agree hx fun i hi ↦ ?_)
  rw [ProverAsm.Runtime.add_ofNat_add]
  exact (Q.same _ (inRange_add (by show 8 + i < 16; omega))).symm

/-- **The ready state at 118** in `cpu::prove`'s run. -/
theorem SharedEntry.ready118 [CallShape]
    (h : SharedEntry (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q)
    (h1 : At118At cold rt HS me (S + 8) σ T pool wp cell tb sc mx d σ1 m1) (I : WideImage S' σ1 tb off m1) :
    ∃ M, ReadyFrom Z σ0 m0 σ1 tb off M m1 :=
  let ⟨M, _, hM, _⟩ := h.table118 himg hZ h1 I
  ⟨M, hM⟩

/-- **The ready state at 118 with `BuildFrom`** in `cpu::prove`'s run. `hf`: the build and the trace's drop free blocks of the run and of the lanes only.
`hk`: the blocks `Bs` at `prove_execution`'s entry. -/
theorem SharedEntry.build118 [CallShape] {a : BuildArgs} {Bs : HeapBlock → Prop}
    (h : SharedEntry (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q)
    (h1 : At118At cold rt HS me (S + 8) σ T pool wp cell tb sc mx d σ1 m1) (I : WideImage S' σ1 tb off m1) (hf : ∀ b ∈ buildFreed a m1, b ∈ ebl ++ kbl)
    (hk : BlocksAt Bs m0 (S + hF.P + 8) σ H (ebl ++ kbl) mx) :
    ∃ M t, ReadyFrom Z σ0 m0 σ1 tb off M m1 ∧ BuildFrom Z σ0 m0 (S + 8) σ1 tb M t a m1 ∧ BlocksFrom Bs m0 σ1 M a m1 := by
  obtain ⟨M, t, hM, hMH, ht, ho, ha⟩ := h.table118 himg hZ h1 I
  have hla : LiveApart σ1 m1.dmem := by
    obtain ⟨_, ⟨-, hr, -⟩, -⟩ := id h1.layout
    exact hr.2.1
  refine ⟨M, t, hM, ⟨fun q hq ↦ (h.away118 h1 hq).1, fun q hq ↦ h.2.2.2.1.2 q (.inl ?_), ht, hla, ho, fun p hp ↦ (ha p hp).2, fun g hg b hb hx ↦ ?_⟩, fun c hc ↦ ?_⟩
  · obtain ⟨_, ⟨e, -⟩, -⟩ := id h1.layout
    have e1 : rspOf m1 - BitVec.ofNat 64 (S + 8) = rspOf mx - BitVec.ofNat 64 (S + hF.P + 8) := by
      rw [e, h1.head.rsp, show S + hF.P + 8 = hF.P + (S + 8) by omega, BitVec.ofNat_add hF.P]
      exact sub_sub _ _ _
    unfold frameRegion at hq
    unfold scratchRet
    rw [← e1]
    exact inRange_le hq (show S + 8 + 2888 ≤ S + hF.P + 8 + 8 by have : hF.P = 2936 := rfl; omega)
  · subst hg
    obtain ⟨-, -, -, -, -, hT⟩ := id ht
    have hl : b ∈ σ1.live := (hT.2.2.1 b hb).1
    have h0 := inRange_self (a := b.1) (hla.2.2 b hl).2.2.2.2.1
    exact h.2.2.1 b (by rw [List.append_assoc]; exact List.mem_append_right _ (hf b hx)) ⟨_, (ha _ (.inr ⟨g, rfl, b, hb, h0⟩)).1, h0⟩
  · obtain ⟨k1, k2, k3, k4⟩ := hk c hc
    have hla0 : LiveApart σ mx.dmem := h.1.1.1.2.2.1
    have Q := h1.quiet_mem (X := InRange c.1 c.2) h.1 fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact ⟨(hla0.2.2 c k1).1 i hi, hla0.1 c k1 i hi, (k4 _ hq).1⟩
    have h0 := inRange_self (a := c.1) (hla0.2.2 c k1).2.2.2.2.1
    exact ⟨Q.keep c k1 ⟨_, h0, h0⟩, fun hx ↦ k3 (hf c hx), fun q hq ↦ ⟨fun hx ↦ k2 ⟨q, hMH q hx, hq⟩, (Q.same q hq).trans (k4 q hq).2⟩⟩

end

#guard_axioms ReadyState.workersOff
#guard_axioms ReadyState.offStatics
#guard_axioms SharedEntry.ready118
#guard_axioms SharedEntry.build118

end ProverAsm.Contract.Prove.EntryImage

namespace ProverAsm.Contract.Prove.Handoff

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Shim.ProveExec (hF)
open ProverX64V3Clmul.DispKit (Runs eventually_runsBy)
open NativeRustc.ElfWitness (Sizes FlatSec)

@[expose] public section

/-- **`PacketCuts`, and `RetainedCuts` for the memory `M` of the ready state at the build's start `m`** (`ReadyFrom`, from `cpu::prove`'s entry `m0`), with what
the build uses there beside `Entry` (`BuildRest`), and what else the run from `m0` gives there (`BuildFrom`), for `TABLE`'s blocks `t`. `cut` is reached from `m`. -/
def RetainedFromOf [Host] (Ep : MachineState → Prop) (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (rt : Runtime) (S k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
    (x : ProverAsm.Statement.Input) (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (cut : MachineState) : Prop :=
  (PacketCutsOf Ep rt S k σ tb tlsOff x pi hold a m cut ∧ Runs Host.exe ⟨m, Host.addrOf (k + 118)⟩ cut) ∧ BuildRest S σ tb tlsOff a m ∧
    ∃ M t, ReadyFrom Z σ0 m0 σ tb tlsOff M m ∧ BuildFrom Z σ0 m0 S σ tb M t a m ∧ RetainedCutsOf Ep rt S k σ M tb tlsOff x pi hold a m cut

/-- **`RetainedFromOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev RetainedFrom [Host] (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (rt : Runtime) (S k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
    (x : ProverAsm.Statement.Input) (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (cut : MachineState) : Prop :=
  RetainedFromOf (ProverX64V3Clmul.DispKit.PoolStopFrom tb tlsOff ⟨m, Host.addrOf (k + 118)⟩) Z σ0 m0 rt S k σ tb tlsOff x pi hold a m cut

/-- **`RetainedFrom` with the blocks `Bs`** at the build's start (`BlocksFrom`), for the same memory `M`. -/
def RetainedWithOf [Host] (Ep : MachineState → Prop) (Bs : HeapBlock → Prop) (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (rt : Runtime) (S k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
    (x : ProverAsm.Statement.Input) (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (cut : MachineState) : Prop :=
  (PacketCutsOf Ep rt S k σ tb tlsOff x pi hold a m cut ∧ Runs Host.exe ⟨m, Host.addrOf (k + 118)⟩ cut) ∧ BuildRest S σ tb tlsOff a m ∧
    ∃ M t, ReadyFrom Z σ0 m0 σ tb tlsOff M m ∧ BuildFrom Z σ0 m0 S σ tb M t a m ∧ BlocksFrom Bs m0 σ M a m ∧
      RetainedCutsOf Ep rt S k σ M tb tlsOff x pi hold a m cut

/-- **`RetainedWithOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev RetainedWith [Host] (Bs : HeapBlock → Prop) (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (rt : Runtime) (S k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
    (x : ProverAsm.Statement.Input) (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (cut : MachineState) : Prop :=
  RetainedWithOf (ProverX64V3Clmul.DispKit.PoolStopFrom tb tlsOff ⟨m, Host.addrOf (k + 118)⟩) Bs Z σ0 m0 rt S k σ tb tlsOff x pi hold a m cut

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- A run that surely ends in `N` reaches the state where it ends. -/
theorem reached {N : MachineState → Prop} {s : MachineState} (h : Eventually (step1 Host.exe) N s) :
    Eventually (step1 Host.exe) (fun st ↦ N st ∧ Runs Host.exe s st) s := eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h

/-- The trusted contract of `POOL`'s setup at the stack of the build's dispatch. -/
theorem pool_at_build (B : ProveLibraryDf b.rt b.S Sw So tb cell off) : PoolInitSpec b.rt (b.rt.budget + 8) tb off := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := contracts_up B.contracts.1 (Nat.le_add_right b.rt.budget 8)
  exact h

/-- **`prove_execution_retained`, with the blocks `Bs`** that `prove_execution`'s entry has as at `cpu::prove`'s (`RetainedWith`). The setup of `POOL` ends in `Ep m1` only (`hE`), `m1` the build's start at 118. -/
theorem prove_execution_retained_blocks_ends_from [CallShape] {Bs : HeapBlock → Prop} {Ep : MachineData → MachineState → Prop} (hE : ∀ m1 d, ProverX64V3Clmul.DispKit.PoolInitIn (Ep m1) (ProverX64V3Clmul.Runtime.holeRt b.rt d) (b.rt.budget + 8) tb off) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecutionWith Bs C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        fun σ' hold a m1 st' ↦ RetainedWithOf (Ep m1) Bs (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd σ' tb off x (reg st.data .r8) hold a m1 st') st := by
  obtain ⟨hpc, σ1, H, e, ks, ebl, kbl, hran, he, hc, hkb⟩ := h
  obtain ⟨mx, pc⟩ := st
  obtain rfl : pc = Host.addrOf cd := hpc.trans (K.main.label (j := 0) rfl)
  have h1 := B.build
  have h2 := B.layout
  have hP : hF.P = 2936 := rfl
  have hS : b.S - 1024 = execStack b + hF.P + 8 := by
    show b.S - 1024 = b.S - 3968 + hF.P + 8
    omega
  have hS8 : execStack b = b.S - 3968 := rfl
  have hpre := he.1
  have hlive : ∀ y ∈ bl, NoWrap y.1 y.2 := fun y hy ↦ (hpre.1.1.2.2.1.2.2 y (hpre.1.2.2.2.2.2.1 y (by simp [hy]))).2.1
  obtain ⟨hrun, hspan⟩ := hX e ks hran
  have hz : RunSizes mx := runSizes_of hrun hpre.1.2.2.1 hlive hpre.1.2.2.2.1
  obtain ⟨hL, hM, hC, hstk⟩ := he.caller A.pre hc (by omega) (by omega) A.places hz
  have ht := he.topology hc.known
  have he' := he
  rw [hS] at he' hL hstk hkb
  have hlib := contracts_up B.contracts.1 (Nat.le_refl _)
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := B.contracts.1.2.1
  subst hcell
  have hB : ColdLibsDf b.rt (execStack b + 8) b.rt.budget (b.rt.budget + 51888) (max b.rt.budget 39656) b.rt.budget (b.rt.budget + 8) tb off :=
    ColdLibsDf.of_contracts B.contracts B.df (by omega) B.worker
  -- the image at the build's start, and the cuts for the memory of a ready state there, if there is one
  obtain ⟨cold, T, pool, wp, sc, -, hrun'⟩ := from_entry (C := C) (Q := fun σ' hold a m1 st ↦ BuildRest (execStack b + 8) σ' tb off a m1 ∧
      (PacketCutsOf (Ep m1) b.rt (execStack b + 8) cd σ' tb off x (reg mx .r8) hold a m1 st ∧ Runs Host.exe ⟨m1, Host.addrOf (cd + 118)⟩ st) ∧
      (∀ q ∈ buildFreed a m1, q ∈ ebl ++ kbl) ∧
      ((∃ M t, ReadyFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m σ' tb off M m1 ∧
          BuildFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (execStack b + 8) σ' tb M t a m1 ∧ BlocksFrom Bs m σ' M a m1) →
        ∃ M t, ReadyFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m σ' tb off M m1 ∧
            BuildFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (execStack b + 8) σ' tb M t a m1 ∧ BlocksFrom Bs m σ' M a m1 ∧
          RetainedCutsOf (Ep m1) b.rt (execStack b + 8) cd σ' M tb off x (reg mx .r8) hold a m1 st))
    K he' A.shared.image A.shared.writes A.shared.hole ht hb L.build L.path (by omega)
    hlib.2.2.2.2.2.2.2.2.1 (LayoutCall.of_run K (LayoutLib.of_contracts B.contracts.1 (Nat.le_add_right _ 176)) E (by omega) (by omega) (by omega) (by omega))
    hstk hL hM hC hrun hspan (A.made.stacked hv) rfl fun σ' hold a m1 F R hpow hfr ↦ by
      by_cases hg : ∃ M t, ReadyFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m σ' tb off M m1 ∧
          BuildFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (execStack b + 8) σ' tb M t a m1 ∧ BlocksFrom Bs m σ' M a m1
      · obtain ⟨M, t, hM, hB', hBl⟩ := id hg
        exact (reached (packets_retained_all_ends (fun _ ↦ hE m1) K F hB hpow R hM.ready hM.safe)).mono fun _ hx ↦ ⟨R, ⟨hx.1.packets, hx.2⟩, hfr, fun _ ↦ ⟨M, t, hM, hB', hBl, hx.1⟩⟩
      · exact (reached (packets_run_ends (fun _ ↦ hE m1) K F hB hpow R)).mono fun _ hx ↦ ⟨R, hx, hfr, fun h ↦ absurd h hg⟩
  refine ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, hrun'.mono fun st hx ↦ ?_⟩
  cases hx with
  | build d m1 σ' a runs at_ entry cut =>
    exact .build d m1 σ' a runs at_ entry ⟨cut.2.1, cut.1, cut.2.2.2 (he'.build118 A.shared.image A.shared.writes at_ cut.1.image cut.2.2.1 hkb)⟩
  | front err => exact .front err
  | layout d runs h69 stop => exact .layout d runs h69 stop

/-- **`prove_execution_retained`, with the blocks `Bs`** that `prove_execution`'s entry has as at `cpu::prove`'s (`RetainedWith`). The setup of `POOL` ends in `Ep` only (`hE`). -/
theorem prove_execution_retained_blocks_ends_on [CallShape] {Bs : HeapBlock → Prop} {Ep : MachineState → Prop} (hE : ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt b.rt d) (b.rt.budget + 8) tb off) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecutionWith Bs C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (RetainedWithOf Ep Bs (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) · · ·)) st :=
  prove_execution_retained_blocks_ends_from (Ep := fun _ ↦ Ep) (fun _ ↦ hE) K L E B hv hX A h hb

/-- **`prove_execution_retained_blocks_ends_on` for the C entry's program** (`shimRepr`). -/
theorem prove_execution_retained_blocks_ends {Bs : HeapBlock → Prop} {Ep : MachineState → Prop} (hE : ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt b.rt d) (b.rt.budget + 8) tb off) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecutionWith Bs C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (RetainedWithOf Ep Bs (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) · · ·)) st :=
  prove_execution_retained_blocks_ends_on hE K L E B hv hX A h hb

/-- **`prove_execution_retained_on`, with the blocks `Bs`** that `prove_execution`'s entry has as at `cpu::prove`'s (`RetainedWith`). -/
theorem prove_execution_retained_blocks_on [CallShape] {Bs : HeapBlock → Prop} (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecutionWith Bs C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (RetainedWith Bs (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) · · ·)) st :=
  prove_execution_retained_blocks_ends_from (Ep := fun m1 ↦ ProverX64V3Clmul.DispKit.PoolStopFrom tb off ⟨m1, Host.addrOf (cd + 118)⟩) (fun _ _ ↦ ((B.df.up (Nat.le_add_right _ 8)).pool.hole _).from) K L E B hv hX A h hb

/-- **`prove_execution_retained_blocks_on` for the C entry's program** (`shimRepr`). -/
theorem prove_execution_retained_blocks {Bs : HeapBlock → Prop} (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecutionWith Bs C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (RetainedWith Bs (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) · · ·)) st :=
  prove_execution_retained_blocks_on K L E B hv hX A h hb

/-- **`prove_execution` in a call of Prove, from its entry to the cuts of the build, with the memory that the process keeps** (`RetainedFrom`), or to `FrontErr`, or to a stop. The
premises are those of `prove_execution_packets_on`, with the memory `img` and the steps `steps` of the run given (`RunsProgAt`). The memory's bytes come from `cpu::prove`'s entry `m` with the runtime at `σ`. The setup of `POOL` ends in `Ep` only (`hE`). -/
theorem prove_execution_retained_ends_on [CallShape] {Ep : MachineState → Prop} (hE : ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt b.rt d) (b.rt.budget + 8) tb off) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (RetainedFromOf Ep (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) · · ·)) st := by
  obtain ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, hrun⟩ := prove_execution_retained_blocks_ends_on hE K L E B hv hX A h.none hb
  refine ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, hrun.mono fun st hx ↦ ?_⟩
  cases hx with
  | build d m1 σ' a runs at_ entry cut =>
    obtain ⟨h1, h2, M, t, h3, h4, -, h5⟩ := cut
    exact .build d m1 σ' a runs at_ entry ⟨h1, h2, M, t, h3, h4, h5⟩
  | front err => exact .front err
  | layout d runs h69 stop => exact .layout d runs h69 stop

/-- **`prove_execution_retained_ends_on` for the C entry's program** (`shimRepr`). -/
theorem prove_execution_retained_ends {Ep : MachineState → Prop} (hE : ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt b.rt d) (b.rt.budget + 8) tb off) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (RetainedFromOf Ep (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) · · ·)) st :=
  prove_execution_retained_ends_on hE K L E B hv hX A h hb

/-- **`prove_execution` in a call of Prove, from its entry to the cuts of the build, with the memory that the process keeps** (`RetainedFrom`), or to `FrontErr`, or to a stop. The
premises are those of `prove_execution_packets_on`, with the memory `img` and the steps `steps` of the run given (`RunsProgAt`). The memory's bytes come from `cpu::prove`'s entry `m` with the runtime at `σ`. -/
theorem prove_execution_retained_on [CallShape] (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (RetainedFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) · · ·)) st := by
  obtain ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, hrun⟩ := prove_execution_retained_blocks_on K L E B hv hX A h.none hb
  refine ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, hrun.mono fun st hx ↦ ?_⟩
  cases hx with
  | build d m1 σ' a runs at_ entry cut =>
    obtain ⟨h1, h2, M, t, h3, h4, -, h5⟩ := cut
    exact .build d m1 σ' a runs at_ entry ⟨h1, h2, M, t, h3, h4, h5⟩
  | front err => exact .front err
  | layout d runs h69 stop => exact .layout d runs h69 stop

/-- **`prove_execution_retained_on` for the C entry's program** (`shimRepr`). -/
theorem prove_execution_retained (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (RetainedFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) · · ·)) st :=
  prove_execution_retained_on K L E B hv hX A h hb

end

#guard_axioms prove_execution_retained_blocks
#guard_axioms prove_execution_retained

end ProverAsm.Contract.Prove.Handoff
