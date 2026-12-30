module

public import ProverAsm.Contract.Prove.Handoff.FromEntry
public import ProverAsm.Contract.Prove.Handoff.Retained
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
- **`prove_execution_retained`**: `prove_execution_packets` with `RetainedCuts` for that memory. It has no condition on the state at 118.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.Shim.ProveExec (hF headPre_of headRepr_run scratch_ret frame_in)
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
  · exact absurd (hc.threads 1 Nat.one_pos) ((hr.2.2.2 h2).2.1 1 Nat.one_pos h2)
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
theorem At118At.quiet_mem {X : BitVec 64 → Prop} (h1 : At118At cold rt HS me (S + 8) σ T pool wp cell tb sc mx d σ1 m1)
    (h : ProveExecutionFreedPre shimRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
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

/-- **Where the heap at 118 comes from**: each byte that is the runtime's, unmapped or in a live block there was so at `cpu::prove`'s entry `m0`, or is one that the call may write. -/
theorem SharedEntry.heap118 {cell' : BitVec 64}
    (h : SharedEntry (runRepr Block) rt tb cell' off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (h1 : At118At cold rt HS me (S + 8) σ T pool wp cell tb sc mx d σ1 m1) : ∀ q, SrcByte σ1 m1 q → HeapByte Z σ0 m0 q := fun q hq ↦ by
  by_contra hn
  obtain ⟨hm, ho, hl⟩ := h.2.2.2.1.1.offHeap fun hx ↦ hn hx.heap
  have Q := h1.quiet_mem (X := (· = q)) h.1 fun p hp ↦ by
    subst hp
    exact ⟨hm, ho, fun hx ↦ hn (h.2.2.2.1.2 p (.inl hx))⟩
  rcases hq with hq | hq | ⟨b, hb, hx⟩
  · exact Q.own q rfl hq
  · rw [Q.same q rfl] at hq
    exact ProverAsm.Runtime.not_none_of_some hm hq
  · exact (Q.new b hb).elim (fun hb ↦ hl b hb hx) fun hn ↦ hn ⟨q, rfl, hx⟩

/-- **The ready state at 118 in `cpu::prove`'s run from `m0`**, for each state that the walk from `prove_execution`'s entry reaches. `himg`, `hZ`: the image at `m0`, and that the call
writes no byte that it fixes. `I`: the image at 118. -/
theorem SharedEntry.ready118
    (h : SharedEntry (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q)
    (h1 : At118At cold rt HS me (S + 8) σ T pool wp cell tb sc mx d σ1 m1) (I : WideImage S' σ1 tb off m1) :
    ∃ M, ReadyFrom Z σ0 m0 σ1 tb off M m1 := by
  have hsh : (readyVocab tb (tb + addrOf workerIdDtpoffLabel) off σs ms).Sh.At σ mx.dmem H := h.2.1.1
  obtain ⟨M, t, hv, hH⟩ := vocab_iff.1 hsh
  have hin : ∀ {q}, M q ∨ StatByte tb q → H q := fun hq ↦ (hH _).2 (.inl hq)
  have hq := h1.quiet_mem (X := fun q ↦ M q ∨ StatByte tb q) h.1 fun q hq ↦ ⟨(hv.off q hq).1, (hv.off q hq).2.1, (h.2.1.2 q (.inl (hin hq))).1⟩
  have hsrc : ∀ q, M q → HeapByte Z σ0 m0 q := fun q hM ↦ h.2.2.2.2.2 q (.inl (hin (.inl hM)))
  have hr := hv.ready.step hq (fun _ ↦ Iff.rfl) rfl
  refine ⟨_, hr.offStatics I.link I.loader.scratch (fun r hr q hx ↦ ((I.image r hr).2 q hx).2) (hr.workersOff fun q hM hx ↦ hv.apart q (.inl hM) (.inl hx)), fun q hM ↦
    ⟨hq.own q (.inl hM.1), (hv.off q (.inl hM.1)).2.2, fun ⟨r, hr, hx⟩ ↦ ?_⟩, fun q hM ↦ hsrc q hM.1, h.heap118 h1⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact fixed_new himg.held hZ (hsrc q hM.1) ⟨r, hr, hx⟩
  · exact hM.2 ⟨r, hr, hx⟩

end

#guard_axioms ReadyState.workersOff
#guard_axioms ReadyState.offStatics
#guard_axioms SharedEntry.ready118

end ProverAsm.Contract.Prove.EntryImage

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Shim.ProveExec (hF)
open NativeRustc.ElfWitness (Sizes FlatSec)

@[expose] public section

/-- **`PacketCuts`, and `RetainedCuts` for the memory `M` of the ready state at the build's start `m`** (`ReadyFrom`, from `cpu::prove`'s entry `m0`), with what
the build uses there beside `Entry` (`BuildRest`). -/
def RetainedFrom [Host] (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (rt : Runtime) (S k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
    (x : ProverAsm.Statement.Input) (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (cut : MachineState) : Prop :=
  PacketCuts rt S k σ tb tlsOff x pi hold a m cut ∧ BuildRest S σ tb tlsOff a m ∧
    ∃ M, ReadyFrom Z σ0 m0 σ tb tlsOff M m ∧ RetainedCuts rt S k σ M tb tlsOff x pi hold a m cut

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **`prove_execution` in a call of Prove, from its entry to the cuts of the build, with the memory that the process keeps** (`RetainedFrom`), or to `FrontErr`, or to a stop. The
premises are those of `prove_execution_packets`. The memory's bytes come from `cpu::prove`'s entry `m` with the runtime at `σ`. -/
theorem prove_execution_retained (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) (hX : RunsProg C x program) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (κ : Nat) (img : MemoryImage κ) (steps : Array Step),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (RetainedFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) · · ·)) st := by
  obtain ⟨hpc, σ1, H, e, ks, ebl, kbl, hran, he, hc⟩ := h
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
  obtain ⟨⟨κ, img, steps, hrun⟩, hspan⟩ := hX e ks hran
  have hz : RunSizes mx := runSizes_of hrun hpre.1.2.2.1 hlive hpre.1.2.2.2.1
  obtain ⟨hL, hM, hC, hstk⟩ := he.caller A.pre hc (by omega) (by omega) A.places hz
  have ht := he.topology hc.known
  have he' := he
  rw [hS] at he' hL hstk
  have hlib := contracts_up B.contracts.1 (Nat.le_refl _)
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := B.contracts.1.2.1
  subst hcell
  have hB : ColdLibs b.rt (execStack b + 8) b.rt.budget (b.rt.budget + 51888) (max b.rt.budget 39656) b.rt.budget (b.rt.budget + 8) tb off :=
    ColdLibs.of_contracts B.contracts B.df (by omega) B.worker
  -- the image at the build's start, and the cuts for the memory of a ready state there, if there is one
  obtain ⟨cold, T, pool, wp, sc, -, hrun'⟩ := from_entry (C := C) (Q := fun σ' hold a m1 st ↦ BuildRest (execStack b + 8) σ' tb off a m1 ∧
      PacketCuts b.rt (execStack b + 8) cd σ' tb off x (reg mx .r8) hold a m1 st ∧
      ((∃ M, ReadyFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m σ' tb off M m1) →
        ∃ M, ReadyFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m σ' tb off M m1 ∧
          RetainedCuts b.rt (execStack b + 8) cd σ' M tb off x (reg mx .r8) hold a m1 st))
    K he' A.shared.image A.shared.writes A.shared.hole ht hb L.build L.path B.df (by omega)
    hlib.2.2.2.2.2.2.2.2.1 (LayoutCall.of_run K (LayoutLib.of_contracts B.contracts.1 (Nat.le_add_right _ 176)) E (by omega) (by omega) (by omega) (by omega))
    hstk hL hM hC hrun hspan (A.made.stacked hv) rfl fun σ' hold a m1 F R hpow ↦ by
      by_cases hg : ∃ M, ReadyFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m σ' tb off M m1
      · obtain ⟨M, hM⟩ := id hg
        exact (packets_retained_all K F hB hpow R hM.ready hM.safe).mono fun _ hx ↦ ⟨R, hx.packets, fun _ ↦ ⟨M, hM, hx⟩⟩
      · exact (packets_run K F hB hpow R).mono fun _ hx ↦ ⟨R, hx, fun h ↦ absurd h hg⟩
  refine ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, κ, img, steps, hran, hrun'.mono fun st hx ↦ ?_⟩
  cases hx with
  | build d m1 σ' a runs at_ entry cut =>
    exact .build d m1 σ' a runs at_ entry ⟨cut.2.1, cut.1, cut.2.2 (he'.ready118 A.shared.image A.shared.writes at_ cut.1.image)⟩
  | front err => exact .front err
  | layout d runs h69 stop => exact .layout d runs h69 stop

end

#guard_axioms prove_execution_retained

end ProverAsm.Contract.Prove.Handoff
