import ProverAsm.Commit.X64.Keep.CommitCode
import ProverAsm.Commit.X64.Ood.Entry.DropKeep
import ProverAsm.Commit.X64.Ood.Entry.FromDrop
import ProverAsm.Contract.Prove.Assembly
import ProverAsm.Heavy

/-!
# C5.01: the packet that the commitment starts with

`PreCommitPacket`: in `cpu::prove_execution`, from the end of `layout::build` (2656) through the drop of the execution's trace and the start of the
transcript to the commitment's start (3267). The layout, the sizes, the message and `g_pow`'s `TABLES` are as at the build's end.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood.Entry (OodStart LendOff LateIn startLoc)
open LeanVM.Protocol LeanVM.Parameters

section
variable [Kraken.Labels]

/-- **The state at 2656**: `Built2656` without `TablesApart`. -/
structure At2656 (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (msg : List K) (iv pi : Digest256) (p : BitVec 64) (len : Nat) (w : BitVec 64) (m : MachineData) : Prop where
  commit : CommitPre rt S σ T pool wp cell sc startLoc msg m
  start : OodStart S σ T pool wp cell sc msg m
  trace : ∃ tr bc n, TraceAt m.dmem (frameAt m 536) tr bc n
  regions : Regions σ m S ((frameAt m 536, 224) :: traceBlocks m.dmem (frameAt m 536))
  lend : LendOff σ S T pool wp cell sc msg (traceBlocks m.dmem (frameAt m 536)) m
  late : LateIn S σ (traceBlocks m.dmem (frameAt m 536)) iv pi p len w m
  msgNe : proveCommitLoc.msg m ≠ 0
  sizes : CommitSizes msg m

end

/-- The end of the build gives it. -/
theorem Built2656.at2656 [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K}
    {iv pi : Digest256} {p : BitVec 64} {len : Nat} {w : BitVec 64} {m : MachineData}
    (h : Built2656 rt S σ T pool wp cell sc msg iv pi p len w m) : At2656 rt S σ T pool wp cell sc msg iv pi p len w m :=
  ⟨h.commit, h.start, h.trace, h.regions, h.lend, h.late, h.msgNe, h.sizes⟩

end ProverAsm.Contract.Prove.EntryImage

namespace Deployment.C5.Target

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open NativeRustcX64.Sym (addr_add toNat_add_ofNat inRange_iff)
open ProverAsm.Commit.X64.Keep (commitCode CommitCode live_mapped live_not_own)
open ProverAsm.Commit.X64.Ood.Entry
open ProverAsm.Contract.Layout (DropTraceSpecNoStop TablesApart traceBlocks)
open ProverAsm.Contract.Prove (CommitSizes)
open ProverAsm.Contract.Prove.EntryImage (At2656 gPowTables_same gPowBlocks_built gPowBlocks_none)
open ProverAsm.Contract.Transcript (sizesOf sizeSlots announced announcedBytes)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowTablesLabel gPowBlocks)

/-- **C5.01, from the build's end to the commitment's start.** The run from 2656 reaches 3267 or a failed allocation (`AllocStop`). At 3267 the message, its sizes and the
layout are those of 2656, `TABLES` is there, and `CommitPre` and `OodEntry` hold: the commitment's premises and the transcript that has observed the
sizes.

The premises are the placed code, the library's contracts, the contract of the trace's drop, and the facts at 2656. Three of them say where things are:
the buffers of `TABLES` and its 56 bytes are off what this code writes or frees, and so are the layout's bytes in the heap (the premise with `Still`). -/
def PreCommitPacket [Host] : Prop :=
  ∀ (rt : Runtime) (S Sd Sr Sw : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
      (msg : List K) (iv pi : Digest256) (p : BitVec 64) (len : Nat) (w : BitVec 64)
      (L : ProverAsm.Model.Layout.LayoutRs) (m : MachineData) (k : Nat),
    Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    ProverAsm.Commit.X64.Absorb.CodePlaced commitCode →
    RuntimeContracts rt Sr Sw (sc.tbs 0) cell sc.off → DropTraceSpecNoStop rt Sd → Sd + 8 ≤ S →
    ProverAsm.Statement.TranscriptTier.duplexStack + 16 ≤ S → Sr + 96 ≤ S →
    At2656 rt S σ T pool wp cell sc msg iv pi p len w m → GPowTablesAt σ m.dmem →
    TablesApart S T wp sc (traceBlocks m.dmem (frameAt m 536)) m →
    OffStack m S (addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel) 56 →
    RegionsApart [(addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel, 56)]
      ((rspOf m, 2888) :: traceBlocks m.dmem (frameAt m 536)) →
    ProverAsm.Contract.Bus.Callees.LayoutAt m.dmem (frameAt m 1896) L →
    (∀ (σ' : RtState) (m' : MachineData),
      ProverAsm.Commit.X64.Ood.Entry.Still S σ m (traceBlocks m.dmem (frameAt m 536)) σ' m' →
      (∀ i < 208, m'.dmem.get? (frameAt m (1896 + i)) = m.dmem.get? (frameAt m (1896 + i))) →
      ProverAsm.Contract.Bus.Callees.LayoutAt m'.dmem (frameAt m 1896) L) →
    Eventually (step1 Host.exe) (fun st => AllocStop st ∨ st.pc = Host.addrOf (k + 3267) ∧
      ∃ σ' pv, rspOf st.data = rspOf m ∧ proveCommitLoc.msg st.data = proveCommitLoc.msg m ∧
        sizesOf st.data = sizesOf m ∧ CommitSizes msg st.data ∧ GPowTablesAt σ' st.data.dmem ∧
        ProverAsm.Contract.Bus.Callees.LayoutAt st.data.dmem (frameAt st.data 1896) L ∧
        CommitPre rt S σ' T pool wp cell sc proveCommitLoc msg st.data ∧
        OodEntry S σ' T pool wp cell sc msg
          (announced (ProverAsm.Statement.Transcript.seeded iv pi) (sizesOf m))
          (announcedBytes (sizesOf m)) pv 8 st.data) ⟨m, Host.addrOf (k + 2656)⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {bs rs ro : List (BitVec 64 × Nat)} {m m' : MachineData}

/-- **`TABLES` through a piece that leaves it alone**: its 56 bytes and its buffers are off the stack, the frame and the blocks `bs` that the piece may
free. -/
theorem tables_still (hs : Still S σ m bs σ' m') (hRt : RtPre rt S σ m) (hS : 8 ≤ S) (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro)
    (hb : ∀ b ∈ bs, b ∈ σ.live) (ht : GPowTablesAt σ m.dmem) (hA : TablesApart S T wp sc bs m) (ho : OffStack m S (addrOf gPowTablesLabel) 56)
    (ha : RegionsApart [(addrOf gPowTablesLabel, 56)] ((rspOf m, 2888) :: bs)) : GPowTablesAt σ' m'.dmem := by
  have hstk := hRt.1
  have hla := hRt.2.2.1
  have hq : ∀ i < 56, Quieted S σ m bs (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi => by
    have hin := ProverAsm.Transcript.X64Tier.inRange_add (addrOf gPowTablesLabel) hi
    have hrs := ha _ ⟨_, List.mem_singleton_self _, hin⟩
    have hsr := Fragment.not_scratchRet_of_offStack hstk ho hin
    refine ⟨⟨ht.2.1 i hi, ht.1 i hi⟩, fun ⟨b, hb, hx⟩ => hrs ⟨b, List.mem_cons_of_mem _ hb, hx⟩, hsr, fun hf => ?_⟩
    -- the frame with its return slot is the callees' stack and the 2888 bytes
    have h8 := hF.1
    have hnw : (rspOf m).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
    have h1 := hstk.1
    have e1 := Fragment.sub_toNat h1
    rw [hF.inFrag_iff] at hf
    by_cases hc : (rspOf m).toNat ≤ (addrOf gPowTablesLabel + BitVec.ofNat 64 i).toNat
    · refine hrs ⟨_, List.mem_cons_self, ?_⟩
      dsimp only
      rw [inRange_iff (by omega)]
      omega
    · refine hsr ?_
      unfold scratchRet
      rw [inRange_iff (by rw [e1]; omega), e1]
      omega
  have hblk : ∀ b ∈ gPowBlocks m.dmem, b ∈ σ'.live ∧ ∀ q, InRange b.1 b.2 q → m'.dmem.get? q = m.dmem.get? q := fun b hx => by
    have hl := gPowBlocks_live ht b hx
    have hn := hA.freed b hx
    exact ⟨hs.keep b hl hn, fun q hq => hs.get q ⟨⟨live_mapped hla hl hq, live_not_own hla hl hq⟩,
      fun ⟨c, hc, hx⟩ => live_not_both hla hl (hb c hc) (fun e => hn (e ▸ hc)) hq hx, hA.stack q ⟨b, hx, hq⟩,
      fun hf => Fragment.not_apart (hla.2.2 b hl).2.1 hF.noWrap hq hf (hF.stackOffLive b hl)⟩⟩
  have h1 : GPowTablesAt σ' m.dmem := by
    refine ⟨fun i hi => (hs.safe _ (hq i hi)).2, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.imp_right fun ⟨h0, hv⟩ => ⟨h0, fun k hk => ?_⟩⟩
    obtain ⟨buf, cap, hc, hp, hn, hle, -, hks⟩ := hv k hk
    refine ⟨buf, cap, hc, hp, hn, hle, (hblk _ ?_).1, hks⟩
    rw [gPowBlocks_built h0.2]
    refine List.mem_map.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
    rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2, (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact gPowTables_same h1 (fun i hi => hs.get _ (hq i hi)) fun q ⟨b, hx, hq⟩ => (hblk b hx).2 q hq

end

/-- The words of the frame that the text speaks of, and the layout's 208 bytes, are off what the code from 2656 to 3267 writes. -/
theorem late_slots : (∀ o ∈ sizeSlots ++ [1840, 1992, 2000], ∀ i < 8, (8 ≤ o + i ∧ o + i < 2888) ∧ ∀ s ∈ lateSlots, o + i < s.1 ∨ s.1 + s.2 ≤ o + i) ∧
    ∀ i < 208, (8 ≤ 1896 + i ∧ 1896 + i < 2888) ∧ ∀ s ∈ lateSlots, 1896 + i < s.1 ∨ s.1 + s.2 ≤ 1896 + i := by
  decide +kernel

theorem PreCommitPacket_holds [Host] : PreCommitPacket := by
  intro rt S Sd Sr Sw σ T pool wp cell sc msg iv pi p len w L m k hp hP hR hdrop hSd hSx hSr b ht hA ho ha hL hLk
  have hC := CommitCode.of_placed hP
  obtain ⟨_, hpx⟩ := hC.duplex
  obtain ⟨_, hpg⟩ := hC.reserveBytes
  obtain ⟨_, hph⟩ := hC.finishGrowBytes
  obtain ⟨⟨-, -, -, -, -, -, hmal, -, hrea, -⟩, -⟩ := hR
  refine (drop_commit_frame hp hpx hpg hph hmal hrea hdrop hSd hSx hSr b.commit b.start b.trace b.regions b.lend b.late).mono fun st hs => ?_
  rcases hs with ⟨hpc, σ1, m1, σ', pv, hr1, -, hmsg, ⟨hst, -⟩, hq, hc, he, hfr⟩ | hs
  swap
  · exact .inl hs
  have hr : rspOf st.data = rspOf m := hq.post.rsp.trans hr1
  have hfa : ∀ o, frameAt st.data o = frameAt m o := fun o => by unfold frameAt; rw [hr]
  have hword : ∀ o ∈ sizeSlots ++ [1840, 1992, 2000], frameWord st.data o = frameWord m o := fun o hm => by
    show wordOf st.data.dmem (frameAt st.data o) 8 = wordOf m.dmem (frameAt m o) 8
    rw [hfa]
    refine wordOf_congr fun i hi => ?_
    rw [show frameAt m o + BitVec.ofNat 64 i = frameAt m (o + i) from addr_add _ _ _]
    exact hfr _ (late_slots.1 o hm i hi).1 (late_slots.1 o hm i hi).2
  refine .inr ⟨hpc, σ', pv, hr, hmsg, List.map_congr_left fun o hm => by rw [hword o (List.mem_append_left _ hm)],
    b.sizes.of_words fun o hm => hword o (List.mem_append_right _ hm),
    tables_still hst b.commit.2.2.2.1 (by omega) b.start.frame b.lend.live ht hA ho ha, ?_, hc, he⟩
  rw [hfa]
  exact hLk σ' st.data hst fun i hi => hfr _ (late_slots.2 i hi).1 (late_slots.2 i hi).2

#guard_axioms tables_still
#guard_axioms PreCommitPacket_holds

end Deployment.C5.Target
