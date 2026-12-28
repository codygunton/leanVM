module

public import ProverAsm.Contract.Prove.LeftCommit
import ProverAsm.Heavy

/-!
# The premises of `ready_commit` at the build's end

`ready_commit` (`LeftCommit.lean`) has three premises on memory at 2656. Here they follow from `At2656`, the ready state
there, the image at an earlier entry whose stack has this one, and `TablesApart`: where the buffers of `g_pow`'s
`TABLES` are. The build must say `TablesApart` of its end, because it may allocate these buffers.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverAsm.Contract.Layout (traceBlocks)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Commit.X64.Ood.Entry (Still Lent OodStop OodEntry LendOff itR)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S T : Nat} {σ σ' σ3 σe : RtState} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {bs : List (BitVec 64 × Nat)} {m m' m3 me : MachineData} {off n unit : Nat}
  {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {msg : List K} {iv pi : Digest256} {p w : BitVec 64}
  {len : Nat} {q : BitVec 64}

/-- **Where the buffers of `TABLES` are**, at the state `m` with the workers' array at `wp` and the blocks `bs` that the
code is about to free: each is not the workers' array, not a worker's line, not in `bs`, and off the stack. The sizes
exclude the pool's other blocks. -/
structure TablesApart (S T : Nat) (wp : BitVec 64) (sc : Scratches) (bs : List (BitVec 64 × Nat)) (m : MachineData) :
    Prop where
  array : ∀ b ∈ gPowBlocks m.dmem, b ≠ (wp, workerBytes * T)
  line : ∀ b ∈ gPowBlocks m.dmem, ∀ i < T, b ≠ lineBlock (sc.lines i)
  freed : ∀ b ∈ gPowBlocks m.dmem, b ∉ bs
  stack : ∀ q, InRegions (gPowBlocks m.dmem) q → ¬ scratchRet m S q

/-- A buffer of a built `TABLES` has `2 ^ 19` bytes at least. -/
theorem gPow_size {d : DataMem} (h : GPowTablesAt σ d) {b : BitVec 64 × Nat} (hb : b ∈ gPowBlocks d) :
    2 ^ 19 ≤ b.2 := by
  obtain ⟨-, -, -, -, hst⟩ := h
  by_cases h0 : wordOf d (addrOf gPowTablesLabel + 48#64) 4 = 0
  · rcases hst with h3 | ⟨-, hv⟩
    · rw [h3.2] at h0
      cases h0
    rw [gPowBlocks_built h0] at hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
    obtain ⟨bf, cp, hc, -, -, hcp, -⟩ := hv k (List.mem_range.mp hk)
    have e2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
    show 2 ^ 19 ≤ 8 * wordOf d _ 8
    rw [e2]
    omega
  · rw [gPowBlocks_none h0] at hb
    cases hb

/-- A thread-local byte of a worker is in no live block. -/
theorem tls_not_live (hP : PoolReady σ T pool wp cell sc m.dmem) {i : Nat} (hi : i < T) (hq : TlsByte sc i q)
    {b : BitVec 64 × Nat} (hb : b ∈ σ.live) : ¬ InRange b.1 b.2 q :=
  (hP.1.2.2.2.1 i hi).2.2.2.2.2.2 q hq b hb

/-- **`TABLES` is off the pool** (`hto`). -/
theorem tables_poolOff (hP : PoolReady σ T pool wp cell sc m.dmem) {M : BitVec 64 → Prop}
    (hR : ReadyOff σ tb cell off M m) (hG : TablesApart S T wp sc bs m) :
    ∀ q, InRegions (gPowBlocks m.dmem) q → PoolOff σ T pool wp sc m.dmem q := by
  rintro q ⟨b, hb, hq⟩
  have hbl := gPow_live hR.ready.tables hb
  have hsz := gPow_size hR.ready.tables hb
  have ne : ∀ b' ∈ σ.live, b ≠ b' → ¬ InRange b'.1 b'.2 q := fun b' hb' hne hx =>
    hne (live_eq hR.live hbl hb' hq hx)
  have nz : ∀ b' ∈ σ.live, b'.2 < 2 ^ 19 → ¬ InRange b'.1 b'.2 q := fun b' hb' hs =>
    ne b' hb' fun e => by rw [e] at hsz; omega
  refine ⟨fun hx => ?_, fun ⟨h2, hx⟩ => ?_, fun ⟨r, hr, hx⟩ => ?_⟩
  · obtain ⟨h2, hx⟩ := hx
    obtain ⟨h1, h2', h3, -⟩ := hP.1.2.2.2.2.2.2.1 h2
    rcases hx with hx | hx | ⟨i, hi, ho, hx⟩
    · exact nz _ h1 (show poolBytes < 2 ^ 19 by decide) hx
    · exact ne _ h2' (hG.array b hb) hx
    · exact nz _ (h3 i hi ho).1 (show threadBytes < 2 ^ 19 by decide) (inRange_parker hx)
  · rcases hx with (⟨i, h0, hi, hx | hx⟩ | ⟨l, hl, hx⟩) | ⟨i, h0, hi, hx⟩
    · exact nz _ ((hP.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).1 (show threadBytes < 2 ^ 19 by decide) hx
    · exact tls_not_live hP hi (.inr (.inr ⟨h0, hx⟩)) hbl hq
    · exact ((hR.image _ (static_image (proveImage_statics.starts l hl))).2 q hx).2 b hbl hq
    · exact tls_not_live hP hi (.inr (.inl hx)) hbl hq
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    rcases List.mem_cons.mp hr with rfl | hr
    · exact tls_not_live hP hi (.inl hx) hbl hq
    · obtain rfl := List.mem_singleton.mp hr
      exact ne _ (line_live hP hi hx) (hG.line b hb i hi) hx

/-- What of `WarmMem` the frame's clauses speak of: a byte that a dispatch reads or that the threads use, or one of a
scratch. The rest is the dispatcher's own thread-locals and `TABLES`. -/
theorem warmMem_split (hP : PoolReady σ T pool wp cell sc m.dmem) (h : WarmMem σ T pool wp sc cell m.dmem q) :
    (DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q) ∨ InRegions (sc.regions T) q ∨
      InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 q ∨ InRange (spawnHooksCell (sc.tbs 0)) 16 q ∨
      InRegions (gPowBlocks m.dmem) q := by
  have hT1 : 0 < T := by
    obtain ⟨_, _, -, -, -, -, h1⟩ := hP.1.1
    exact h1
  rcases h with (h | h | ⟨i, hi, h | ⟨h0, h⟩⟩ | ⟨h2, ⟨i, h0, hi, h⟩ | ⟨i, h0, hi, h⟩⟩) | (h | h | h | h) | h
  · exact .inl (.inl (.inl h))
  · exact .inr (.inl h)
  · exact .inl (.inr (.inl ⟨i, hi, .inr h⟩))
  · exact .inl (.inr (.inr ⟨by omega, .inl ⟨i, h0, hi, .inr h⟩⟩))
  · exact .inl (.inr (.inr ⟨h2, .inl ⟨i, h0, hi, h⟩⟩))
  · exact .inl (.inr (.inl ⟨i, hi, .inr h⟩))
  · exact .inr (.inl (cell_regions hT1 h))
  · exact .inl (.inl (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

/-- **The stack and the frame are off the statics' memory** (`hco`). `me` is an entry whose stack has them (`hin`), with
the image there. -/
theorem code_off (h : At2656 rt S σ T pool wp cell sc msg iv pi p len w m)
    (hI : CallImage proveImage σe (sc.tbs 0) off n unit R buf cap me)
    (hin : ∀ q, CodeByte S m q → CallByte n unit R buf cap me q) (hT : GPowTablesAt σ m.dmem)
    (hG : TablesApart S T wp sc bs m) :
    ∀ q, WarmMem σ T pool wp sc cell m.dmem q ∨ ReadyByte q → ¬ CodeByte S m q := by
  have hF := h.start.frame
  have hP := h.commit.2.2.2.2.1
  have hcell : ∀ l ∈ proveImage.locals, ∀ q, InRange (sc.tbs 0 + addrOf l.1) l.2 q → ¬ CodeByte S m q :=
    fun l hl q hx hc => ((hI.held.cells _ (List.mem_map.mpr ⟨l, hl, rfl⟩)).2 q hx).2.2 (hin q hc)
  rintro q (hq | ⟨l, hl, hq⟩) hc
  swap
  · exact ((hI.held.held (addrOf l.1, l.2) (List.mem_append_right _ (List.mem_map.mpr
      ⟨l, proveImage_statics.statics l hl, rfl⟩))).2 q hq).2.2 (hin q hc)
  rcases warmMem_split hP hq with hq | hq | hq | hq | ⟨b, hb, hq⟩
  · obtain ⟨h1, -, -, h4⟩ := hF.2.2.2.2.1.2.2.2.1 q hq
    exact hc.elim h1 fun hx => h4 ⟨_, List.mem_append_right _ List.mem_cons_self, hx⟩
  · rcases hc with hx | hx
    · exact hF.2.2.2.2.2.2.1 q hx hq
    · obtain ⟨i, hi, rfl⟩ := range_offset hx
      exact (hF.2.2.2.1 i hi).2 hq
  · exact hcell _ proveImage_statics.inTask q hq hc
  · exact hcell _ proveImage_statics.hooks q hq hc
  · rcases hc with hx | hx
    · exact hG.stack q ⟨b, hb, hq⟩ hx
    · have hbl := gPow_live hT hb
      exact Fragment.not_apart (h.commit.2.2.2.1.2.2.1.2.2 b hbl).2.1 hF.noWrap hq hx (hF.stackOffLive b hbl)

/-- **The trace's blocks are off the statics' memory** (`hbs`). -/
theorem trace_off (hP : PoolReady σ T pool wp cell sc m.dmem) {M : BitVec 64 → Prop}
    (hR : ReadyOff σ (sc.tbs 0) cell off M m) (hb : LendOff σ S T pool wp cell sc msg bs m)
    (hG : TablesApart S T wp sc bs m) : ∀ q, InRegions bs q → ¬ WarmMem σ T pool wp sc cell m.dmem q := by
  intro q hq hx
  rcases warmMem_split hP hx with hx | hx | hx | hx | ⟨b, hbg, hx⟩
  · exact hb.shared q hq hx
  · exact hb.scratch q hq hx
  · exact hb.reads q hq ⟨itR sc, List.mem_cons_of_mem _ List.mem_cons_self, hx⟩
  · obtain ⟨b, hbs, hq⟩ := hq
    exact ((hR.image _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, proveImage_statics.hooks, rfl⟩))).2 q hx).2 b
      (hb.live b hbs) hq
  · obtain ⟨b', hbs, hq⟩ := hq
    obtain rfl := live_eq hR.live (gPow_live hR.ready.tables hbg) (hb.live b' hbs) hx hq
    exact hG.freed _ hbg hbs

variable {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {p0 : BitVec 64}

/-- **`ready_commit` from the state at 2656**: its three premises on memory are proved. What stays is the ready state
at 2656, `TablesApart`, and that the frame and the stack are in the stack of an entry `me` with the image. -/
theorem ready_from2656 (hS : 8 ≤ S) (h : At2656 rt S σ T pool wp cell sc msg iv pi p len w m)
    (hI : CallImage proveImage σe (sc.tbs 0) sc.off n unit R buf cap me)
    (hin : ∀ q, CodeByte S m q → CallByte n unit R buf cap me q)
    (hR : ReadyAt σ (sc.tbs 0) cell sc.off (WarmMem σ T pool wp sc cell m.dmem) m)
    (hG : TablesApart S T wp sc (traceBlocks m.dmem (frameAt m 536)) m)
    (hst : Still S σ m (traceBlocks m.dmem (frameAt m 536)) σ3 m3)
    (hpv : ∀ q, InRegions (pv.block 1) q → Lent σ m (traceBlocks m.dmem (frameAt m 536)) q)
    (hr : rspOf m3 = rspOf m) (hc : CommitPre rt S σ3 T pool wp cell sc proveCommitLoc msg m3)
    (ho : OodEntry S σ3 T pool wp cell sc msg sponge proof pv p0 m3)
    (hq : OodStop rt S σ3 T pool wp cell sc msg sponge proof m3 m') :
    ∃ σe lines, ReadyAt σe (sc.tbs 0) cell sc.off (WarmMem σe T pool wp { sc with lines := lines } cell m'.dmem) m' ∧
      RtAt rt σe m'.dmem ∧ SameThreads σ σe ∧ RunSeg (StageZ S m σ T sc) σ m σe m' ∧
      ∀ q, σe.own q ∨ WarmMem σe T pool wp { sc with lines := lines } cell m'.dmem q →
        WarmMem σ T pool wp sc cell m.dmem q ∨ Lent σ m (traceBlocks m.dmem (frameAt m 536)) q :=
  have hP := h.commit.2.2.2.2.1
  ready_commit hI.link hS hR (tables_poolOff hP hR.toReadyOff hG) (code_off h hI hin hR.ready.tables hG)
    (trace_off hP hR.toReadyOff h.lend hG) h.lend.live hst hpv hr hc ho hq

end

end

#guard_axioms tables_poolOff
#guard_axioms code_off
#guard_axioms trace_off
#guard_axioms ready_from2656

end ProverAsm.Contract.Prove.EntryImage
