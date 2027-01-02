import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Real
import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.ToSetup
import ProverX64V3Clmul.Runtime.Witness.Joint.States.ColdFull
import ProverX64V3Clmul.Runtime.Witness.Joint.BuildRun.Stops
import ProverX64V3Clmul.Execute.SegRun.Top.SitePlace
import ProverAsm.Witness.AllStates
import ProverAsm.Heavy

/-!
# The call of `segments::run` in a process with no pool

**`cold_real`**: on the host `StopLib.hostS`, where the code and the library of both setups have their contracts, the call that `execute_once` makes for a program of one `XOR`, from the built state of `SegCallBuilt.lean`. `TOPOLOGY` says two threads, and no pool is set up.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End.Repr (shimShape callRepr)
open ProverAsm.Witness ProverAsm.Witness.CallerCall ProverAsm.Witness.CallerProgram ProverAsm.Witness.States ProverAsm.Witness.StopRun
open ProverAsm.Witness.PlaceCells ProverAsm.Witness.Place.All
open ProverAsm.Runtime.Spawn (StartRefused)
open ProverX64V3Clmul.DispKit (SetupParts)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.SegRun.Top

attribute [local instance high] instLabelsOfHost
attribute [local instance] shimShape

/-- The functions that the dispatch runs up to the setup's first allocation are on the host. -/
theorem kick_code : @KickCode StopLib.hostS := by
  let _ : Host := StopLib.hostS
  exact {
    setups := BuildRun.Cold.setups_placed
    ends := endsS
    closure := StopLib.placedS (f := Place.Pool1.fParallelPoolClosure02) (StopLib.inPool1 _ (by simp [Place.Pool1.fns]))
    once := StopLib.setupCodeS.once
    libc := StopLib.libc_in
    clear := clearP
    pool := StopLib.poolS_ne }

section
set_option maxHeartbeats 1000000 -- one theorem takes the whole chain of built states

/-- **There is a call of `segments::run` with no pool**, two threads in `TOPOLOGY`, the heap with room, the conditions' code and library, and no byte of memory at `2 ^ 32` or above. -/
theorem cold_real : ∃ (_ : Host) (c : SegRun.Top.Ctx) (tls : BitVec 64) (off Sw : Nat) (I : Image) (line : BitVec 64 × Nat) (kl : Nat), Real c tls off Sw ∧ c.σ0.tls 1 = 0 ∧ Cold c I off line c.σ0 c.bl0 c.m0.dmem ∧
    ColdWrites c off line ∧ (∀ p, (c.m0.dmem.get? p).isSome → p.toNat < 2 ^ 32) ∧ SetupParts c.rt tls off kl StartRefused ∧ KickCode := by
  let _ : Host := StopLib.hostS
  obtain ⟨_⟩ := WarmProve.end_exists
  have hF := StopLib.hostFactsS
  have hX : LaterCall.InWindows := fun l hl ↦ StopLib.windowsS l hl
  obtain ⟨kl, hL⟩ := library_premises
  obtain ⟨_, LP⟩ := hL (startOf cellsAt scratchDtpoffLabel)
  obtain ⟨kp, hp⟩ := PlacedLists.proveFns_of (fun _ h ↦ StopLib.placedS h) (ProverX64V3Clmul.Prove.CpuProve.entryLabel, _) (List.mem_of_getElem? (i := 0) rfl)
  obtain ⟨cd, hcd⟩ := PlacedLists.proveFns_of (fun _ h ↦ StopLib.placedS h) (ProverX64V3Clmul.Prove.CpuProveExecution.entryLabel, _) (List.mem_of_getElem? (i := 1) rfl)
  obtain ⟨d, H⟩ := cold_state (ws := shimWords) hF hX
  have hsc := H.sharedCall shaped_shim hF hX
  have hmade : ProverX64V3Clmul.Shim.StartProgram EntryLoaded.wInput wProgram := (ProverX64V3Clmul.Shim.startProgram_iff CallInput.valid_input).2 ⟨spelled, program_of⟩
  have hlock : (envLockLabel, 12) ∈ proveImageAll.statics := by decide +kernel
  obtain ⟨k, ks, ke, km, m1, y, es, E⟩ := exec_premises_from (B := 2400) LP.list LP.more (H.start shaped_shim hF hX LP.link.path 2400) (H.loaded hF hX LP.list) hmade CallInput.valid_input CallInput.executes LP.contracts LP.df
    LP.getenv LP.worker ((hsc.image.imageLink LP.link.path).link.noWrap _ (List.mem_append_right _ (List.mem_map.2 ⟨_, hlock, rfl⟩))) (fun _ h ↦ False.elim h) rfl
  obtain ⟨t0, j0, -, -, -, hpre, hheap, hrsp, hT', hle0, same0⟩ := ready_from E hp (PlacedCode.runCode LP.list LP.more hcd).executeWith hsc (H.tables hF hX) (by decide) (contracts_up LP.contracts.1 (by decide)).1 rfl H.inv (H.topology hF hX) rfl
  obtain ⟨t, j, c, R, H1, r, bl1, tab, htr, -, hbs, hj, -, ⟨L, F, -, hst, -, -, hpool, -, -⟩, -, -, -, -, -, htls, ⟨h1, h2, h3, W, hE⟩, hr, ⟨n1, n2, n3⟩, hh, hle, same1⟩ :=
    seg_call_low_meets E hpre hheap hrsp hT' rfl rfl rfl rfl
  have hB : c.rt.budget = 2400 := h1 ▸ rfl
  have hR0 : (rspOf (mF d)).toNat = 0x40000008 := rfl
  -- a static's byte, and one above the stack, is as at the call of `cpu::prove`
  have keep : ∀ q : BitVec 64, (0x1000000 ≤ q.toNat ∧ q.toNat < 0x10000000) ∨ 0x40001000 ≤ q.toNat → c.m0.dmem.get? q = d.get? q := fun q hq ↦ by
    refine (same1 q (fun ho ↦ ?_) fun hx ↦ ?_).trans (same0 (fun hx ↦ ?_) (fun hx ↦ ?_) fun l hl hx ↦ ?_)
    · have := ownK ho
      omega
    · unfold InRange at hx
      bv_omega
    · have := stack_atF (d := d) hx
      omega
    · have := object_atF (d := d) (o := (0x28000500#64, 296)) List.mem_cons_self hx
      omega
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
      have := slot_low hF hl hi
      omega
  have static : ∀ {s : Label × Nat}, s ∈ proveImageAll.statics → ∀ q, InRange (addrOf s.1) s.2 q → c.m0.dmem.get? q = d.get? q := fun hs q hq ↦ by
    have := ColdFill.static_low hF hs hq
    exact keep q (.inl (by omega))
  have hun : PoolUninit c.m0.dmem := (H.uninit hF hX).of_agree fun i hi ↦ by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact static ColdFill.dispatch_statics.1 _ (ProverAsm.Runtime.inRange_add (by show 8 + i < 16; omega))
  have hcnt : WordAt c.m0.dmem (addrOf ProverAsm.Runtime.X64.PoolInit.threadIdCounterLabel) 8 0 := (H.counter hF hX).of_agree fun i hi ↦ static counter_static _ (ProverAsm.Runtime.inRange_add hi)
  rcases hpool.pool hr with ⟨P, l, A, -⟩ | ⟨I, off', line, C, hoff, hl⟩
  · exact absurd (hun.2.symm.trans (A.ready.1.2.1 (by rw [h3])).pool.2.1.2) (by decide)
  have ho : BitVec.ofNat 64 (startOf cellsAt scratchDtpoffLabel) = BitVec.ofNat 64 off' := L.finish.scr.trans C.cold.loader.scratch.symm
  replace C := C.withOff ho
  refine ⟨_, c, _, startOf cellsAt scratchDtpoffLabel, 54288, I, line, kl, {
    rt := ⟨_, h1⟩
    stack := by rw [hB]; exact h2
    threads := h3
    noLib := fun _ h ↦ h
    refuses := trivial
    base := by have h := (htr.base j).trans hbs; rw [hj] at h; exact h
    start := hst
    lib := by rw [hB]; exact L
    launch := by rw [hB]; exact F
    readsOff := hr
    tls0 := htls
    heap := hh
    low := fun q ⟨g, hg, hq⟩ ↦ by
      obtain ⟨r', hr', hq'⟩ := (cov_segImage g hg).byte hq
      have hr2 : r' ∈ proveImage.fixed ∨ r' ∈ execOnly.readOnly := by
        simp only [execImage, Image.fixed, Image.readOnly, Image.loaderWords, Image.add, ProverAsm.Statement.tableRegions, List.map_append, List.mem_append] at hr' ⊢
        simp only [execOnly, List.map_nil, List.not_mem_nil, or_false, false_or] at hr' ⊢
        tauto
      have hr3 : r' ∈ entryImage.fixed := hr2.elim (fun hr ↦ proveAll_sub_entry.fixed (prove_sub_all.fixed hr)) fun hr ↦ List.mem_append_left _ (execOnly_sub_entry.readOnly hr)
      have := LaterCall.region_lt hF hX (List.mem_append_left _ hr3) hq'
      omega
    topo := n1
    aligned := n2
    runtime := by rw [hB, h1]; exact E.runtime.withBudget
    df := by rw [hB, h1]; exact .of_contracts StopLib.dfKeptS E.runtime.withBudget
    list := LP.list
    linked := Frozen.P06.eventsLinked_of LP.list LP.more (H.loaded hF hX LP.list)
    worker := by rw [hB]; exact E.worker }, C.cold.threads 1 Nat.one_pos, ⟨C, hoff, hpool.clear hr, hcnt⟩,
    fun q hq ↦ hl q (hq.imp_right (Or.imp_right (Or.imp_left fun h ↦ scratchCell_off ho (c.σ0.tls 0) ▸ h))), fun p hp ↦ ?_, by rw [h1]; exact LP.parts, kick_code⟩
  by_contra hc
  rw [keep p (.inr (by omega))] at hp
  have := (H.below p).1 hp
  omega

end

#guard_axioms cold_real

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
