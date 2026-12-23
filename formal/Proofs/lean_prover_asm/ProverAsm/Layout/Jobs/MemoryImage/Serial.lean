module

public import ProverAsm.Layout.Jobs.MemoryImage.Run
public import ProverAsm.Heavy
public meta import ProverAsm.Layout.Jobs.MemoryImage.Walks

/-!
# The memory image's closure called directly

`layout::build` calls the memory image's closure directly at directive `2335` when it does not dispatch
(fewer than `2048` cells, or one thread): `closure(&env, 0, cells / 1024)`, on the claim `[0, ⌊cells / 1024⌋)`
of the worker running it.

- `empty_run`: on a claim with `stop ≤ start` the closure returns at once (`wZ`: its prologue, the
  emptiness test, its epilogue), memory changed only on its stack, the runtime as it was;
- `memoryImage_serial`: the direct call's contract, the claim `[0, ⌊cells / 1024⌋)`: `empty_run` when it is
  empty, the trampoline's contract (`memoryImage_spec`, from `memcpy`'s contract with `S'` bytes of stack)
  otherwise. The closure needs `480` bytes of stack of its own, above `memcpy`'s `S'`; the caller's call
  takes `8` more.
-/

namespace ProverAsm.Layout.Jobs.MemoryImage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Witness.Closure5Closure2
open ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (unwrittenCellLabel)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Runtime (df_then rtStep_of_offRt)

public section

section
variable [Host] {k : Nat}

/-- **An empty claim**: from the entry, the claim `[start, stop)` empty, the closure returns at once, memory
changed only on its stack (`480` bytes), the callee-saved registers kept and the direction flag clear: the
claim's post with the runtime as it was. -/
theorem empty_run (hp : Placed code k) (hdk : DfKept) {S : Nat} (hS : 480 ≤ S) {rt : Runtime}
    {T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {y : MemoryImageEnv} {vt cell : BitVec 64}
    {mem : ProverAsm.Model.Witness.Columns.Memory} {gpow : Array LeanVM.Parameters.K} {cells : Nat}
    {c : Claim} (hc : c.stop ≤ c.start) {σ : RtState} {lines : Nat → BitVec 64 × Nat} {m : MachineData}
    (hpre : ClaimPre S (memoryImageJob y.data vt cells) cell (MemoryImageInv y mem gpow cells)
      (MemoryImageJ y mem gpow cells) (fun _ _ ↦ True) c m)
    (hrt : RtAt rt σ m.dmem) (htls : TlsScratch σ T tbs off lines m.dmem)
    (hoff : ∀ p, MemoryImageJ y mem gpow cells p ∨ scratchRet m S p → OffRt σ T tbs off lines p) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ClaimPost S (wordsEff y.cols 1024 cells (memVal mem gpow)) Eq σ σ T lines lines c m st.data ∧
      RtStep rt T tbs off σ lines σ lines m st.data)
      ⟨m, Kraken.label! memoryImageTrampoline⟩ := by
  obtain ⟨hrdi, hrsi, hrdx, hst, -, hJ, -, hinv, -, hdf⟩ := hpre
  let x : Ctx := ⟨m, rt, S, 0, T, tbs, off, σ, lines, y, vt, cell, mem, gpow, cells, c⟩
  have hx : Ok x := ⟨hrdi, hrsi, hrdx, hst, hJ, hinv, hdf, hrt, htls, hoff, hS⟩
  have hX : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := hx.lo_toNat
  have hF : (rspOf m - 480#64).toNat = (rspOf m).toNat - 480 := hx.fr_toNat
  have hA : At2 k m 480 x.Out (fun _ _ ↦ False) entry (fun _ _ ↦ True) (gE m)
      ⟨m, Kraken.label! memoryImageTrampoline⟩ := entry_at hp hx trivial
  have hcalls : ∀ r : Reg64, (entry.envAt k (gE m) m).vars r.idx = reg m r := hA.fixed.regs
  -- The walk: the emptiness test holds, so the epilogue and the return.
  have hrun : Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      Saved m st.data ∧ SameOutside m.dmem st.data.dmem (scratch m S))
      ⟨m, Kraken.label! memoryImageTrampoline⟩ := by
    refine At2.walk hp hA wZ_leaves ⟨trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨_, hc', _⟩ ↦ ?_, trivial⟩
    · obtain ⟨hpc', hsp', hsv, -⟩ := At2.exit hA hm hpc wZ_exit
      refine .done _ ⟨hpc', hsp', hsv, fun p hp' ↦ ?_⟩
      refine hm.sameOutside_within hA.wf wZ_within p fun ⟨q, hq, b, sz, hb, hlo, hhi⟩ ↦ hp' ?_
      simp only [List.mem_singleton] at hq
      subst hq
      rcases entry_regions hb with ⟨-, rfl, rfl⟩ | ⟨h0', -⟩ | ⟨h0', -⟩ | ⟨h0', -⟩
      · have e17 : gE m 17 = rspOf m - 480#64 := gE_17 m
        rw [e17, hF] at hlo hhi
        simp only at hlo hhi
        unfold scratch InRange
        rw [BitVec.toNat_sub, hX]
        have := p.isLt
        omega
      all_goals cases h0'
    · exfalso
      have hc1 : zc.eval (entry.envAt k (gE m) m) = false := hc'.1
      have e4 : (entry.envAt k (gE m) m).vars 4 = reg m .rsi := hcalls .rsi
      have e3 : (entry.envAt k (gE m) m).vars 3 = reg m .rdx := hcalls .rdx
      have hz : zc.eval (entry.envAt k (gE m) m) = !((reg m .rsi).ult (reg m .rdx)) := by
        show (!(CmpOp.apply .ult .W64 ((entry.envAt k (gE m) m).vars 4)
          ((entry.envAt k (gE m) m).vars 3))) = _
        rw [e4, e3, CmpOp.apply, low_W64, low_W64]
      rw [hz] at hc1
      have : (reg m .rsi).toNat < (reg m .rdx).toNat := by simpa [BitVec.ult] using hc1
      omega
  refine df_then hdk hrun fun st ⟨hpc, hsp, hsv, hso⟩ hdf' ↦ .done _ ⟨hpc, hsp, ⟨⟨m.dmem, ?_, ?_⟩, hsv, ?_⟩, ?_⟩
  · simp [wordsEff, loopEff, Nat.sub_eq_zero_of_le hc]
  · exact hso.mono fun p h ↦ .inl h
  · exact hdf'.trans hdf
  · exact rtStep_of_offRt hrt htls hsv.2 hso fun p h ↦ hoff p (.inr (by
      unfold scratch InRange at h; unfold scratchRet InRange; omega))

/-- **The direct call of the memory image's closure** (directive `2335`): on the claim `[0, ⌊cells / 1024⌋)` of
a worker `w < T`, with `S ≥ S' + 480` bytes of stack and `memcpy`'s contract with `S'`, the closure returns with the
claim's effect (the blocks' words of the four columns) and the runtime's state as the contract states it, or
stops (a failed bound check). When the claim is empty it returns at once (`empty_run`). -/
theorem memoryImage_serial (hp : Placed code k) (hdk : DfKept) {S S' : Nat} (hS : S' + 480 ≤ S)
    (hmc : MemcpySpec S') {rt : Runtime} {off : Nat} {cell : BitVec 64} {T : Nat} {tbs : Nat → BitVec 64}
    {y : MemoryImageEnv} {vt : BitVec 64} {mem : ProverAsm.Model.Witness.Columns.Memory}
    {gpow : Array LeanVM.Parameters.K} {cells w : Nat} (hw : w < T) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) :
    SpecOrStop (Kraken.label! memoryImageTrampoline)
      (fun m ↦ ClaimPre S (memoryImageJob y.data vt cells) cell (MemoryImageInv y mem gpow cells)
          (MemoryImageJ y mem gpow cells) (fun _ _ ↦ True) ⟨0, cells / 1024, w⟩ m ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        ∀ p, MemoryImageJ y mem gpow cells p ∨ scratchRet m S p → OffRt σ T tbs off lines p)
      (fun m m' ↦ ∃ σ' lines', ClaimPost S (wordsEff y.cols 1024 cells (memVal mem gpow)) Eq σ σ' T lines lines'
          ⟨0, cells / 1024, w⟩ m m' ∧ RtStep rt T tbs off σ lines σ' lines' m m') := by
  intro m ⟨hpre, hrt, htls, hoff⟩
  by_cases hn : cells / 1024 = 0
  · refine (empty_run hp hdk (by omega) (c := ⟨0, cells / 1024, w⟩) (by simp [hn]) hpre hrt htls hoff).mono
      fun st ⟨hpc, hsp, hpost, hstep⟩ ↦ .inl ⟨hpc, hsp, σ, lines, hpost, hstep⟩
  · refine (memoryImage_spec hp hS hmc rt off cell T tbs y vt mem gpow cells (fun _ _ ↦ True) ⟨0, cells / 1024, w⟩
      ⟨Nat.pos_of_ne_zero hn, le_rfl, hw⟩ σ lines m
      ⟨hpre, ⟨fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩, hrt, htls, hoff⟩).mono fun st h ↦ ?_
    rcases h with ⟨hpc, hsp, σ', lines', hpost, hstep, -⟩ | h
    · exact .inl ⟨hpc, hsp, σ', lines', hpost, hstep⟩
    · exact .inr h

end

end

#guard_axioms empty_run
#guard_axioms memoryImage_serial

end ProverAsm.Layout.Jobs.MemoryImage
