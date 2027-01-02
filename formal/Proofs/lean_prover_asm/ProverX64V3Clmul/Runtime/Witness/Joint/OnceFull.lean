import ProverX64V3Clmul.Execute.ExecOnce.Head
import ProverX64V3Clmul.Execute.ExecOnce.EntryShared
import ProverX64V3Clmul.Execute.ExecOnce.ExitUnmask
import ProverAsm.Witness.FullBuild
import ProverAsm.Heavy

/-!
# `execute_once` where the heap is full (x86-64)

With a full heap of the model library, the first allocation of `execute_once`, `calloc` for its index table, returns null, and the run is at `raw_vec::handle_error` (`once_stops`). So **no run from this call comes to a setup** of `TOPOLOGY` or `POOL` (`once_off`).

It is for a witness with fewer than two streams, a main frame below the bound and a program that is not empty. **Nothing here is about a run that completes the call or a setup.**
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Runtime.LibcWitness (wrt)
open ProverAsm.Witness.StopRun
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Runtime (AllocAbort)

section
variable [Host] {k nc h : Nat} {c : Call}

/-- **The entry's facts for another runtime** whose state owns less. -/
theorem entry_change (he : Entry c) {rt : Runtime} {σ : RtState} (hown : ∀ p, σ.own p → c.σ.own p) (hok : RtPre rt (c.S + frameSize) σ c.m0) : Entry { c with rt := rt, σ := σ } := by
  have ar : ∀ {a : BitVec 64} {n : Nat}, c.fr.Area a n → (Call.fr { c with rt := rt, σ := σ }).Area a n := fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun i hi ho ↦ h4 i hi (hown _ ho)⟩
  exact {
    ok := hok
    df := he.df
    align := he.align
    res := ar he.res
    resGot := he.resGot
    vec := ar he.vec
    vecGot := he.vecGot
    prog := ar he.prog
    pub := ar he.pub
    args := he.args
    mf := he.mf
    len := he.len
    witNw := he.witNw
    wit := fun i hi ↦ ⟨ar (he.wit i hi).1, (he.wit i hi).2⟩
    tmpl := ⟨ar he.tmpl.1, he.tmpl.2⟩
    names := fun i hi ↦ ⟨(he.names i hi).1, fun p hp ↦ ⟨((he.names i hi).2 p hp).1, fun hn ↦ ar (((he.names i hi).2 p hp).2 hn)⟩⟩
    nameLen := he.nameLen
    sites := ⟨he.sites.1, fun q hq ↦ ar (he.sites.2 q hq)⟩
    errBytes := he.errBytes
    errAreas := fun r hr ↦ ar (he.errAreas r hr) }

/-- **With a runtime that gives no block the call stops at its first allocation.** `hlive`: the live blocks are always those of the entry. -/
theorem once_stops (hp : Placed code k) (hcal : CallocSpec c.rt c.S) (he : Entry c) (he1 : Entry1 c nc h) (hlive : ∀ σ d, c.rt.Inv σ d → σ.live = c.σ.live) (hn : c.n < 2) (hmf : c.mf < maxCells) (hnc : 0 < nc) :
    Eventually (step1 Host.exe) AllocAbort ⟨c.m0, Host.addrOf k⟩ := by
  -- the index table would be a live block that the entry did not have
  have none : ∀ {g : Nat → BitVec 64} {st : MachineState}, ¬ AtC k c sz (PSz c nc) g st := fun {g st} hA ↦ by
    obtain ⟨σ', bl, hrt, hI⟩ := hA.p.rt
    rcases hI with ⟨h0, -⟩ | ⟨-, rfl, -⟩
    · omega
    have hb : ((g 32, 4 * nc) : BitVec 64 × Nat) ∈ c.σ.live := hlive _ _ hrt.at'.1 ▸ (hrt.live _).2 (.inl (List.mem_singleton_self _))
    have h0 : 0 < 4 * nc := by omega
    have hl : LiveApart c.σ c.m0.dmem := he.ok.2.2.1
    rcases ((hrt.handed _ (List.mem_singleton_self _)).2.2 0 h0).1 with h | h | h
    · exact hl.1 _ hb 0 h0 h
    · have h1 := (hl.2.2 _ hb).1 0 h0
      rw [Option.isNone_iff_eq_none.1 h] at h1
      cases h1
    · exact h
  refine (entry_step hp he (entry_at he)).bind fun s1 h ↦ ?_
  rcases h with ⟨g, hA⟩ | ⟨g, hA⟩ | ⟨g, hA, -⟩
  · obtain ⟨_, _, -, h⟩ := hA.p.rt
    rcases h with ⟨-, h, -⟩ | ⟨-, -, ⟨i, hi, j, hj, -⟩, -⟩
    · exact absurd hmf (Nat.not_lt_of_le h)
    · omega
  · refine (ok_step hp he he1 hcal hA).bind fun s2 h ↦ ?_
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact (none h).elim
    · exact (calRet_step hp he h).mono fun _ h ↦ h.resolve_left fun ⟨_, h⟩ ↦ none h
  · have h1 := hA.p.ge
    have h2 := hA.p.lt
    omega

end

section
variable [H : Host]

omit H in
private theorem once_apart : apartSetups code = true := by decide +kernel

/-- **The call of `execute_once` with a full heap comes to no setup.** -/
theorem once_off {k kl B S : Nat} {V : ExecVocab} {Z M : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {PR : ProgramRepr} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool}
    (hS : SetupsPlaced) (hlib : ∀ a, ¬ Host.library.entry a) (hR : Host.refuses) (hb : m.fsBase = Host.tp) (hdf : DfKept) (hp : Placed code k) (hl : Placed lib0 kl) (h : ExecuteOncePre V Z σ0 m0 PR (wrt B) (S + frameSize) σ M x program bl seg m) (hf : Full m.dmem)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hC : OnceConsts Z σ0 m0) (hP : ProgramLaws PR) (hN : NameLaw PR) (h1 : 0 < program.decoded.prog.length) (h2 : program.decoded.witness.length < 2)
    (h3 : program.decoded.mainFrame < maxCells) : OffSetups ⟨m, Host.addrOf k⟩ := by
  refine off_of_masked hS hlib hb ?_
  obtain ⟨he, he1, -⟩ := entry_of_shared h hsp hv hC hP hN
  let c : Call := { onceCall V (wrt B) S σ M program m with rt := fullRt B σ.live, σ := σ }
  have hc : Entry c := entry_change he (fun _ ho ↦ .inl ho) ⟨h.rt.1, ⟨h.rt.2.1, hf, rfl⟩, h.rt.2.2⟩
  have hc1 : Entry1 c program.decoded.prog.length program.decoded.hints.length := ⟨he1.code, he1.codeLt, he1.hints, he1.hintsFit⟩
  have hn : c.n < 2 := Nat.lt_of_le_of_lt (Nat.le_of_eq (List.length_map _)) h2
  have r := @once_stops (H.mask (AtBad AtSetup)) k program.decoded.prog.length program.decoded.hints.length c (hp.mask fun i hi hz ↦ clear_setups hS once_apart _ hp i hi hz)
    (@calloc_full_spec (H.mask (AtBad AtSetup)) kl B S σ.live (hl.mask fun i hi hz ↦ clear_setups hS lib_apart _ hl i hi hz) hdf.mask hR) (by rw [mask_inst]; exact hc) (by rw [mask_inst]; exact hc1) (fun _ _ h ↦ h.2.2) hn h3 h1
  rw [mask_addrOf, allocAbort_mask] at r
  exact r

end

#guard_axioms once_off

end ProverX64V3Clmul.Runtime.Witness.Joint
