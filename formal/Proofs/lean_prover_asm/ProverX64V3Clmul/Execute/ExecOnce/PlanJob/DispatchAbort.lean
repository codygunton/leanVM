module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceCallees
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Join
public import ProverX64V3Clmul.Execute.ExecOnce.SeedStops
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Heavy

/-!
# `Plan::new`'s dispatch does not stop at `resume_unwind` (x86-64)

The claims stop only at a failed allocation (`once_claim`), and that set of stops may be a dispatch's (`allocAbort_ok`).

- `plan_ready_abort`: with the runtime set up, on the caller's thread or through the pool: 381, or a failed allocation.
- `plan_381_abort`: with the setups, from 244. The other stops are the setups': one inside a setup, or a capacity overflow, which `SetupStops.alloc` asks for.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Topo
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverX64V3Clmul.DispKit (SetupStopIn setupStops_tied eventually_tied)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

variable [Host] {rt : Runtime} {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64} {N : Nat} {tb cell : BitVec 64} {off T n Sd : Nat}
  {σs : RtState} {ms : MachineData} {r r1 : RtState} {H H1 M Hq : BitVec 64 → Prop} {g : Nat → BitVec 64} {st s : MachineState} {d1 : MachineData} {t : Option GPowHdr}
  {p wp : BitVec 64} {sc : Scratches} {bl : List Region} {R : BitVec 64 → Prop}

/-- **The dispatch with the runtime set up** (371 or the lock, to 381) stops only at a failed allocation. `hs1`: the two places where `plan_enter` ends. -/
theorem plan_ready_abort (hp' : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hS : 8 ≤ c.S) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (R0 : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) (E : Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T)
    (hHq : ∀ q, H q → Hq q) (hrt : c.fr.RtNow (plainView r Hq) (eoBlks g hs bl) st.data) (hk : c.fr.Keeps st.data)
    (hH : EoHints c nc hs ctrl N (hintPtr c ctrl N)) (hM : HintMapAt R c.m0.dmem c.prog hs ctrl N) (hG : EoGot c nc hs (hintPtr c ctrl N)) (hro : EoPlanRo c)
    (hvt : EoVt c) (hSd : Sd + drainFrame ≤ c.S) (hbud : rt.budget + 656 ≤ Sd) (hd : DrainSpecMachine rt Sd cell off) (hL : LoneLib rt tb) (hcode : OnceCode)
    (hs1 : (s.pc = Host.addrOf (k + 371) ∧ HeadS c tb d1 s.data) ∨
      ∃ p wp sc M t, AtLock k c tb cell off σs ms ((hs.length + 1023) / 1024) T r1 H1 d1 p wp sc M t s) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨
      At381 k rt c tb off (readyVocab tb cell off σs ms) (eoPlan c g hs.length) (eoLists nc hs) R r H st.data st') s := by
  have hcl : ∀ tb', ClosFn rt Sd tb' AllocAbort := once_claim hcode hbud fun _ h ↦ h
  rcases hs1 with ⟨hpc, h⟩ | ⟨p, wp, sc, M, t, A⟩
  · exact plan_inline hp' he he2 hS hA R0 E hHq hrt hk hH hM hG hro (by omega) hL (hcl tb) hpc h
  -- the walk's blocks are no shared memory, and off the stack
  have ag := eo_agree he R0 E A.st hHq hrt hk
  have block : ∀ {b : Region}, b ∈ eoBlks g hs bl → ∀ {q}, InRange b.1 b.2 q → ¬ H1 q ∧ ¬ OnStk c q := fun hb _ hq ↦ by
    obtain ⟨a1, a2, a3, a4, -⟩ := block_free he hHq hrt hb hq
    exact ⟨(quiet_byte R0 E A.st a1 a2 a3 a4).2.2.2, a4⟩
  have hSl : ∀ q, (eoPlan c g hs.length).Slots 0 (eoPlan c g hs.length).tasks q → ¬ H1 q ∧ ¬ OnStk c q := fun q hq ↦
    block (mem_chBlk (pos_of_in (slot_in hq))) (slot_in hq)
  -- the pool runs the job to 378
  refine (plan_lock hp' he he2 hA R0 E hHq hrt hk hH hG hro hvt hSd (by omega) allocAbort_ok hd hcl A).bind fun s2 h2 ↦ ?_
  rcases h2 with h2 | ⟨σ1, l1, X⟩
  · exact .done _ (.inl h2)
  refine (clear_run hp' he hS E.real (site_378 he hA E A hSd (fun q hq ↦ (hSl q hq).2) X)).mono fun s3 ⟨a1, a2, a3, a4, a5, a6⟩ ↦
    .inr ⟨a1, a2, a3, fun x hx ↦ (a4 x hx).trans ?_, ?_⟩
  · show d1.regs.get64 x = st.data.regs.get64 x
    rw [E.regs]
  -- what the job reads is no shared memory
  obtain ⟨m1, m2⟩ := env_mem he he2 hA hrt hH hG hro ag
  have hJ : ∀ q, planJ s.data.dmem (eoPlan c g hs.length) (eoLists nc hs) (hintPtr c ctrl N) q → ¬ H1 q := by
    rintro q (hq | hq)
    · rcases m2 q hq with ⟨o, h1, h2, rfl⟩ | hq | ⟨a, n, ha, -, hq⟩
      · exact (E.real.stk _ (he.ok.frame_scratch (ProverAsm.Runtime.inRange_add (show o < frameSize + 8 by have : frameSize = 2896 := rfl; omega)))).2.2.1
      · exact (block (mem_evBlk (pos_of_in hq)) hq).1
      · obtain ⟨a1, a2, a3, a4⟩ := area_free he hHq hrt hk ha hq
        exact (quiet_byte R0 E A.st a1 a2 a3 a4).2.2.2
    · exact (hSl q hq).1
  obtain ⟨H2, bs, ph, D⟩ := site_done he E.real A hSd X hJ (plan_slot_in m1.slotsNW) a6 a5
  exact ⟨r1, H1, d1, T, _, _, σ1, H2, bs, ph, E, fun q hq ↦ names_in he hA hH hM ag hq, D⟩

/-- **`Plan::new`'s dispatch** (244 to 381) ends at 381 or at one of these stops of its run: a failed allocation; a capacity overflow; or a stop inside one of the two setups, at no
allocation failure's entry. The claims add no `resume_unwind`. -/
theorem plan_381_abort (hp' : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hvn : NoWrap (addrOf eoK.vt) (vtableCall + 8)) (hdk : DfKept) {St Sp : Nat}
    (hSt : St + 8 ≤ c.S) (hSp : Sp + 8 ≤ c.S) (htopo : TopologyInitSpec rt St tb) (hpool : PoolInitSpec rt Sp tb off) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (R0 : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) (hHq : ∀ q, H q → Hq q) (hrt : c.fr.RtNow (plainView r Hq) (eoBlks g hs bl) st.data) (hk : c.fr.Keeps st.data)
    (hH : EoHints c nc hs ctrl N (hintPtr c ctrl N)) (hM : HintMapAt R c.m0.dmem c.prog hs ctrl N) (hG : EoGot c nc hs (hintPtr c ctrl N)) (hro : EoPlanRo c)
    (hvt : EoVt c) (hSd : Sd + drainFrame ≤ c.S) (hbud : rt.budget + 656 ≤ Sd) (hd : DrainSpecMachine rt Sd cell off) (hL : LoneLib rt tb) (hcode : OnceCode) :
    Eventually (step1 Host.exe) (fun st' ↦ At381 k rt c tb off (readyVocab tb cell off σs ms) (eoPlan c g hs.length) (eoLists nc hs) R r H st.data st' ∨ AllocAbort st' ∨
      (st'.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st'.data .rdi = 0) ∨ (SetupStopIn rt tb off st st' ∧ ¬ AtAllocFailure st')) st :=
  eventually_tied ((plan_381 (Cs := AllocAbort) hp' he he2 hvn hdk (setupStops_tied fun _ h ↦ coldStopIn_split h) (fun _ h ↦ .inl (.inl h)) hSt hSp htopo hpool hA R0 hHq hrt hk hH hM hG
    hro hvt hSd (by omega) allocAbort_ok hd hL (once_claim hcode hbud fun _ h ↦ h)).mono fun _ h ↦ h.symm)

end

#guard_axioms plan_ready_abort
#guard_axioms plan_381_abort

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
