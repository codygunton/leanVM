module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.STrampLoop

/-!
# `step_sums`' sums trampoline meets the pool's contract (x86-64)

**`sumsTrampSpec`**: `for_each_chunks_mut`'s closure for `step_sums`' sums (`sumsTramp`, the pinned
assembly's `.Lfunc_begin226`), placed in the program, meets `SumsTrampSpec`: on every claim it adds,
to each entry of its tasks' whole blocks, each group's fold at the entry's step (`SumsLayout.eff`),
keeps the runtime, keeps no heap and leaves the hole alone, stopping only on an allocation failure
(`JobSpecAlloc`, decision 14(c)). Its callees: `memset` (`MemsetSpec`) and `fold_group::<N>` for
`N` in `8`, `16`, `32`, `64` (`FoldGroupSpec`), each with its stack below the trampoline's frame.
Its own panics are dead: the division by zero (the width is `512`, `edge21`) and a table above `1`
(`.LBB226_28`, every group's table is below `2`, `edge98`); `fold_group`'s slices' bounds panics
are ruled out by `FoldGroupSpec`'s precondition, which the calls discharge from `SumsMem.slots`.

- `blocks`, `groups`, `tasks`: the loops, by induction on the blocks, groups and tasks left;
- `epi`: the epilogue and the return, `ClaimPost`, `RtStep` and the (empty) heap.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.STramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Tramp (RtNow)
open ProverAsm.Statement (AtAllocFailure)
open ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure04 (code)
open ProverX64V3Clmul.KeccakGkr.Prove.VTramp (inLim_one)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (FoldGroupSpec)

public section

variable [Host] {x : Cx} {k : Nat}

namespace Cx

variable (hx : x.Ok)
include hx

/-! ## The epilogue -/

/-- A byte of the frame's locals and saves is on the claim's scratch stack. -/
theorem dirty_scratch {p : BitVec 64} (hp : InRange x.fb fsz p) : scratch x.m0 x.S p := by
  have h1 := hx.st.1
  have h2 := hx.st.2.1
  have hS := hx.hS
  have hfb := fb_toNat hx
  unfold scratch InRange at *
  simp only [fsz] at *
  bv_omega

/-- **The epilogue and the return**: the claim's effect `SumsLayout.eff` on the buffer, memory
elsewhere as at the entry outside the stack and the runtime's, the callee-saved registers, the
runtime's step from `σ` with the workers' scratches kept, no heap, the hole left alone. -/
theorem epi (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out x.BufH c192 (PL x (L192 x)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf x.m0 ∧
      rspOf st'.data = rspOf x.m0 + 8#64 ∧ ∃ σ' lines',
        ClaimPost x.S x.y.eff Eq x.σ σ' x.T x.lines lines' x.c x.m0 st'.data ∧
        RtStep x.rt x.T x.tbs x.off x.σ x.lines σ' lines' x.m0 st'.data ∧
        JobHeap σ' x.T x.tbs x.off lines' (fun _ ↦ []) st'.data.dmem) st := by
  obtain ⟨⟨-, hdf, hrt, hhole⟩, hbuf⟩ := hA.p
  have h0 := region0 (k := k) (A := c192) rfl hA.fixed (d := st.data)
  refine At2.walk hp hA w192 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  obtain ⟨hpc', hrsp', hsv', hso'⟩ := hA.exit hm hpc (lim := []) ok_w192
  have hw : writesWithin w192.S0 [] = true := by
    have := ok_w192
    simp only [exitOk, Bool.and_eq_true] at this
    exact this.2
  have hsame : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p := fun p ↦
    hm.sameOutside_within hA.wf hw p (by rintro ⟨q, hq, -⟩; cases hq)
  obtain ⟨σ', hrtσ, htls, hlive, hown, -⟩ :=
    hrt.frame (hm.kept_ro hA.wf) (W := fun _ ↦ False) (fun p _ ↦ hsame p) fun _ h ↦ h.elim
  have hnew : ∀ p, ¬ NewLive x.σ σ' x.T x.lines x.lines p := fun p ⟨b, hb, hn, hnl, _⟩ ↦ by
    rw [hlive, List.nil_append] at hb
    rcases hn with h | ⟨i, hi, he⟩
    · exact h hb
    · exact hnl i hi he
  have hcell : ∀ i < 8, ¬ InRange x.y.buf (48 * x.y.n) (rspOf x.m0 + BitVec.ofNat 64 i) :=
    fun i hi h ↦ hx.J _ (LibcWitness.slot_scratchRet hx.st hi) (.inr h)
  have hT := x.y.taskRegions hx.mem.buf.2 hcell x.y.tasks
  have hTe := x.y.entry_taskRegions hx.mem.buf.2 hcell
  refine ⟨hpc', hrsp', σ', x.lines, ⟨⟨_, rfl, fun p hp ↦ ?_⟩, hsv', hm.df.trans hdf,
      fun p hp hn ↦ by rw [hsame p]; exact hhole p hp hn⟩,
    ⟨hrtσ, htls, fun i hi p hp ↦ .inr (.inr ⟨i, hi, hp⟩),
      fun b hb _ ↦ by rw [hlive, List.nil_append]; exact hb,
      fun p hp ↦ (hown p hp).elim .inl fun h ↦ .inr (.inl h),
      fun b hb hn ↦ absurd (by rw [hlive, List.nil_append] at hb; exact hb) hn⟩,
    fun b hb ↦ by cases hb⟩
  have hns : ¬ scratch x.m0 x.S p := fun h ↦ hp (.inl h)
  have hnrt : ¬ RtMem x.σ x.T x.lines x.m0.dmem p := fun h ↦ hp (.inr ⟨h, hnew p⟩)
  by_cases hb : x.Buf p
  · -- The buffer: the claim's tasks, block by block.
    rw [hsame p]
    exact x.y.bufAt_end hTe hx.mem.nLog9 hx.mem.n_pos (buf_mapped hx) hx.claim.2.1 hbuf hb
  · -- Elsewhere: as at the entry.
    rw [show x.y.eff x.c x.m0.dmem = regionsEff x.y.task x.y.tasks x.c x.m0.dmem from rfl,
      (regions_confined hT).1 x.c x.m0.dmem p fun h ↦ hb (x.y.regionsW_buf h)]
    refine hso' p fun h ↦ ?_
    rcases h with h | h | h | h
    · rw [List.append_nil] at h
      exact hns (dirty_scratch hx (inLim_one h0 (n := fsz) (fun q hq ↦ by
        replace hq : q ∈ dirtyF := hq
        simp only [dirtyF, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_refl _⟩) h))
    · exact hb h
    · rcases h with h | h
      · exact hnrt (.inl h)
      · refine hns ?_
        have := hx.hS
        unfold scratch InRange at *
        omega
    · exact hnrt (.inr (.inl h))

/-! ## The loops -/

variable {Sm Sf : Nat} (hset : MemsetSpec Sm) (hSm : Sm + fsz ≤ x.S) (hf8 : FoldGroupSpec 8 Sf)
  (hf16 : FoldGroupSpec 16 Sf) (hf32 : FoldGroupSpec 32 Sf) (hf64 : FoldGroupSpec 64 Sf)
  (hSf : Sf + fsz ≤ x.S)

include hf8 hf16 hf32 hf64 hSf

/-- **A group's blocks**: from block `b`'s start, to the next group, past the last group the next
task, or an allocation failure. -/
theorem blocks (hp : Placed code k) : ∀ n {t G b : Nat} {g : Nat → BitVec 64} {st : MachineState},
    8 - b = n → At2 k x.m0 fsz x.Out x.BufH c115 (PL x (L115 x t G b)) g st →
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ ∃ g',
      At2 k x.m0 fsz x.Out x.BufH c98 (PL x (L98 x t (G + 1))) g' st' ∨
      At2 k x.m0 fsz x.Out x.BufH c15 (PL x (L15 x t)) g' st') st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t G b g st hn hA
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hb8, -⟩ := hA.p
    -- From the calls' join: the XORs, then the next block, group or task.
    have after : ∀ {g : Nat → BitVec 64} {st : MachineState},
        At2 k x.m0 fsz x.Out x.BufH c164 (PL x (LR x t G b)) g st →
        Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ ∃ g',
          At2 k x.m0 fsz x.Out x.BufH c98 (PL x (L98 x t (G + 1))) g' st' ∨
          At2 k x.m0 fsz x.Out x.BufH c15 (PL x (L15 x t)) g' st') st := fun h ↦
      (edge164 hx hp h).bind fun _ ⟨_, h1⟩ ↦ (edge170 hx hp h1).bind fun _ ⟨_, h2⟩ ↦ by
        rcases h2 with h2 | h2 | h2
        · exact ih (8 - (b + 1)) (by omega) rfl h2
        · exact .done _ (.inr ⟨_, .inl h2⟩)
        · exact .done _ (.inr ⟨_, .inr h2⟩)
    refine (edge115 hx hp hA).bind fun _ ⟨_, h1⟩ ↦ ?_
    rcases h1 with h1 | h1 | h1 | h1
    · exact (edge144 hx hp hf8 hSf h1).bind fun _ h2 ↦ h2.elim
        (fun ⟨_, h2⟩ ↦ (edge153 hx hp h2).bind fun _ ⟨_, h3⟩ ↦ after h3) fun h ↦ .done _ (.inl h)
    · exact (edge135 hx hp hf16 hSf h1).bind fun _ h2 ↦ h2.elim
        (fun ⟨_, h2⟩ ↦ (edge142 hx hp h2).bind fun _ ⟨_, h3⟩ ↦ after h3) fun h ↦ .done _ (.inl h)
    · exact (edge155 hx hp hf64 hSf h1).bind fun _ h2 ↦ h2.elim
        (fun ⟨_, h2⟩ ↦ after h2) fun h ↦ .done _ (.inl h)
    · exact (edge127 hx hp hf32 hSf h1).bind fun _ h2 ↦ h2.elim
        (fun ⟨_, h2⟩ ↦ (edge133 hx hp h2).bind fun _ ⟨_, h3⟩ ↦ after h3) fun h ↦ .done _ (.inl h)

/-- **A task's groups**: from group `G`'s start, to the next task or an allocation failure. -/
theorem groups (hp : Placed code k) : ∀ n {t G : Nat} {g : Nat → BitVec 64} {st : MachineState},
    x.y.gs.length - G = n → At2 k x.m0 fsz x.Out x.BufH c98 (PL x (L98 x t G)) g st →
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ ∃ g',
      At2 k x.m0 fsz x.Out x.BufH c15 (PL x (L15 x t)) g' st') st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t G g st hn hA
    obtain ⟨-, -, -, -, -, -, -, -, -, hG, -⟩ := hA.p
    refine (edge98 hx hp hA).bind fun _ ⟨_, h1⟩ ↦
      (blocks hx hf8 hf16 hf32 hf64 hSf hp _ rfl h1).bind fun _ h2 ↦ ?_
    rcases h2 with h2 | ⟨_, h2 | h2⟩
    · exact .done _ (.inl h2)
    · exact ih (x.y.gs.length - (G + 1)) (by omega) rfl h2
    · exact .done _ (.inr ⟨_, h2⟩)

include hset hSm

/-- **The claim's tasks**: from task `t`'s start, to the epilogue or an allocation failure. -/
theorem tasks (hp : Placed code k) : ∀ n {t : Nat} {g : Nat → BitVec 64} {st : MachineState},
    x.c.stop - t = n → At2 k x.m0 fsz x.Out x.BufH c21 (PL x (L21 x t)) g st →
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ ∃ g',
      At2 k x.m0 fsz x.Out x.BufH c192 (PL x (L192 x)) g' st') st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t g st hn hA
    obtain ⟨-, ⟨-, htl, -⟩, -⟩ := hA.p
    have next15 : ∀ {g : Nat → BitVec 64} {st : MachineState},
        At2 k x.m0 fsz x.Out x.BufH c15 (PL x (L15 x t)) g st →
        Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ ∃ g',
          At2 k x.m0 fsz x.Out x.BufH c192 (PL x (L192 x)) g' st') st := fun h ↦
      (edge15 hx hp h).bind fun _ ⟨_, h1⟩ ↦ h1.elim
        (fun h ↦ ih (x.c.stop - (t + 1)) (by omega) rfl h) fun h ↦ .done _ (.inr ⟨_, h⟩)
    have at41 : ∀ {g : Nat → BitVec 64} {st : MachineState},
        At2 k x.m0 fsz x.Out x.BufH c41 (PL x (L41 x t)) g st →
        Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ ∃ g',
          At2 k x.m0 fsz x.Out x.BufH c192 (PL x (L192 x)) g' st') st := fun h ↦
      (edge41 (Stp := AtAllocFailure) hx hp hset hSm h).bind fun _ h1 ↦ h1.elim
        (fun ⟨_, h1⟩ ↦ (edge69 hx hp h1).bind fun _ ⟨_, h2⟩ ↦ h2.elim
          (fun h2 ↦ (groups hx hf8 hf16 hf32 hf64 hSf hp _ rfl h2).bind fun _ h3 ↦ h3.elim
            (fun h ↦ .done _ (.inl h)) fun ⟨_, h3⟩ ↦ next15 h3)
          next15)
        fun h ↦ .done _ (.inl h)
    refine (edge21 hx hp hA).bind fun _ ⟨_, h1⟩ ↦ h1.elim
      (fun h1 ↦ (div40 hx hp h1).bind fun _ ⟨_, h2⟩ ↦ at41 h2)
      fun h1 ↦ (div34 hx hp h1).bind fun _ ⟨_, h2⟩ ↦ (edge35 hx hp h2).bind fun _ ⟨_, h3⟩ ↦ at41 h3

end Cx

/-! ## The contract -/

/-- **`step_sums`' sums trampoline meets the pool's contract**, stopping only on an allocation
failure: under `memset`'s contract on `Sm` bytes of stack and `fold_group::<N>`'s on `Sf`, each
below the trampoline's `fsz` bytes of frame within the claim's `S`. -/
theorem sumsTrampSpec (hp : Placed code k) {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64}
    {off : Nat} {cell : BitVec 64} {Sm Sf : Nat} (hset : MemsetSpec Sm) (hSm : Sm + fsz ≤ S)
    (hf8 : FoldGroupSpec 8 Sf) (hf16 : FoldGroupSpec 16 Sf) (hf32 : FoldGroupSpec 32 Sf)
    (hf64 : FoldGroupSpec 64 Sf) (hSf : Sf + fsz ≤ S) (hS : fsz + 8 ≤ S) :
    SumsTrampSpec rt S T tbs off cell := by
  rintro y c hc σ lines m ⟨⟨hrdi, hrsi, hrdx, hst, -, hJ, -, ⟨⟨d0, hm, hk0, hs0⟩, hbufR⟩, -, hdf⟩,
    -, hrt, hts, hoff⟩
  let x : Cx := ⟨m, rt, S, T, tbs, off, σ, lines, y, c, d0⟩
  have hx : x.Ok := ⟨hst, hS, hrdi, hrsi, hrdx, hc, hm, hk0, hs0, hbufR, hJ, hrt, hts, hoff, hdf⟩
  have hentry : (sumsJob y).entry = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hentry]
  refine (Cx.edgeE hx hp (Cx.at_entryE hx)).bind fun _ ⟨_, h1⟩ ↦
    (Cx.tasks hx hset hSm hf8 hf16 hf32 hf64 hSf hp _ rfl h1).bind fun _ h2 ↦ h2.elim
      (fun h ↦ .done _ (.inr h)) fun ⟨_, h2⟩ ↦ (Cx.epi hx hp h2).mono fun _ h ↦ .inl h

end

#guard_axioms sumsTrampSpec

end ProverX64V3Clmul.KeccakGkr.Prove.STramp
