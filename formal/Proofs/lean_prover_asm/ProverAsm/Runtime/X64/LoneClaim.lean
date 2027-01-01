module

public import ProverAsm.Runtime.EndState
public import ProverAsm.Runtime.LocalJob
public import ProverAsm.Runtime.Mono
public import ProverAsm.Runtime.SegQuiet
public import ProverAsm.Runtime.SlotJob
import ProverAsm.Heavy

/-!
# A claim of a `LocalJob` that runs alone, by the program's own steps

A function that dispatches a job can also call the job's trampoline itself: with fewer than two tasks or one thread,
one claim of all tasks runs on the caller's thread. No other claim makes a step, so a boundary at the end of a segment
is the boundary at the start of the next one, and `LocalJob`'s segments make one run.

- `LoneLib`: the contracts of the C library's functions that a segment or its end can call.
- `LoneLib.quiet`: a segment as a run of the program. `LoneLib.segEnd`: the call that ends it.
- `OneClaim`: what such a run takes of a job: one claim's bytes and boundaries. A job's claims may share their worker's slot (`SlotJob`): one claim alone meets no other.
- `OneClaim.lone`: the claim from its entry to its return, or to a stop (`LoneEnd`). `LocalJob.lone`, `SlotJob.lone`: for a claim of a job.

The job's `Disp` has one worker here (`D.T = 1`). No machine of the pool is there. The runtime's step is stated for the
caller's `T` workers: the others are at rest and nobody writes their scratches (`Lone.up`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- **The contracts of the C library's functions**, with the runtime's budget of stack, on the thread whose block of
thread-local storage is at `tb`. -/
structure LoneLib [Host] (rt : Runtime) (tb : BitVec 64) : Prop where
  mem : MemSpecs rt rt.budget
  plt : PltJmp "__tls_get_addr"
  tls : TlsGetAddrSpec rt rt.budget tb
  cxa : CxaThreadAtexitSpec rt rt.budget
  memalign : PosixMemalignSpec rt rt.budget
  malloc : MallocSpec rt rt.budget
  calloc : CallocSpec rt rt.budget
  free : FreeSpec rt rt.budget
  realloc : ReallocSpec rt rt.budget

/-- The ghost state at the claim's entry. -/
abbrev loneGhost (D : Disp) : Ghost := ⟨D.σ, fun w => lineTok (D.lines w), fun _ => False⟩

/-- The bytes that the claim `c`, entered at `m0`, may change. -/
def LoneW (D : Disp) (W : Claim → BitVec 64 → Prop) (c : Claim) (m0 : MachineData) (q : BitVec 64) : Prop :=
  W c q ∨ scratchRet m0 D.S q ∨ InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q ∨
    RtMem D.σ D.T D.lines D.mem q

/-- **What holds between the segments**, with the ghost state `γ` and the memory `d`: `K` the new blocks that the claim
keeps. -/
structure Lone [Kraken.Labels] (D : Disp) (W : Claim → BitVec 64 → Prop) (c : Claim) (m0 : MachineData)
    (K : List (BitVec 64 × Nat)) (γ : Ghost) (d : DataMem) : Prop where
  ghost : GhostOk D.rt D.T γ d
  since : Since D.T (loneGhost D) γ K D.mem d
  gone : ∀ q, γ.gone q → RtMem D.σ D.T D.lines D.mem q
  same : SameOutside D.mem d (LoneW D W c m0)

/-- **The return of the claim `c`**, entered at `m0`: the callee-saved registers, the claim's fact `Q` with the blocks
`bs` that it keeps, and the runtime's step for the caller's `T` workers. -/
structure LoneEnd [Kraken.Labels] (D : Disp) (T : Nat) (W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (c : Claim) (m0 : MachineData) (st : MachineState) :
    Prop where
  pc : st.pc = retOf m0
  rsp : rspOf st.data = rspOf m0 + 8#64
  regs : ∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g
  df : st.data.df = false
  same : SameOutside m0.dmem st.data.dmem (LoneW D W c m0)
  run : ∃ bs σ' lines', Q c bs st.data.dmem ∧
    RtStep D.rt T D.tbs D.off D.σ D.lines σ' lines' m0 st.data ∧ NewLiveIn D.σ σ' T D.lines lines' bs ∧
      HoleKept m0 st.data ∧ KeptOff (RtMem D.σ T D.lines m0.dmem) m0.dmem st.data.dmem

/-- **One claim `c`, entered at `m0`**, by its boundaries `B`, as in `LocalJob`. -/
structure OneClaim [Host] (D : Disp) (A : Prop) (R W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (n : Claim → Nat)
    (B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop) (c : Claim) (m0 : MachineData) : Prop where
  pos : 0 < n c
  bytes : ∀ q, R c q ∨ W c q → ¬ RtMem D.σ D.T D.lines D.mem q
  start : B c m0 0 (lineTok (D.lines c.worker)) ⟨m0, D.job.entry⟩
  walk : ∀ i γ st, i < n c → B c m0 i (γ.tok c.worker) st →
    GhostOk D.rt D.T γ st.data.dmem → rspOf m0 = D.stk c.worker →
    (∀ q, (D.mem.get? q).isSome → ¬ RtMem D.σ D.T D.lines D.mem q →
      (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q) →
    (∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) →
    (∀ b ∈ γ.rt.live, b ∉ D.σ.live → ∀ q, InRange b.1 b.2 q → RtMem D.σ D.T D.lines D.mem q) → SameThreads D.σ γ.rt →
    (∀ p, InHole p → (D.mem.get? p).isNone → (st.data.dmem.get? p).isNone) →
    Eventually (RunStepIn Host.exe D.rt.loose (jRd D True R W c m0 γ) (jWr D True W c m0 γ))
      (fun st₁ ↦ D.stop st₁ ∨ SegPost D True A W Q n B c m0 i γ st (fun _ ↦ False) st₁ ∨
        FreeIn (D.rt.at γ.rt) (jRd D True R W c m0 γ) (jWr D True W c m0 γ) st₁ (SegPost D True A W Q n B c m0 i γ st) ∨
        ReallocIn (D.rt.at γ.rt) (jRd D True R W c m0 γ) (jWr D True W c m0 γ) st₁ (SegPost D True A W Q n B c m0 i γ st) ∨
        RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (jRd D True R W c m0 γ) (jWr D True W c m0 γ) st₁
          (SegPost D True A W Q n B c m0 i γ st fun _ ↦ False)) st
  done : ∀ tk st, B c m0 (n c) tk st →
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧ st.data.df = false ∧
      ∃ line, ScratchAt st.data.dmem (scratchCell (D.tbs c.worker) D.off) line ∧ tk = lineTok line

end

public section

section
variable [Host] {rt : Runtime} {tb : BitVec 64} {Rd Wr : BitVec 64 → Prop} {st : MachineState}

/-- A call at its entry, from its contract. -/
theorem call_at {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : Spec (Kraken.label! l) P Q) (hpc : st.pc = Kraken.label! l) (hP : P st.data) :
    Eventually (step1 Host.exe) (RetOf Q st.data) st := by
  obtain ⟨m, pc⟩ := st
  change pc = _ at hpc
  subst hpc
  exact h m hP

/-- **A segment is a run of the program.** -/
theorem LoneLib.quiet (L : LoneLib rt tb) {P : MachineState → Prop}
    (h : Eventually (RunStepIn Host.exe rt Rd Wr) P st) : Eventually (step1 Host.exe) P st := by
  induction h with
  | done s h => exact .done _ h
  | step s mid h _ ih =>
    rcases h with h | h
    · exact .step _ _ (Kraken.Effects.AllAcc.all (step1Acc_iff.mpr (step1In_writes h))) fun s1 hm => ih s1 hm.1
    · exact (memCall_step1 L.mem h).bindR fun s1 hm => ih s1 hm.1

/-- **The call that ends a segment** is a run of the library's code. -/
theorem LoneLib.segEnd (L : LoneLib rt tb) {σ₀ : RtState} {G : (BitVec 64 → Prop) → MachineState → Prop}
    (h : FreeIn (rt.at σ₀) Rd Wr st G ∨ ReallocIn (rt.at σ₀) Rd Wr st G ∨
      RtCallIn (rt.at σ₀) tb Rd Wr st (G fun _ => False)) :
    Eventually (step1 Host.exe) (fun st' => ∃ fr, G fr st') st := by
  rcases h with ⟨S, σ, n, hb, hpc, hpre, hdf, -, hpost⟩ |
    ⟨S, σ, n0, hb, hpc, hpre, hl, hmp, hnw, hns, hpos, hdf, -, hpost⟩ |
    ⟨S, σ, hb, hpc, hpre, hmap, hnw, hdf, -, -, hpost⟩ | ⟨S, σ, hb, hpc, hpre, hdf, hdso, -, hpost⟩ |
    ⟨S, σ, hb, hpc, hpre, hdf, -, -, hpost⟩ | ⟨S, σ, hb, hpc, hpre, hpos, hdf, -, hpost⟩ |
    ⟨S, σ, hb, hpc, hpre, hpos, hdf, -, hpost⟩
  · have F : FreeSpec (rt.at σ₀) S := L.free.up hb.1
    exact (call_at (F σ n) hpc ⟨hpre, hdf⟩).monoR fun st' h => ⟨_, hpost st' h⟩
  · have F : ReallocSpec (rt.at σ₀) S := L.realloc.up hb.1
    exact (call_at (F σ n0) hpc ⟨hpre, hl, hmp, hnw, hns, hpos, hdf⟩).monoR fun st' h => ⟨_, hpost st' h⟩
  · have F : TlsGetAddrSpec (rt.at σ₀) S tb := L.tls.up hb.1
    obtain ⟨m, pc⟩ := st
    change pc = _ at hpc
    subst hpc
    refine Eventually.bindR (L.plt m (hpre.2.2.2.2.1.1 _ (by simp [runtimeSyms])).1) fun s e => ?_
    subst e
    exact (F σ m ⟨hpre, hmap, hnw, hdf⟩).monoR fun st' h => ⟨_, hpost st' h⟩
  · have F : CxaThreadAtexitSpec (rt.at σ₀) S := L.cxa.up hb.1
    exact (call_at (F σ) hpc ⟨hpre, hdf, hdso⟩).monoR fun st' h => ⟨_, hpost st' h⟩
  · have F : PosixMemalignSpec (rt.at σ₀) S := L.memalign.up hb.1
    exact (call_at (F σ) hpc ⟨hpre, hdf⟩).monoR fun st' h => ⟨_, hpost st' h⟩
  · have F : MallocSpec (rt.at σ₀) S := L.malloc.up hb.1
    exact (call_at (F σ) hpc ⟨hpre, hpos, hdf⟩).monoR fun st' h => ⟨_, hpost st' h⟩
  · have F : CallocSpec (rt.at σ₀) S := L.calloc.up hb.1
    exact (call_at (F σ) hpc ⟨hpre, hpos, hdf⟩).monoR fun st' h => ⟨_, hpost st' h⟩

end

section
variable [Host] {D : Disp} {A : Prop} {R W : Claim → BitVec 64 → Prop}
  {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
  {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} {c : Claim} {m0 : MachineData}
  {K : List (BitVec 64 × Nat)} {γ : Ghost} {d : DataMem}

/-- A byte of the claim's blocks is one that the runtime could hand out at the entry. -/
theorem Lone.tok (h : Lone D W c m0 K γ d) (hw : c.worker < D.T) {q : BitVec 64} (hq : InWords (γ.tok c.worker) q) :
    RtMem D.σ D.T D.lines D.mem q := by
  obtain ⟨b, hb, hx⟩ := hq
  rcases h.since.held _ hw b hb with ⟨v, hv, h1⟩ | h1
  · exact src_iff.1 (.inr (.inr ⟨v, hv, b, h1, hx⟩))
  · exact src_iff.1 (h.since.born b (h.ghost.2.1 _ hw b hb) h1 q hx)

/-- **A segment's end** gives the state for the next one. -/
theorem Lone.step (h : Lone D W c m0 [] γ d) (hw : c.worker < D.T) {i : Nat} {st st' : MachineState}
    {fr : BitVec 64 → Prop} (hd : st.data.dmem = d) (hS : SegPost D True A W Q n B c m0 i γ st fr st') :
    ∃ γ' bs, B c m0 (i + 1) (γ'.tok c.worker) st' ∧ Lone D W c m0 bs γ' st'.data.dmem ∧
      if i + 1 = n c then Q c bs st'.data.dmem else bs = [] := by
  subst hd
  obtain ⟨γ', bs, hB, hg, hs, -, -, -, hgone, hnew, -, hhole, hsame, hq⟩ := hS
  refine ⟨γ', bs, hB, ⟨hg, h.since.step hw h.ghost.2.1 hs (fun _ hb => absurd hb List.not_mem_nil) hnew hhole,
    fun q hx => (hgone q hx).elim (h.gone q) (h.tok hw), fun q hx => (hsame q fun hy => hx ?_).trans (h.same q hx)⟩, hq⟩
  rcases hy with ⟨hy, -⟩ | hy | hy
  · rcases LocalJob.jWr_cases hy with hy | hy | ⟨-, hy⟩ | hy
    · exact .inl hy
    · exact .inr (.inl hy)
    · exact .inr (.inr (.inl hy))
    · exact .inr (.inr (.inr (h.tok hw hy)))
  · exact .inr (.inr (.inr (src_iff.1 (h.since.own q hy))))
  · refine .inr (.inr (.inr (Classical.byContradiction fun hn => ?_)))
    cases e : (D.mem.get? q).isSome with
    | false => exact hn (.inr (.inl (by rw [← Option.not_isSome, e]; rfl)))
    | true =>
      have := h.since.kept q (fun hx => hn (src_iff.1 hx)) e
      rw [← Option.not_isSome, this] at hy
      cases hy

/-- What the claim may write is none of the runtime's memory. -/
theorem Lone.unown (h : Lone D W c m0 K γ d) (J : ∀ q, R c q ∨ W c q → ¬ RtMem D.σ D.T D.lines D.mem q)
    (E : LocalJob.EntryOk D) (hc : ClaimOf D.T D.job.tasks c) (hsp : rspOf m0 = D.stk c.worker) {q : BitVec 64}
    (hq : jWr D True W c m0 γ q) : ¬ γ.rt.own q := fun ho => by
  have hs := h.since.own q ho
  rcases LocalJob.jWr_cases hq with hq | hq | ⟨-, hq⟩ | ⟨b, hb, hq⟩
  · exact J q (.inr hq) (src_iff.1 hs)
  · exact E.loc_src (LocalJob.scratch_local hsp hc hq) hs
  · exact E.cell_src hc.2.2 hq hs
  · exact (SlotJob.live_plain h.ghost (h.ghost.2.1 _ hc.2.2 b hb) hq).2.1 ho

/-- The claim's footprint is none of the runtime's memory. -/
theorem Lone.unread (h : Lone D W c m0 K γ d) (J : ∀ q, R c q ∨ W c q → ¬ RtMem D.σ D.T D.lines D.mem q)
    (E : LocalJob.EntryOk D) (hc : ClaimOf D.T D.job.tasks c) (hsp : rspOf m0 = D.stk c.worker) {q : BitVec 64}
    (hq : jRd D True R W c m0 γ q ∨ jWr D True W c m0 γ q) : ¬ γ.rt.own q := by
  rcases hq with (hq | hq | hq) | hq
  · exact fun ho => J q (.inl hq) (src_iff.1 (h.since.own q ho))
  · exact fun ho => E.loc_src (.inr (.inl (.inr ⟨hq.1, c.worker, hc.2.2, hq.2⟩))) (h.since.own q ho)
  · exact h.unown J E hc hsp hq
  · exact h.unown J E hc hsp hq

/-- The run from boundary `i`, by the segments left. -/
theorem OneClaim.lone_from {Stp : MachineState → Prop} (J : OneClaim D A R W Q n B c m0)
    (L : LoneLib D.rt (D.tbs c.worker)) (E : LocalJob.EntryOk D)
    (hstop : ∀ st, D.stop st → Stp st) (hc : ClaimOf D.T D.job.tasks c) (hsp : rspOf m0 = D.stk c.worker) :
    ∀ (j i : Nat) (γ : Ghost) (st : MachineState), i + j + 1 = n c → B c m0 i (γ.tok c.worker) st →
      Lone D W c m0 [] γ st.data.dmem → Eventually (step1 Host.exe) (fun st' => Stp st' ∨ ∃ γ' bs,
        B c m0 (n c) (γ'.tok c.worker) st' ∧ Lone D W c m0 bs γ' st'.data.dmem ∧ Q c bs st'.data.dmem) st := by
  intro j
  induction j with
  | zero =>
    intro i γ st hi hB h
    have next : ∀ fr s, SegPost D True A W Q n B c m0 i γ st fr s → Eventually (step1 Host.exe)
        (fun st' => Stp st' ∨ ∃ γ' bs, B c m0 (n c) (γ'.tok c.worker) st' ∧
          Lone D W c m0 bs γ' st'.data.dmem ∧ Q c bs st'.data.dmem) s := fun fr s hs => by
      obtain ⟨γ', bs, h1, h2, h3⟩ := h.step hc.2.2 rfl hs
      have hi : i + 1 = n c := hi
      rw [ite_eq_left hi] at h3
      rw [hi] at h1
      exact .done _ (.inr ⟨γ', bs, h1, h2, h3⟩)
    refine (L.quiet (run_data (J.walk i γ st (by omega) hB h.ghost hsp (fun q h1 h2 => ?_)
      (fun q hq => h.tok hc.2.2 hq)
      (fun b hb hn q hq => src_iff.1 (h.since.born b hb hn q hq)) h.since.tls
      h.since.hole) (.of_inv h.ghost.1.1 fun _ => h.unread J.bytes E hc hsp))).bindR
        fun s hs => ?_
    · exact ⟨h.since.kept q (fun hx => h2 (src_iff.1 hx)) h1, fun ho => h2 (src_iff.1 (h.since.own q ho)),
        fun hg => h2 (h.gone q hg)⟩
    · rcases hs with hs | hs | hs
      · exact .done _ (.inl (hstop s hs))
      · exact next _ s hs
      · exact (L.segEnd hs).bindR fun s' ⟨fr, hs'⟩ => next fr s' hs'
  | succ j ih =>
    intro i γ st hi hB h
    have next : ∀ fr s, SegPost D True A W Q n B c m0 i γ st fr s → Eventually (step1 Host.exe)
        (fun st' => Stp st' ∨ ∃ γ' bs, B c m0 (n c) (γ'.tok c.worker) st' ∧
          Lone D W c m0 bs γ' st'.data.dmem ∧ Q c bs st'.data.dmem) s := fun fr s hs => by
      obtain ⟨γ', bs, h1, h2, h3⟩ := h.step hc.2.2 rfl hs
      rw [ite_eq_right (by omega)] at h3
      subst h3
      exact ih (i + 1) γ' s (by omega) h1 h2
    refine (L.quiet (run_data (J.walk i γ st (by omega) hB h.ghost hsp (fun q h1 h2 => ?_)
      (fun q hq => h.tok hc.2.2 hq)
      (fun b hb hn q hq => src_iff.1 (h.since.born b hb hn q hq)) h.since.tls
      h.since.hole) (.of_inv h.ghost.1.1 fun _ => h.unread J.bytes E hc hsp))).bindR
        fun s hs => ?_
    · exact ⟨h.since.kept q (fun hx => h2 (src_iff.1 hx)) h1, fun ho => h2 (src_iff.1 (h.since.own q ho)),
        fun hg => h2 (h.gone q hg)⟩
    · rcases hs with hs | hs | hs
      · exact .done _ (.inl (hstop s hs))
      · exact next _ s hs
      · exact (L.segEnd hs).bindR fun s' ⟨fr, hs'⟩ => next fr s' hs'

/-- The ghost state with the other workers' lines. -/
@[expose] def Ghost.up (γ : Ghost) (D : Disp) : Ghost :=
  ⟨γ.rt, fun w => if w = 0 then γ.tok 0 else lineTok (D.lines w), γ.gone⟩

/-- **The claim's run among the caller's `T` workers**: their scratches are as at the entry `D.mem`. -/
theorem Lone.up (h : Lone D W c m0 K γ d) (hT : D.T = 1) (hw : c.worker = 0) {T : Nat} (h0 : 0 < T)
    (ht : TlsScratch D.σ T D.tbs D.off D.lines D.mem) (hr : AtRest D.tbs D.off γ d 0)
    (hoff : ∀ w < T, w ≠ 0 → ∀ q, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q →
      ¬ W c q ∧ ¬ scratchRet m0 D.S q) :
    Since T (loneGhost D) (γ.up D) K D.mem d ∧ GhostOk D.rt T (γ.up D) d ∧
      ∀ w < T, AtRest D.tbs D.off (γ.up D) d w := by
  have hs := h.since
  obtain ⟨g1, g2, -, g4⟩ := h.ghost
  rw [hT] at hs g2
  have t0 : (γ.up D).tok 0 = γ.tok 0 := by
    show (if (0 : Nat) = 0 then γ.tok 0 else lineTok (D.lines 0)) = _
    exact ite_eq_left rfl
  have tw : ∀ {w}, w ≠ 0 → (γ.up D).tok w = lineTok (D.lines w) := fun {w} hn => by
    show (if w = 0 then γ.tok 0 else lineTok (D.lines w)) = _
    exact ite_eq_right hn
  have src : ∀ q, Src 1 (loneGhost D) D.mem q → Src T (loneGhost D) D.mem q := fun q hq =>
    hq.imp_right fun hq => hq.imp_right fun ⟨w, hw, hx⟩ => ⟨w, by omega, hx⟩
  -- two workers have no line in common
  have lines : ∀ w < T, ∀ v < T, w ≠ v → ∀ b ∈ lineTok (D.lines w), b ∉ lineTok (D.lines v) := by
    intro w hw v hv hne b hb hb'
    obtain ⟨rfl, hpos⟩ := mem_lineTok.1 hb
    obtain ⟨e, -⟩ := mem_lineTok.1 hb'
    have hself : InRange (lineBlock (D.lines w)).1 (lineBlock (D.lines w)).2 (lineBlock (D.lines w)).1 := by
      have : 0 < lineBytes * (D.lines w).2 := Nat.mul_pos (by decide) hpos
      unfold InRange lineBlock
      simpa using this
    refine (ht w hw).2.2.1 v hv hne _ (.inr hself) (.inr ?_)
    rw [← e]
    exact hself
  have live : ∀ w < T, w ≠ 0 → ∀ b ∈ lineTok (D.lines w), b ∈ D.σ.live ∧ b ∈ γ.rt.live := by
    intro w hw hn b hb
    have h1 : b ∈ D.σ.live := by
      obtain ⟨rfl, hpos⟩ := mem_lineTok.1 hb
      exact (ht w hw).2.1 hpos
    refine ⟨h1, (hs.live b h1).resolve_right ?_⟩
    rintro ⟨v, hv, hx⟩
    obtain rfl : v = 0 := by omega
    exact lines w hw 0 h0 hn b hb hx
  have own0 : ∀ w < T, w ≠ 0 → ∀ b ∈ γ.tok 0, b ∉ lineTok (D.lines w) := by
    intro w hw hn b hb hx
    rcases hs.held 0 (by decide) b hb with ⟨v, hv, hy⟩ | hy
    · obtain rfl : v = 0 := by omega
      exact lines w hw 0 h0 hn b hx hy
    · exact hy (live w hw hn b hx).1
  have hg : GhostOk D.rt T (γ.up D) d := by
    refine ⟨g1, fun w hw b hb => ?_, fun w hw v hv hne b hb hx => ?_, g4⟩
    · by_cases hn : w = 0
      · rw [hn, t0] at hb
        exact g2 0 (by decide) b hb
      · rw [tw hn] at hb
        exact (live w hw hn b hb).2
    · by_cases hn : w = 0
      · have hm : v ≠ 0 := fun e => hne (hn.trans e.symm)
        rw [hn, t0] at hb
        rw [tw hm] at hx
        exact own0 v hv hm b hb hx
      · rw [tw hn] at hb
        by_cases hm : v = 0
        · rw [hm, t0] at hx
          exact own0 w hw hn b hx hb
        · rw [tw hm] at hx
          exact lines w hw v hv hne b hb hx
  refine ⟨⟨fun p hp hm => hs.kept p (fun hx => hp (src p hx)) hm, fun b hb => ?_, fun q hq => src q (hs.own q hq),
    fun b hb hn q hq => src q (hs.born b hb hn q hq), fun w hw b hb => ?_, fun b hb hx => ?_, hs.hole, hs.tls⟩, hg,
    fun w hwT => ?_⟩
  · exact (hs.live b hb).imp_right fun ⟨w, hw, hx⟩ => ⟨w, by omega, hx⟩
  · by_cases hn : w = 0
    · rw [hn, t0] at hb
      exact (hs.held 0 (by decide) b hb).imp_left fun ⟨v, hv, hx⟩ => ⟨v, by omega, hx⟩
    · rw [tw hn] at hb
      exact .inl ⟨w, hw, hb⟩
  · have at0 : b ∉ (loneGhost D).rt.live ∨ (∃ w < 1, b ∈ (loneGhost D).tok w) →
        b ∈ K ∨ ∃ w < T, b ∈ (γ.up D).tok w := fun hy =>
      (hs.extra b hb hy).imp_right fun ⟨v, hv, hz⟩ => ⟨0, h0, by
        obtain rfl : v = 0 := by omega
        rw [t0]
        exact hz⟩
    rcases hx with hx | ⟨w, hw, hx⟩
    · exact at0 (.inl hx)
    · by_cases hn : w = 0
      · exact at0 (.inr ⟨0, by decide, by rw [← hn]; exact hx⟩)
      · exact .inr ⟨w, hw, by rw [tw hn]; exact hx⟩
  · by_cases hn : w = 0
    · obtain ⟨line, r1, r2⟩ := hr
      exact ⟨line, by rw [hn]; exact r1, by rw [hn, t0]; exact r2⟩
    · refine ⟨D.lines w, LocalJob.scratchAt_congr (ht w hwT).1 (fun q hq => h.same q fun hx => ?_)
        (LocalJob.mapped_line (γ := γ.up D) (w := w) (tw hn) fun b hb => (g1.2.1.2.2 b (hg.2.1 w hwT b hb)).1), tw hn⟩
      obtain ⟨o1, o2⟩ := hoff w hwT hn q hq
      rcases hx with hx | hx | hx | hx
      · exact o1 hx
      · exact o2 hx
      · rw [hw] at hx
        exact (ht w hwT).2.2.1 0 h0 hn q (.inl hq) (.inl hx)
      · rw [hT] at hx
        exact cell_off (g := fun _ => False) ht hwT hq (src q (src_iff.2 hx))

/-- **One claim alone**, for a dispatch of one worker: from the trampoline's entry at `m0`, whose memory
is the dispatch's, to a stop or to the claim's return. The caller has `T` workers. -/
theorem OneClaim.lone {Stp : MachineState → Prop} (J : OneClaim D A R W Q n B c m0) (hT : D.T = 1)
    (L : LoneLib D.rt (D.tbs c.worker)) (E : LocalJob.EntryOk D) (hstop : ∀ st, D.stop st → Stp st) (hc : ClaimOf D.T D.job.tasks c)
    (hsp : rspOf m0 = D.stk c.worker)
    (hm : m0.dmem = D.mem) {T : Nat} (h0 : 0 < T) (ht : TlsScratch D.σ T D.tbs D.off D.lines D.mem)
    (hoff : ∀ w < T, w ≠ 0 → ∀ q, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q →
      ¬ W c q ∧ ¬ scratchRet m0 D.S q) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ LoneEnd D T W Q c m0 st) ⟨m0, D.job.entry⟩ := by
  have hw : c.worker = 0 := by
    have := hc.2.2
    omega
  have g0 : GhostOk D.rt D.T (loneGhost D) D.mem := by
    refine ⟨E.rt, fun w hw b hb => ?_, fun w hw w' hw' hne => absurd (show w = w' by omega) hne, fun _ hq => hq.elim⟩
    obtain ⟨rfl, hpos⟩ := mem_lineTok.1 hb
    exact (E.tls w hw).2.1 hpos
  have hn := J.pos
  refine (J.lone_from L E hstop hc hsp (n c - 1) 0 (loneGhost D) ⟨m0, D.job.entry⟩ (by omega) J.start ⟨by
    show GhostOk D.rt D.T (loneGhost D) m0.dmem
    rw [hm]
    exact g0, by
    show Since D.T (loneGhost D) (loneGhost D) [] D.mem m0.dmem
    rw [hm]
    exact Since.refl _ _ _, fun _ hq => hq.elim, fun _ _ => by
      show m0.dmem.get? _ = _
      rw [hm]⟩).monoR fun st h => h.imp_right fun ⟨γ, bs, h1, h2, h3⟩ => ?_
  obtain ⟨r1, r2, r3, r4, line, r5, r6⟩ := J.done _ st h1
  rw [hw] at r5 r6
  obtain ⟨hs, hg, hr⟩ := h2.up hT hw h0 ht ⟨line, r5, r6⟩ hoff
  rw [← hm] at hs ht
  obtain ⟨lines', -, e1, e2, e3, e4⟩ := end_runtime (m := m0) ht hs hg hr
  exact ⟨r1, r2, r3, r4, by rw [hm]; exact h2.same, bs, γ.rt, lines', h3, e1, e2, e3, e4⟩

/-- A claim of a `LocalJob`, at its entry. -/
theorem LocalJob.one (J : LocalJob D True A R W Q n B) (E : LocalJob.EntryOk D) (hc : ClaimOf D.T D.job.tasks c)
    (hpre : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0)
    (hsp : rspOf m0 = D.stk c.worker) (hid : D.idsOk → WordAt m0.dmem (D.idAt c.worker) 8 c.worker)
    (hm : m0.dmem = D.mem) : OneClaim D A R W Q n B c m0 where
  pos := J.pos c
  bytes q hq := (J.bytes c q hc hq).2.2.1
  start := J.start c m0 _ hc hpre hsp hid (fun _ _ => by rw [hm])
    (fun _ _ hq => by rw [hm]; exact hq) ⟨D.lines c.worker, by rw [hm]; exact (E.tls _ hc.2.2).1, rfl⟩
  walk i γ st hi hB hg hs h1 h2 h3 h4 h5 := J.walk c m0 i γ st hc hi hB hg hs h1 h2 h3 h4 (fun hn => absurd trivial hn) h5
  done tk st := J.done c m0 tk st hc

/-- **A claim of a `LocalJob` alone** (`OneClaim.lone`). -/
theorem LocalJob.lone {Stp : MachineState → Prop} (J : LocalJob D True A R W Q n B) (hT : D.T = 1)
    (L : LoneLib D.rt (D.tbs c.worker)) (E : LocalJob.EntryOk D) (hstop : ∀ st, D.stop st → Stp st) (hc : ClaimOf D.T D.job.tasks c)
    (hpre : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0)
    (hsp : rspOf m0 = D.stk c.worker) (hid : D.idsOk → WordAt m0.dmem (D.idAt c.worker) 8 c.worker)
    (hm : m0.dmem = D.mem) {T : Nat} (h0 : 0 < T) (ht : TlsScratch D.σ T D.tbs D.off D.lines D.mem)
    (hoff : ∀ w < T, w ≠ 0 → ∀ q, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q →
      ¬ W c q ∧ ¬ scratchRet m0 D.S q) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ LoneEnd D T W Q c m0 st) ⟨m0, D.job.entry⟩ :=
  (J.one E hc hpre hsp hid hm).lone hT L E hstop hc hsp hm h0 ht hoff

variable {K' : Slots}

/-- A claim of a `SlotJob`, at its entry, if its worker's slot holds no block there. -/
theorem SlotJob.one (J : SlotJob D True A K' R W Q n B) (E : LocalJob.EntryOk D) (hc : ClaimOf D.T D.job.tasks c)
    (hpre : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0)
    (hsp : rspOf m0 = D.stk c.worker) (hid : D.idsOk → WordAt m0.dmem (D.idAt c.worker) 8 c.worker)
    (hm : m0.dmem = D.mem) : OneClaim D A R (K'.Wr W m0) (K'.Done Q m0) n B c m0 := by
  have hi := J.init c.worker hc.2.2
  have hH : K'.H c.worker m0.dmem = [] := by rw [hm]; exact hi.1
  refine ⟨J.pos c, fun q hq => ?_, ?_, fun i γ st hi hB hg hs h1 h2 h3 h4 h5 =>
    J.walk c m0 i γ st hc hi hB hg hs h1 h2 h3 h4 (fun hn => absurd trivial hn) (fun b hb => by rw [hH] at hb; cases hb) h5, fun tk st => J.done c m0 tk st hc⟩
  · refine (J.bytes c q hc (hq.imp_right fun hq => hq.resolve_right fun hq => ?_)).2.2.1
    rw [hH] at hq
    obtain ⟨b, hb, -⟩ := hq
    cases hb
  · exact J.start c m0 _ hc hpre hsp hid (fun _ _ => by rw [hm]) (fun _ _ hq => by rw [hm]; exact hq)
      ⟨D.lines c.worker, by rw [hm]; exact (E.tls _ hc.2.2).1, rfl⟩ ⟨[], by rw [hm]; exact hi.2⟩

/-- **A claim of a `SlotJob` alone** (`OneClaim.lone`). -/
theorem SlotJob.lone {Stp : MachineState → Prop} (J : SlotJob D True A K' R W Q n B) (hT : D.T = 1)
    (L : LoneLib D.rt (D.tbs c.worker)) (E : LocalJob.EntryOk D) (hstop : ∀ st, D.stop st → Stp st) (hc : ClaimOf D.T D.job.tasks c)
    (hpre : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0)
    (hsp : rspOf m0 = D.stk c.worker) (hid : D.idsOk → WordAt m0.dmem (D.idAt c.worker) 8 c.worker)
    (hm : m0.dmem = D.mem) {T : Nat} (h0 : 0 < T) (ht : TlsScratch D.σ T D.tbs D.off D.lines D.mem)
    (hoff : ∀ w < T, w ≠ 0 → ∀ q, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q →
      ¬ W c q ∧ ¬ scratchRet m0 D.S q) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ LoneEnd D T (K'.Wr W m0) (K'.Done Q m0) c m0 st) ⟨m0, D.job.entry⟩ := by
  refine (J.one E hc hpre hsp hid hm).lone hT L E hstop hc hsp hm h0 ht fun w hw hn q hq => ?_
  obtain ⟨h1, h2⟩ := hoff w hw hn q hq
  refine ⟨fun hx => hx.elim h1 fun hx => ?_, h2⟩
  rw [hm, (J.init c.worker hc.2.2).1] at hx
  obtain ⟨b, hb, -⟩ := hx
  cases hb

end

end

#guard_axioms LoneLib.segEnd
#guard_axioms Lone.up
#guard_axioms LocalJob.lone
#guard_axioms SlotJob.lone

end ProverAsm.Runtime
