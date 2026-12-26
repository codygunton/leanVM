module

public import ProverX64V3Clmul.Ntt.Transform.ValTpHin
public import ProverX64V3Clmul.Ntt.Transform.ValTpSeg
public import ProverX64V3Clmul.Ntt.Transform.ValGaOut
public import ProverX64V3Clmul.Ntt.Transform.Tp1160
public import ProverX64V3Clmul.Ntt.Transform.ValLinMap

/-!
# A gathered pass's dispatch: its head and its end

`Call.ga_hin`: what `ga_seg` takes at a gathered pass's head (`c602`), the kit's facts there (`KitIn`), from the
fact at `c602`, the pass's closure's contract (`GatheredRunSpec`), the pool's for race-free jobs
(`DrainSpecRaceFree`), the futex wake's (`FutexWakeSpec`) and the stacks they need within `transform`'s.
`Call.ga_hout`: from the dispatch's end (`KitDone`) and the fact at `c602`, the fact at `c457` (`Call.ga_out`).

The pass is the one from layer `L` (ghost `80`) of `g` layers (ghost `83`), from the source `Call.gsrc L`; the
job's environment is the kit's frame's `224` (`208(%rsp)`), the pass's words at region `0`'s `328`, the window's
words' address at region `0`'s `88`. The job's invariant (`GaInv`) reads those frame bytes, which the dispatch
does not write, the window's header, the NTT's table and `transform`'s tables (`Call.TabAt`) and the message:
the safe bytes, which the dispatch does not write either. The passes' jump table (`Call.GaOk`), of which `TransformPre`
states nothing, is one of them; the entry's facts give it (`Call.gaOk_of_entry`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.Ntt LeanVM.Parameters
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Commit.TransformJobs

@[expose] public section

/-! ## The pass's numbers -/

section
variable [Host] {c : Call}

/-- **A `Lanes` pass** (the first, from the message's lanes) has at least `3` layers left past it and whole
`8`-lane batches. -/
theorem Call.ga_staged {L g : Nat} (hm : (L, g) ∈ c.plan.gathered) :
    (c.gsrc L).staged = true → 3 ≤ (c.gpOf L g).logStep ∧ c.a.numNtts % 8 = 0 := by
  intro hs
  obtain ⟨-, -, hg⟩ := c.mem_gathered hm
  unfold Call.gsrc at hs
  split_ifs at hs with h1 h2
  · simp only [Plan.readsLanes, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
    obtain ⟨⟨-, h8⟩, h3⟩ := h2
    have e2 : c.plan.start = c.a.start := rfl
    have e3 : c.plan.logD = c.a.N := rfl
    refine ⟨?_, h8⟩
    show 3 ≤ c.a.N - L - g
    rw [e2, e3] at h3
    subst h1
    rw [hg]
    exact h3
  · simp [GSrc.staged] at hs
  · simp [GSrc.staged] at hs

/-- A pass's step of `num_ntts` words is below `2^64`. -/
theorem Pre.ga_step (h : Pre c) {L g : Nat} : (c.gpOf L g).step * c.a.numNtts < 2 ^ 64 := by
  have h1 : (c.gpOf L g).step ≤ 2 ^ c.a.N :=
    Nat.pow_le_pow_right (by decide) (show c.a.N - L - g ≤ c.a.N by omega)
  have h3 : (c.gpOf L g).step * c.a.numNtts ≤ c.a.numNtts * 2 ^ c.a.N := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h1
  calc _ ≤ _ := h3
    _ ≤ 2 ^ 62 := h.num_dom
    _ < 2 ^ 64 := by decide

/-- A byte of the window's words is apart from the GOT slots. -/
theorem Pre.win_got (h : Pre c) {q : BitVec 64} (hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) :
    GotApart q 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, hSP, -, -, -, -, -, -, hSA, -⟩ := h.pre
  exact (h.rs_off hR hSP hSA (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
    (show (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb by
      simp [TransformArgs.regions])))) hq).2.2.1

/-- **The entry's facts of the gathered passes that `TransformPre` does not state**: the jump table of their closure
(`gatheredJt`) in memory at the entry, its region without a wrap, its bytes safe, apart from the GOT slots, off the
window's words and the source; the message not at address `0` (the closure tells a staged pass by its pointer). `Call.gaOk_of_entry`
proves them from `TransformEntry`. -/
structure Call.GaOk (c : Call) : Prop where
  jt : BytesAt c.m0.dmem (addrOf gatheredJt.1) gatheredJt.2
  nw : NoWrap (addrOf gatheredJt.1) gatheredJt.2.length
  safe : ∀ q, InRange (addrOf gatheredJt.1) gatheredJt.2.length q → c.ArgSafe q ∧ GotApart q 1 ∧
    ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q ∧ ¬ InRange c.a.src 32 q
  msgNz : c.a.msgPtr ≠ 0

/-- A byte of the tables a gathered pass reads is safe, apart from the GOT slots, off the window's words and the
source. -/
theorem Call.GaOk.tables (hG : c.GaOk) {ev tb : BitVec 64} (hok : c.TabOk ev tb) {r : BitVec 64 × Nat}
    (hr : r ∈ tableRegions gatheredTables) {q : BitVec 64} (hin : InRange r.1 r.2 q) : c.ArgSafe q ∧ GotApart q 1 ∧
      ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q ∧ ¬ InRange c.a.src 32 q := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  rcases List.mem_append.mp ht with ht | ht
  · exact hok.safe q ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)), hin⟩
  · obtain rfl := List.mem_singleton.mp ht
    exact hG.safe q hin

/-- The tables a gathered pass reads, where the safe bytes are as at the entry. -/
theorem Call.GaOk.tablesAt (hG : c.GaOk) {d : DataMem} (ht : c.TabAt d)
    (hT : ∀ t ∈ transformTables, BytesAt d (addrOf t.1) t.2) : ∀ t ∈ gatheredTables, BytesAt d (addrOf t.1) t.2 := by
  intro t h
  rcases List.mem_append.mp h with h | h
  · exact hT t h
  · obtain rfl := List.mem_singleton.mp h
    obtain ⟨-, -, -, he⟩ := ht
    exact Agree.bytesAt hG.jt (Agree.of_region fun q hq ↦
      let s := hG.safe q hq
      he q s.1 s.2.2.1 s.2.2.2)

/-- A byte of the message's words is apart from the GOT slots. -/
theorem Pre.msg_got (h : Pre c) {q : BitVec 64} (hq : InRange c.a.msgPtr (8 * c.a.msg.length) q) :
    GotApart q 1 :=
  (h.jobByte (.inr (.inl hq))).2

end

/-! ## What the head names -/

namespace Call
variable [Kraken.Labels] (c : Call)

/-- The gathered pass at the head's ghosts: from layer `L` (ghost `80`), of `g` layers (ghost `83`). -/
abbrev gaGp (g : Nat → BitVec 64) : Gathered := c.gpOf (g 80).toNat (g 83).toNat

/-- The pass's source. -/
abbrev gaSrc (g : Nat → BitVec 64) : GSrc := c.gsrc (g 80).toNat

/-- The job's environment: the kit's frame's `224`. -/
abbrev gaEnv : BitVec 64 := gaK.e (c.kctx 0)

/-- The pass's tasks: its step by the batch. -/
abbrev gaN' (g : Nat → BitVec 64) : Nat := (c.gaGp g).step / gaBatch (c.gaSrc g)

/-- **The pass's job's invariant** (`GaInv`): the environment, the pass at region `0`'s `328`, the window, the table
at RSI with its buffers `ev`, `tb`, the window's words' address at region `0`'s `88`, the stream byte `stream`. -/
abbrev gaInv (g : Nat → BitVec 64) (stream : Bool) (ev tb : BitVec 64) : DataMem → Prop :=
  GaInv (c.gaGp g) (c.gaSrc g) stream c.a.msg.toArray c.gaEnv (c.tpB + BitVec.ofNat 64 328) c.a.win (reg c.m0 .rsi)
    (c.tpB + BitVec.ofNat 64 88) c.a.w ev tb

/-- The job's bytes. -/
abbrev gaRs (g : Nat → BitVec 64) (ev tb : BitVec 64) : List (BitVec 64 × Nat) :=
  gaJobRs (c.gaGp g) (c.gaSrc g) c.gaEnv (c.tpB + BitVec.ofNat 64 328) c.a.win (reg c.m0 .rsi)
    (c.tpB + BitVec.ofNat 64 88) c.a.w ev tb

/-- The output's bytes: the window's words and worker `0`'s `SCRATCH` cell. -/
abbrev gaBf : BitVec 64 → Prop :=
  fun q ↦ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q ∨ ScratchCellByte (c.sc.tbs 0) c.sc.off q

/-- **What a gathered pass's dispatch did**: its claims' bytes (`gaEff`), no heap, no block new and kept but the
lines. -/
abbrev gaVal (g : Nat → BitVec 64) : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
    MachineData → MachineData → Prop :=
  JobVal c.T (c.gaN' g) (gaEff (c.gaGp g) ((c.gaSrc g).model c.a.msg.toArray) (gaBatch (c.gaSrc g)) c.a.w)
    (CellSame (c.sc.tbs 0) c.sc.off) c.gaBf (fun _ ↦ False) c.sc.tbs c.sc.off (fun _ ↦ []) True

/-- **The caller's facts at a gathered pass's head**: `transform`'s precondition, the kit's stack within
`transform`'s frame and stack, between two dispatches with the window holding the passes before the pass's
layer, the read-only bytes the dispatches read as at the entry and the message and the tables in memory. -/
def GaHd (g : Nat → BitVec 64) (kc : DispCtx) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (d : MachineData) :
    Prop :=
  Pre c ∧ kc.S + fsz ≤ c.S ∧ c.DoneAt [] σc lines d ∧ c.HeapAt σc lines d ∧
    (∃ pool f z, pool.threads = c.T ∧ c.WinAt (c.gst pool (g 80).toNat f z).2.1 d.dmem) ∧ c.RoAt d.dmem ∧
    c.MsgAt d.dmem

end Call

/-! ## The frame's bytes at the head -/

section
variable [Host] {c : Call}

omit [Host] in
/-- The gathered pass's site's vtable is one of `transform`'s. -/
theorem gaK_vt : (gaK.vt, gaK.tramp) ∈ transformVtables := by decide

/-- **The head's frame bytes** from region `0`'s `88` are none a gathered pass's dispatch writes. -/
theorem ga_notDispW {w0 : Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hI : HeadInv gaK (c.kctx w0) σc lines d) {o : Nat} (h1 : 88 ≤ o) (h2 : o < 632) :
    ¬ DispW gaK (c.kctx w0) d (c.tpB + BitVec.ofNat 64 o) ∧
      InRange (c.kctx w0).base gaK.fsz (c.tpB + BitVec.ofNat 64 o) := by
  have he : c.tpB + BitVec.ofNat 64 o = (c.kctx w0).base + BitVec.ofNat 64 (o + 8) :=
    (kbase_off (fun _ ↦ c.tpB) o).symm
  rw [he]
  refine ⟨notDispW_frame hI (by omega) (by show o + 8 < 640; omega) fun s hs ↦ ?_,
    inRange_of_lt _ (by show o + 8 < 640; omega)⟩
  have hsl : ∀ s ∈ gaK.slots, s.1 + s.2.1 ≤ 28 := by decide
  have := hsl s hs
  exact offSlot_of hI.fr (by show o + 8 < 640; omega) (by show s.1 + s.2.1 ≤ 640; omega) (by omega)

/-- The window's header, the table and the tables in memory as at the entry, `TransformPre`'s table's buffers. -/
theorem Call.TabAt.parts (h : Pre c) {d : DataMem} (ht : c.TabAt d) (hk : Kept c.m0.dmem d) :
    ∃ ev tb, c.TabOk ev tb ∧ NttAt d (reg c.m0 .rsi) ev tb c.a.N ∧
      (∀ t ∈ transformTables, BytesAt d (addrOf t.1) t.2) ∧
      WindowAt d c.a.win c.a.w (c.a.windowRows * c.a.numNtts) c.a.numNtts c.a.firstRow := by
  obtain ⟨-, -, -, -, -, -, -, -, hTab, -, -, -, -, -, hwin, -⟩ := h.pre
  obtain ⟨ev, tb, hok, he⟩ := ht
  have R : ∀ r ∈ c.tabRs ev tb, Agree c.m0.dmem d r.1 r.2 :=
    fun r hr ↦ Agree.of_region fun p hp ↦
      let s := hok.safe p ⟨r, hr, hp⟩
      he p s.1 s.2.2.1 s.2.2.2
  have aW := R (c.a.win, windowHdrBytes) List.mem_cons_self
  have aN := R (reg c.m0 .rsi, nttBytes) (by simp [nttRegions])
  have aV := R (ev, 8 * (nttEvals c.a.N).length) (by simp [nttRegions])
  have aT := R (tb, tableBytes * c.a.N) (by simp [nttRegions])
  obtain ⟨⟨hv, hk1⟩, hv2, hk2⟩ := hok.ntt
  obtain ⟨w0, w8, w16, w24, w32, wnw, wal, wm⟩ := hwin
  refine ⟨ev, tb, hok, ⟨⟨Agree.vecAt hv fun i hi ↦ aN i (by unfold nttBytes; omega), Agree.ksAt hk1 aV⟩,
      Agree.vecAt hv2 (aN.sub (by unfold nttBytes; omega)), Agree.ksAt hk2 fun i hi ↦ aT i (by
        rwa [length_nttTables', ← Nat.mul_assoc] at hi)⟩,
    fun t ht ↦ Agree.bytesAt (hTab t ht).1.1 (R _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map.mpr ⟨t, ht, rfl⟩)))),
    Agree.usizeAt w0 fun i hi ↦ aW i (by unfold windowHdrBytes; omega),
    (aW.sub (by unfold windowHdrBytes; omega)).usizeAt w8,
    (aW.sub (by unfold windowHdrBytes; omega)).usizeAt w16, (aW.sub (by unfold windowHdrBytes; omega)).usizeAt w24,
    fun i hi ↦ by
      rw [(aW.sub (o := 32) (m := windowHdrBytes - 32) (by unfold windowHdrBytes; omega)) i hi]
      exact w32 i hi,
    wnw, wal, fun i hi ↦ hk _ (wm i hi)⟩

end

/-! ## The head -/

section
variable [Host] {c : Call}

end

/-! ## The end -/

section
variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {d0 d : MachineData}

/-- **Across a gathered pass's dispatch, the base part**: the ghosts are kept, the pass one of the plan's. -/
theorem BaseAt.ga_hop (h : BaseAt c 602 g d0) (hdf : d.df = false) : BaseAt c 457 g d := by
  obtain ⟨i81, -, hm, -⟩ := h.seg.2.1 rfl
  exact ⟨⟨hdf, h.b0.logd, h.b0.num⟩, fun _ ↦ h.g22 (by decide), fun _ ↦ h.g23 (by decide),
    fun h' ↦ absurd h' (by decide), fun _ ↦ h.g25 (by decide), fun _ ↦ h.g26 (by decide),
    fun _ ↦ h.g27 (by decide), fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
    fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
    fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
    fun _ h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
    ⟨fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide), fun _ ↦ ⟨hm, i81⟩,
      fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide)⟩, SrcF.none (by decide)⟩

end

section
variable [Host] {c : Call}

end

end

end ProverX64V3Clmul.Ntt.Transform
