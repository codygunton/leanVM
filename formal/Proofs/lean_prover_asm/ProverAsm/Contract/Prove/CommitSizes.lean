module

public import ProverAsm.Contract.Prove.RunRows
public import ProverAsm.Contract.Layout.X64
public import ProverAsm.Contract.Prove.TranscriptSizes
import ProverAsm.Model.Witness.Columns.Equiv
import ProverAsm.Heavy

/-!
# The commitment's sizes from the build

`CommitPre` asks three facts on the sizes of `commit_keeping`'s message: its length is the word at `1840(%rsp)`, it is
`nLanes` blocks of `2^(log_n - 6)` words with `1 ≤ nLanes ≤ 64`, and `log_n` is in range. `CommitSizes` states them on
the frame's words that the code reads (`1840`, `1992`, `2000`).

- `CommitSizes.clauses`: `CommitPre`'s numeric clauses, at a rate in `1..=4`;
- `commitSizes_of_witness`: from the `Witness` at `1824(%rsp)` with a layout that `buildLayout` accepts;
- **`commitSizes_of_build`**: from `BuildPostTabs`, for a run (`RunRows`) at the layout of its sizes, with `mu` in the
  range that the check after `layout_of` leaves (`LayoutOfFragOk`);
- `layoutRs_of_args`: `LayoutOfFragOk`'s layout is the layout of the run's sizes.

The code from the build's end (2656) to the commitment's start (3267) keeps the three words
(`CommitSizes.of_words`).

**Open.** `RunRows` (lane B, see there), and that `BuildArgs` are the execution's at the start of the `layout_of`
fragment (`ExecAt`, `ProgAt`: the executor's contract).
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Contract.Layout

@[expose] public section

/-- **The commitment's sizes** in the frame of `m`, for the message `msg`: its length at `1840(%rsp)`, `log_n` at
`1992(%rsp)`, the number of lane blocks at `2000(%rsp)`. -/
structure CommitSizes (msg : List K) (m : MachineData) : Prop where
  len : frameWord m 1840 = msg.length
  words : msg.length = frameWord m 2000 * 2 ^ (frameWord m 1992 - 6)
  logGe : 16 ≤ frameWord m 1992
  logLe : frameWord m 1992 ≤ 30
  lanesGe : 1 ≤ frameWord m 2000
  lanesLe : frameWord m 2000 ≤ 64

/-- **`CommitPre`'s numeric clauses**, and the live-in on the message's length, at a rate in `1..=4`. -/
theorem CommitSizes.clauses {msg : List K} {m : MachineData} (h : CommitSizes msg m) (h1 : 1 ≤ frameWord m 136)
    (h4 : frameWord m 136 ≤ 4) :
    (proveCommitLoc.msgLen m = msg.length ∧ 6 < proveCommitLoc.logN m ∧ 1 ≤ proveCommitLoc.rate m ∧
      proveCommitLoc.logN m - 6 + proveCommitLoc.rate m ≤ 57 ∧
      ∃ nLanes, msg.length = nLanes * 2 ^ (proveCommitLoc.logN m - 6) ∧ 1 ≤ nLanes ∧ nLanes ≤ 64) ∧
    frameWord m 1840 = frameWord m 2000 * 2 ^ (frameWord m 1992 - 6) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  refine ⟨⟨a1, ?_, h1, ?_, _, a2, a5, a6⟩, a1.trans a2⟩
  · show 6 < frameWord m 1992
    omega
  · show frameWord m 1992 - 6 + frameWord m 136 ≤ 57
    omega

/-- The sizes hold where the three words are kept. -/
theorem CommitSizes.of_words {msg : List K} {m m' : MachineData} (h : CommitSizes msg m)
    (hw : ∀ o ∈ [1840, 1992, 2000], frameWord m' o = frameWord m o) : CommitSizes msg m' := by
  have e1 := hw 1840 (by decide)
  have e2 := hw 1992 (by decide)
  have e3 := hw 2000 (by decide)
  exact ⟨e1.trans h.len, by rw [e2, e3]; exact h.words, by rw [e2]; exact h.logGe, by rw [e2]; exact h.logLe,
    by rw [e3]; exact h.lanesGe, by rw [e3]; exact h.lanesLe⟩

/-- **The verifier's stack**: at least `2^16` words, and `1` to `64` lanes. -/
theorem stack_bounds {bytecode : List K} {κ : Nat} {acc : Rows} {L : Layout}
    (hL : buildLayout bytecode κ (acc.tabs.toList.map (·.size)) = some L) :
    16 ≤ L.stackLog ∧ 1 ≤ L.stackLanes ∧ L.stackLanes ≤ 64 := by
  obtain ⟨-, -, -, -, -, hlog, h6, hP, hlanes⟩ := ProverAsm.Model.Witness.Columns.layout_facts hL
  have hD : 0 < 2 ^ (L.stackLog - 6) := Nat.two_pow_pos _
  have h64 : 2 ^ L.stackLog = 64 * 2 ^ (L.stackLog - 6) := by
    rw [show 64 = 2 ^ 6 from rfl, ← Nat.pow_add]
    congr 1
    omega
  obtain ⟨hb1, hb2⟩ := ProverAsm.Model.Witness.Columns.committed_bounds _ _ h6 hP
  rw [← hlanes, Nat.shiftLeft_eq] at hb1 hb2
  refine ⟨?_, ?_, ?_⟩
  · rw [hlog, ProverAsm.Model.Witness.Columns.placementsOf_eq]
    exact Nat.le_max_left _ _
  · have hpos : 0 < ProverAsm.Model.Witness.Columns.placedTotal (ProverAsm.Model.Witness.Columns.kappasOf L) := by
      have h5 : (5 : Nat) ∈ ProverAsm.Model.Witness.Columns.blockColsOf (ProverAsm.Model.Witness.Columns.kappasOf L) :=
        (ProverAsm.Model.Witness.Columns.mem_blockColsOf_layout L 5).mpr (by decide)
      exact (Nat.two_pow_pos _).trans_le (List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map_of_mem h5))
    rcases Nat.eq_zero_or_pos L.stackLanes with h0 | h0
    · rw [h0, Nat.zero_mul] at hb1
      omega
    · exact h0
  · rw [h64] at hb2
    exact Nat.le_of_mul_le_mul_right hb2 hD

section
variable {m : MachineData}

theorem frameAt_add (m : MachineData) (o k : Nat) : frameAt m o + BitVec.ofNat 64 k = frameAt m (o + k) := by
  show rspOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 k = rspOf m + BitVec.ofNat 64 (o + k)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The sizes from the `Witness`** at `1824(%rsp)`: its stack `q` has the layout's lanes. -/
theorem commitSizes_of_witness {R : BitVec 64 → Prop} {q : List K} {virtOut virtIn : List (List K)}
    {Lr : ProverAsm.Model.Layout.LayoutRs} {logMem nLog depth steps : Nat}
    (hw : ProverAsm.Statement.WitnessAt R m.dmem (frameAt m 1824) q virtOut virtIn
      (fun d p => ProverAsm.Contract.Bus.Callees.LayoutAt d p Lr) logMem nLog depth steps)
    (hq : q.length = Lr.shape.nLanes * 2 ^ (Lr.shape.mu - 6)) (h16 : 16 ≤ Lr.shape.mu) (h30 : Lr.shape.mu ≤ 30)
    (h1 : 1 ≤ Lr.shape.nLanes) (h64 : Lr.shape.nLanes ≤ 64) : CommitSizes q m := by
  obtain ⟨⟨_, _, -, -, hlen, -⟩, -, -, hl, -⟩ := hw
  obtain ⟨-, -, -, -, hmu, hn, -⟩ := hl
  have e1 : frameWord m 1840 = q.length := by
    have := ProverAsm.Contract.Transcript.wordOf_natAt hlen
    rwa [show ProverAsm.Statement.at' (frameAt m 1824) 16 = frameAt m 1840 from frameAt_add m 1824 16] at this
  have e2 : frameWord m 1992 = Lr.shape.mu := by
    have := (ProverAsm.Bus.X64.wordAt_of_usizeAt hmu).2
    rwa [show off (ProverAsm.Statement.at' (frameAt m 1824) 72) 96 = frameAt m 1992 by
      show frameAt m 1824 + BitVec.ofNat 64 72 + BitVec.ofNat 64 96 = _
      rw [frameAt_add, frameAt_add]] at this
  have e3 : frameWord m 2000 = Lr.shape.nLanes := by
    have := (ProverAsm.Bus.X64.wordAt_of_usizeAt hn).2
    rwa [show off (ProverAsm.Statement.at' (frameAt m 1824) 72) 104 = frameAt m 2000 by
      show frameAt m 1824 + BitVec.ofNat 64 72 + BitVec.ofNat 64 104 = _
      rw [frameAt_add, frameAt_add]] at this
  exact ⟨e1, by rw [e2, e3]; exact hq, by rw [e2]; exact h16, by rw [e2]; exact h30, by rw [e3]; exact h1,
    by rw [e3]; exact h64⟩

variable {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs}

/-- **The build's `Witness`**, for a run at the layout of its sizes whose `mu` passes the check: `Columns::build` gives
some `w` for some chunk, `1824(%rsp)` holds it, and the frame's words are the sizes of its stack. -/
theorem witness_of_build [Kraken.Labels] {rt : Runtime} {S T : Nat} {σ : RtState} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {m1 : MachineData} (h : BuildPostRtTabs rt S σ T pool wp cell tb sc proveBuildLoc a m1 m)
    (hr : RunRows prog img steps a)
    (hl : a.layout = ProverAsm.Model.Layout.layoutOf prog.logSize κ (rowCounts prog img steps))
    (hmu : a.layout.shape.mu ≤ Whir.maxLogStack) :
    ∃ (chunk : Nat) (w : ProverAsm.Model.Witness.Columns.StackWitness), 0 < chunk ∧
      ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w ∧
      ProverAsm.Statement.WitnessAt (fun _ => True) m.dmem (frameAt m 1824) w.q.toList
        (w.words.toList.map (·.toList)) (w.inputs.toList.map (·.toList))
        (fun d p => ProverAsm.Contract.Bus.Callees.LayoutAt d p a.layout) a.mem.len.log2
        (ProverAsm.Model.Witness.Columns.nStepsLog a.trace.keccak.size) keccakDepth a.trace.keccak.size ∧
      CommitSizes w.q.toList m := by
  obtain ⟨_, chunk, hc, hrsp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hW⟩ := h
  obtain ⟨L, w, hL, hs, hw, hq⟩ := hr.build hl hc
  have hW := hW w hw
  have hf : proveBuildLoc.witness m1 = frameAt m 1824 := by
    show off (rspOf m1) 1824 = off (rspOf m) 1824
    rw [hrsp]
  rw [hf] at hW
  obtain ⟨h16, h1, h64⟩ := stack_bounds hL
  have emu : a.layout.shape.mu = L.stackLog :=
    congrArg ProverAsm.Model.Witness.Columns.StackLayout.mu hs
  have en : a.layout.shape.nLanes = L.stackLanes :=
    congrArg ProverAsm.Model.Witness.Columns.StackLayout.nLanes hs
  refine ⟨chunk, w, hc, hw, hW, commitSizes_of_witness hW ?_ (by rw [emu]; exact h16) hmu (by rw [en]; exact h1)
    (by rw [en]; exact h64)⟩
  rw [Array.length_toList, hq, emu, en, Nat.shiftLeft_eq]

/-- **The commitment's sizes from the build**, for a run at the layout of its sizes whose `mu` passes the check: the
build's `Witness` at `1824(%rsp)` holds some `w`, and the frame's words are the sizes of its stack. -/
theorem commitSizes_of_build [Kraken.Labels] {rt : Runtime} {S T : Nat} {σ : RtState} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {m1 : MachineData} (h : BuildPostRtTabs rt S σ T pool wp cell tb sc proveBuildLoc a m1 m)
    (hr : RunRows prog img steps a)
    (hl : a.layout = ProverAsm.Model.Layout.layoutOf prog.logSize κ (rowCounts prog img steps))
    (hmu : a.layout.shape.mu ≤ Whir.maxLogStack) :
    ∃ w : ProverAsm.Model.Witness.Columns.StackWitness,
      ProverAsm.Statement.WitnessAt (fun _ => True) m.dmem (frameAt m 1824) w.q.toList
        (w.words.toList.map (·.toList)) (w.inputs.toList.map (·.toList))
        (fun d p => ProverAsm.Contract.Bus.Callees.LayoutAt d p a.layout) a.mem.len.log2
        (ProverAsm.Model.Witness.Columns.nStepsLog a.trace.keccak.size) keccakDepth a.trace.keccak.size ∧
      CommitSizes w.q.toList m :=
  let ⟨_, w, _, _, h1, h2⟩ := witness_of_build h hr hl hmu
  ⟨w, h1, h2⟩

/-- **The sizes that `layout_of` reads are the run's**: the state `m` at the fragment's start holds the run's execution and program. -/
theorem layoutWords_of_args (hr : RunRows prog img steps a) (he : ExecAt m.dmem (execAt m) a)
    (hp : ProgAt m.dmem (reg m .rsi) a.prog) :
    proveLayoutOfLoc.progLen m = 2 ^ prog.logSize ∧ proveLayoutOfLoc.memLen m = 2 ^ κ ∧
      proveLayoutOfLoc.rows m = rowCounts prog img steps := by
  obtain ⟨⟨-, hlen, -⟩, -, -, -, -, ht, -⟩ := he
  obtain ⟨p, ⟨_, -, -, hpl, -⟩, -⟩ := hp
  have e1 : proveLayoutOfLoc.progLen m = 2 ^ prog.logSize :=
    (ProverAsm.Bus.X64.wordAt_of_usizeAt hpl).2.trans hr.size
  have e2 : proveLayoutOfLoc.memLen m = 2 ^ κ :=
    (ProverAsm.Bus.X64.wordAt_of_usizeAt hlen).2.trans hr.agrees.memLen
  have hR : ∀ t, ((rowsOf (powIndex κ) img prog.logSize steps).tabs.getD t #[]).size =
      ((ProverAsm.Model.Witness.Tables.entriesOf (powIndex κ) img prog.logSize steps).tabs.getD t #[]).size :=
    fun t => by
      rw [ProverAsm.Model.Witness.Tables.rowsOf_tabs]
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
      cases (ProverAsm.Model.Witness.Tables.entriesOf (powIndex κ) img prog.logSize steps).tabs[t]? <;> simp
  obtain ⟨rs, htr, h0, h1, h2, h3, h4, h5⟩ := hr.trace
  obtain ⟨t0, t1, t2, t3, t4, t5, -⟩ := ht
  have hoff : ∀ (x : BitVec 64) (i j k : Nat), i + j + k = i + j + k → off (off (off x i) j) k = off x (i + j + k) :=
    fun x i j k _ => by
      show x + BitVec.ofNat 64 i + BitVec.ofNat 64 j + BitVec.ofNat 64 k = x + BitVec.ofNat 64 (i + j + k)
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]
  have hoff2 : ∀ (x : BitVec 64) (i k : Nat), off (off x i) k = off x (i + k) := fun x i k => by
    show x + BitVec.ofNat 64 i + BitVec.ofNat 64 k = x + BitVec.ofNat 64 (i + k)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e3 : proveLayoutOfLoc.rows m = rowCounts prog img steps := by
    have key : ∀ t (h : t < 6), wordOf m.dmem (rowCountAt m t) 8 =
        ((rowsOf (powIndex κ) img prog.logSize steps).tabs.getD t #[]).size := by
      intro t ht'
      rw [hR]
      unfold rowCountAt
      have f0 := (ProverAsm.Bus.X64.wordAt_of_usizeAt t0.2.1).2
      have f1 := (ProverAsm.Bus.X64.wordAt_of_usizeAt t1.2.1).2
      have f2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt t2.2.1).2
      have f3 := (ProverAsm.Bus.X64.wordAt_of_usizeAt t3.2.1).2
      have f4 := (ProverAsm.Bus.X64.wordAt_of_usizeAt t4.2.1).2
      have f5 := (ProverAsm.Bus.X64.wordAt_of_usizeAt t5.2.1).2
      rw [hoff2] at f0
      rw [hoff _ _ _ _ rfl] at f1 f2 f3 f4 f5
      rw [htr] at f0 f1 f2 f3 f4 f5
      have g0 := h0.length_eq
      have g1 := h1.length_eq
      have g2 := h2.length_eq
      have g3 := h3.length_eq
      have g4 := h4.length_eq
      have g5 := h5.length_eq
      simp only [Array.length_toList] at g0 g1 g2 g3 g4 g5
      simp only [ProverAsm.Model.Trace.RowSet.toTables, List.size_toArray, List.length_map] at f0 f1 f2 f3 f4 f5
      match t, ht' with
      | 0, _ => exact f0.trans g0
      | 1, _ => exact f1.trans g1
      | 2, _ => exact f2.trans g2
      | 3, _ => exact f3.trans g3
      | 4, _ => exact f4.trans g4
      | 5, _ => exact f5.trans g5
    refine Vector.ext fun i hi => ?_
    show (Vector.ofFn _)[i] = (Vector.ofFn _)[i]
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
    exact key i hi
  exact ⟨e1, e2, e3⟩

/-- **`LayoutOfFragOk`'s layout is the layout of the run's sizes**: the state `m` at the fragment's start holds the
run's execution and program. -/
theorem layoutRs_of_args (hr : RunRows prog img steps a) (he : ExecAt m.dmem (execAt m) a)
    (hp : ProgAt m.dmem (reg m .rsi) a.prog) :
    proveLayoutOfLoc.layoutRs m = ProverAsm.Model.Layout.layoutOf prog.logSize κ (rowCounts prog img steps) := by
  obtain ⟨e1, e2, e3⟩ := layoutWords_of_args hr he hp
  unfold LayoutOfLoc.layoutRs
  rw [e1, e2, e3, Nat.log2_two_pow, Nat.log2_two_pow]

/-- **The commitment's sizes from the layout and the build**: the `layout_of` fragment's `Ok` exit from `m0`, where the
run's execution and program are, then the build with that layout. -/
theorem commitSizes_of_layout [Kraken.Labels] {rt : Runtime} {S S0 T : Nat} {σ σ0 : RtState}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {m0 m0' m1 : MachineData}
    (h0 : LayoutOfFragOk rt S0 σ0 proveLayoutOfLoc m0 m0') (hr : RunRows prog img steps a)
    (he : ExecAt m0.dmem (execAt m0) a) (hp : ProgAt m0.dmem (reg m0 .rsi) a.prog)
    (hl : a.layout = proveLayoutOfLoc.layoutRs m0)
    (h : BuildPostRtTabs rt S σ T pool wp cell tb sc proveBuildLoc a m1 m) :
    ∃ w : ProverAsm.Model.Witness.Columns.StackWitness,
      ProverAsm.Statement.WitnessAt (fun _ => True) m.dmem (frameAt m 1824) w.q.toList
        (w.words.toList.map (·.toList)) (w.inputs.toList.map (·.toList))
        (fun d p => ProverAsm.Contract.Bus.Callees.LayoutAt d p a.layout) a.mem.len.log2
        (ProverAsm.Model.Witness.Columns.nStepsLog a.trace.keccak.size) keccakDepth a.trace.keccak.size ∧
      CommitSizes w.q.toList m := by
  obtain ⟨_, _, -, -, -, -, -, -, -, -, -, hmu⟩ := h0
  exact commitSizes_of_build h hr (hl.trans (layoutRs_of_args hr he hp)) (by rw [hl]; exact hmu)

end

end

#guard_axioms commitSizes_of_layout

end ProverAsm.Contract.Prove
