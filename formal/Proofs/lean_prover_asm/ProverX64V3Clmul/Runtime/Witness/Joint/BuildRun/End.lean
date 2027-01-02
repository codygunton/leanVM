import ProverX64V3Clmul.Runtime.Witness.Joint.BuildRun.Cuts
import ProverAsm.Contract.Prove.CommitSizes
import ProverAsm.Layout.X64.Build.Back.EndRet
import ProverAsm.Heavy

/-!
# The premises of the trace's drop after the build hold together, with two threads and a run with a row in each table

**`trace_drop_run`**: on the model host `host2` there is a state at 2656, the end of the build, with all premises of C7.08's second text (`TraceDropKeepsWitness`, 2656 to 2658): the result of the build
(`BuildPost`) from the start at 118 of `build_premises_run`, the pool of two threads ready, a block of the caller's live and apart from the trace's blocks, the placed drop and the library's `free`. The
premise is not empty: the model's `build` has a witness for this run, and the state holds it (`WitnessAt`).

The state is built at the cut `c2656`: the run's `Witness` in the frame, the moved execution below it, the model's buffers after all fills. `end_post`, a theorem of the build's proof, gives `BuildPost` from
the cut's facts.

**What it does not show**: that a run comes to this state. The blocks that the build frees are still live in it: the text says only which blocks must be live.
-/

namespace ProverX64V3Clmul.Runtime.Witness.BuildRun

open NativeRustcX64 NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl off σ0
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Layout
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Witness.Commit (w)
open ProverAsm.Witness.LayoutBuild (ex wordAt_ws)
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.WarmState (Seed heldS held_at)
open ProverAsm.Model.Witness.Columns (Win Bufs fillTables nStepsLog)
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.S4 ProverAsm.Layout.X64.Build.Back

set_option maxRecDepth 100000

/-! ## The cut -/

/-- The cut's words with all words of the moved execution. -/
def endWs : List Write := (wG.filter fun x ↦ !(x.r == 0 && decide (488 ≤ x.off) && decide (x.off < 784))) ++ (List.range 37).map fun i ↦ ⟨0, 488 + 8 * i, 8, .lit (execE.getD i 0)⟩

/-- The end of the build with these words. -/
def cE : Cut2 := { c2656 with words := endWs }

theorem okE : CutOk cE 0 := ⟨⟨rfl, by decide +kernel⟩, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The moved execution's words that the end names. -/
def exWs : List (Write × Write) := [(⟨0, 488, 8, .var 264⟩, ⟨0, 488, 8, .lit 1⟩), (⟨0, 496, 8, .var 265⟩, ⟨0, 496, 8, .lit pagesA.toNat⟩), (⟨0, 504, 8, .var 266⟩, ⟨0, 504, 8, .lit 1⟩),
  (⟨0, 520, 8, .var 267⟩, ⟨0, 520, 8, .lit 0⟩), (⟨0, 528, 8, .var 268⟩, ⟨0, 528, 8, .lit 4⟩)]

theorem exWs_ok : (∀ x ∈ exWs, x.2 ∈ cE.words) ∧ ∀ x ∈ wG, x ∈ cE.words ++ exWs.map (·.1) := by decide +kernel

/-- The contents at the end: the model's buffers after all fills. -/
noncomputable def contE (s : Seed) (d : DataMem) (wins : Array Win) (placed : Nat) (bP : Bufs) : Cont :=
  ⟨0, bcF (argsF s d) (winsB (argsF s d) wins) (fillTables bP (winsB (argsF s d) wins) (argsF s d).fill), winsB (argsF s d) wins, 0, placed⟩

section
variable {s : Seed} {d : DataMem} {wins : Array Win} {placed : Nat} {b0 bP : Bufs}

theorem ok_end (M : ModelN wins placed b0 bP) : (contE s d wins placed bP).Ok :=
  ⟨(by decide : 0 < 6), (winB_ok M).1, (winB_ok M).2, ((same_P M).fillTables _ _).bcF _ _, (by decide : 0 < 2), M.le⟩

end

section
variable [Host] [End] {G C : Label → Nat} {S B : Nat} {σ σ2 : RtState} {d d2 : DataMem} {s : Seed} {k : Nat} {wins : Array Win} {placed : Nat} {b0 bP : Bufs}

omit [Host] [End] in
/-- A word in both memories has the same bytes. -/
theorem word_same {d d' : DataMem} {a a' : BitVec 64} {v i : Nat} (h : WordAt d a 8 v) (h' : WordAt d' a' 8 v) (hi : i < 8) : d.get? (a + BitVec.ofNat 64 i) = d'.get? (a' + BitVec.ofNat 64 i) :=
  (h.byte hi).trans (h'.byte hi).symm

omit [End] in
/-- **The execution is moved into the frame.** -/
theorem moved (hX : (contE s d wins placed bP).Ok) (hF : HostFacts G C) {i : Nat} (hi : i < 296) :
    (dC s d k (contE s d wins placed bP) cE d2).get? (rspOf (mS s d) + BitVec.ofNat 64 (480 + i)) = (dE s d).get? (proveBuildLoc.exec (mS s d) + BitVec.ofNat 64 i) := by
  obtain ⟨j, b, hj, hb, rfl⟩ : ∃ j b, j < 37 ∧ b < 8 ∧ i = 8 * j + b := ⟨i / 8, i % 8, by omega, by omega, by omega⟩
  have hm : (⟨0, 488 + 8 * j, 8, .lit (execE.getD j 0)⟩ : Write) ∈ cE.words := List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
  have hv : execE.getD j 0 < 2 ^ 64 := (by decide : ∀ j < 37, execE.getD j 0 < 2 ^ 64) j hj
  have he : (BitVec.ofNat 64 (0xFFFF8 + (488 + 8 * j)), 8, [(BitVec.ofNat 64 (execE.getD j 0)).toNat].flatMap w) ∈ entsC s d k (contE s d wins placed bP) cE :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hm, rfl⟩, rfl⟩))
  have h1 := wordAt_ws (holdCut (d2 := d2) hX okE hF he) 0 _ (by exact Nat.zero_lt_one) (by exact (BitVec.add_zero _).symm) rfl (BitVec.isLt _)
  rw [ProverAsm.Witness.EntryLoaded.nat_ofNat hv] at h1
  have h2 : WordAt (dE s d) (ex + BitVec.ofNat 64 (8 * j)) 8 (execE.getD j 0) :=
    wordAt_ws (e_ex (s := s) (d := d)) j _ hj rfl (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < execE.length from hj)]; rfl) hv
  have h := word_same h1 h2 hb
  rw [exec_mS, rspS, ← ProverAsm.Runtime.add_ofNat_add ex]
  refine Eq.trans (congrArg _ ?_) h
  show BitVec.ofNat 64 0x100000 + BitVec.ofNat 64 (480 + (8 * j + b)) = BitVec.ofNat 64 (0xFFFF8 + (488 + 8 * j)) + BitVec.ofNat 64 b
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 1
  omega

/-- **The facts at the end.** -/
theorem endC (M : ModelN wins placed b0 bP) (H : Grown G C σ d) (H2 : Grown2 s d σ σ2 d2 0) (hF : HostFacts G C) (hT : ThreadFacts C) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) :
    EndM (51200, baC.q) (wrt B) S σ 2 pE wE cellW (scW C) (argsF s d) k tbP (mS s d) [] (gC s d k (contE s d wins placed bP)) (mC s d k (contE s d wins placed bP) cE d2) := by
  have hX := ok_end (s := s) (d := d) M
  have P := (pastC (k := k) (B := B) hX okE H H2 hF hT h8 hS).toL (prem (s := s) (B := B) H hF hT h8 hS)
  have E := baseC (s := s) (k := k) (d2 := d2) hX okE H hF hT
  have hW := (bufC (k := k) hX okE H H2 hF hT).wit
  have lo : ∀ q, LooseF σ 2 (scW C) [] (mS s d) q → LooseF σ 2 (scW C) (argsF s d).taken (mS s d) q := fun _ ↦ loose_mono fun _ h ↦ absurd h List.not_mem_nil
  refine ⟨(argsF s d).taken, (scW C).lines, σ2, by rw [List.append_nil], ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun i hi ↦ moved hX hF hi⟩
  refine ⟨E.base, rfl, rfl, rfl, rfl, ?_, rfl, E.qlen, E.addrs, ?_, wins, _, baC, (linkN M).model, fun x hx i _ h ↦ ?_,
    ⟨hW.q, hW.words, hW.inputs, fun x hx ↦ hW.fresh x (List.mem_append_right _ hx), (List.pairwise_append.1 hW.apart).2.1, hW.bufs⟩⟩
  · show (9#64 : BitVec 64) = BitVec.ofNat 64 (nStepsLog 1)
    decide +kernel
  · exact ⟨P.rt, fun b hb h1 _ ↦ P.live b hb h1 List.not_mem_nil, fun q h ↦ lo q (P.own q h), fun i hi q h ↦ lo q (P.lines i hi q h), fun b hb hn q h ↦ lo q (P.new b hb hn q h), P.hole,
      fun q hn hm ↦ P.kept q (fun h ↦ hn (lo q h)) hm, P.since,
      fun q hq ↦ P.same q fun h ↦ hq (h.imp_right fun h ↦ h.imp_right fun h ↦ h.imp_right fun h ↦ h.elim (fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) .inr), fun _ h ↦ h, P.tab⟩
  · have hx : x ∈ ProverAsm.Layout.X64.Build.blocksE (gC s d k (contE s d wins placed bP)) baC (contE s d wins placed bP).B := (blocksE_perm _ _ _).mem_iff.2 (List.mem_append_right _ hx)
    rw [blocksC hX H hF hT] at hx
    refine ProverAsm.Witness.WarmProve.no_line (i := i) (q := x.1) ?_
    show InRange (lineBlock ((scW C).lines i)).1 (lineBlock ((scW C).lines i)).2 _
    rw [← h]
    exact ProverAsm.Runtime.inRange_self (blks_at 0 (by decide) x (List.mem_of_mem_take hx)).2.2

/-- **The state is at the end of the build.** -/
theorem atE_of (M : ModelN wins placed b0 bP) (H : Grown G C σ d) (H2 : Grown2 s d σ σ2 d2 0) (hF : HostFacts G C) (hT : ThreadFacts C) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) :
    ProverAsm.Layout.X64.Build.T.AtT k (mS s d) c2656 (EndM (51200, baC.q) (wrt B) S σ 2 pE wE cellW (scW C) (argsF s d) k tbP (mS s d) []) (gC s d k (contE s d wins placed bP))
      (stC s d k (contE s d wins placed bP) cE d2) := by
  have hA := atT_of (k := k) (ok_end (s := s) (d := d) M) okE H H2 hF hT (by decide +kernel) (endC (B := B) M H H2 hF hT h8 hS)
  refine ProverAsm.Layout.X64.Build.T.AtT.words (hA.addWords (ws := exWs.map (·.1)) ?_) exWs_ok.2
  have lit : ∀ {x y : Write}, (x, y) ∈ exWs → y.r = x.r → y.off = x.off → y.n = x.n → y.v.eval (cE.envAt k (gC s d k (contE s d wins placed bP)) (mC s d k (contE s d wins placed bP) cE d2)) = x.v.eval (cE.envAt k (gC s d k (contE s d wins placed bP)) (mC s d k (contE s d wins placed bP) cE d2)) →
      ∀ i < x.n, (mC s d k (contE s d wins placed bP) cE d2).dmem.get? ((cE.envAt k (gC s d k (contE s d wins placed bP)) (mC s d k (contE s d wins placed bP) cE d2)).base x.r + BitVec.ofNat 64 (x.off + i)) =
        some (Sym.byteOf (x.v.eval (cE.envAt k (gC s d k (contE s d wins placed bP)) (mC s d k (contE s d wins placed bP) cE d2))) i) := fun hm h1 h2 h3 h4 i hi ↦ by
    rw [← h1, ← h2, ← h4]
    exact hA.m.known _ (exWs_ok.1 _ hm) i (h3 ▸ hi)
  intro x hx
  simp only [exWs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact lit (List.mem_of_getElem? (i := 0) rfl) rfl rfl rfl rfl
  · exact lit (List.mem_of_getElem? (i := 1) rfl) rfl rfl rfl rfl
  · exact lit (List.mem_of_getElem? (i := 2) rfl) rfl rfl rfl rfl
  · exact lit (List.mem_of_getElem? (i := 3) rfl) rfl rfl rfl rfl
  · exact lit (List.mem_of_getElem? (i := 4) rfl) rfl rfl rfl rfl

end

/-! ## On the host -/

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost
open ProverAsm.Witness.Place ProverAsm.Witness.Place.All

section

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- The trace's drop is one of the listed functions. -/
theorem placed_drop (h : ProverAsm.Contract.Prove.PlacedCode.ListPlaced) : ∃ k, Placed ProverX64V3Clmul.Execute.TraceTraceTrace.code k :=
  h (ProverX64V3Clmul.Execute.TraceTraceTrace.entryLabel, _) (List.mem_flatten.mpr ⟨ProverAsm.Statement.X64.executeFns, List.mem_of_getElem? (i := 2) rfl, List.mem_of_getElem? (i := 85) rfl⟩)

/-- **The premises of the trace's drop (2656 to 2658) hold together**, with two threads: the placed code of the prover and of the drop, `free` with its stack, the build's result at `m` from a start `m₀` that
meets `BuildPre`, the dispatches' runtime with the caller's block `(bc, nBc)` live and apart from the trace's blocks. The state holds the model's witness of the run. -/
theorem trace_drop_run (s : Seed) : ∃ (rt : Runtime) (S Sd : Nat) (pool wp cell tb : BitVec 64) (k : Nat) (σ : RtState) (T : Nat) (sc : Scratches) (a : BuildArgs) (m₀ m : MachineData)
    (bc : BitVec 64) (nBc : Nat),
    2 ≤ T ∧ Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ ((∃ k, Placed ProverX64V3Clmul.Execute.TraceTraceTrace.code k) ∧ ∃ Sf, FreeSpec rt Sf ∧ Sf + 48 ≤ Sd) ∧ Sd + 8 ≤ S ∧
      BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m₀ ∧
      (BuildPost rt S σ T pool wp cell tb sc proveBuildLoc a m₀ m ∧
        ∃ σ' lines, DispatchRt rt σ σ' pool wp cell T sc a.taken lines m₀ m ∧ (bc, nBc) ∈ σ'.live ∧ 0 < nBc ∧ RegionsApart [(bc, nBc)] (traceBlocks m.dmem (proveBuildLoc.trace m₀))) ∧
      ∃ chunk w, 0 < chunk ∧ ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w ∧
        ProverAsm.Statement.WitnessAt (fun _ ↦ True) m.dmem (proveBuildLoc.witness m₀) w.q.toList (w.words.toList.map (·.toList)) (w.inputs.toList.map (·.toList))
          (fun d p ↦ ProverAsm.Contract.Bus.Callees.LayoutAt d p a.layout) a.mem.len.log2 (nStepsLog a.trace.keccak.size) LeanVM.Protocol.Verifier.keccakDepth a.trace.keccak.size := by
  obtain ⟨_⟩ := ProverAsm.Witness.WarmProve.end_exists
  obtain ⟨B, Sw, hB, hc, k, hk⟩ := Cold.build_calls
  have hT := ProverAsm.Witness.ColdFill.threads2
  obtain ⟨σ, d, H⟩ := grown hostFacts2
  have hp := prem (s := s) (B := B) (S := 0x40000) H hostFacts2 hT (by decide) (Nat.le_refl _)
  obtain ⟨wins, placed, b0, bP, M⟩ := model_run hp.carveOk
  obtain ⟨σ2, d2, H2⟩ := grown2 H hostFacts2 s (t := 0) (by decide)
  have hX := ok_end (s := s) (d := d) M
  have hA := atE_of (k := k) (B := B) (S := 0x40000) M H H2 hostFacts2 hT (by decide) (Nat.le_refl _)
  have hb := end_post hp (by decide) (κ := 5) rfl hA
  have hP := pastC (k := k) (B := B) hX okE H H2 hostFacts2 hT (S := 0x40000) (by decide) (Nat.le_refl _)
  obtain ⟨_, chunk, h0, -, -, -, -, -, -, -, -, -, -, -, hq, -, -, -, hW⟩ := id hb
  obtain ⟨L, w, -, -, hw, -⟩ := (rows_run (P := placesN) (inputs := (argsF s d).inputs)).build layout_run h0
  refine ⟨wrt B, 0x40000, B + 48, pE, wE, cellW, tbP, k, σ, 2, scW (startOf cellsAt), argsF s d, mS s d, _, 0x100804E0, 0x80000, Nat.le_refl 2, hk,
    ⟨placed_drop hc.code.list, B, hc.contracts.1.2.2.2.2.2.2.2.2.2.2.1, Nat.le_refl _⟩, by omega, pre_of_grown H hostFacts2 hT (by decide) (Nat.le_refl _), ⟨⟨hb.toPost, hP.hole⟩, σ2, (scW (startOf cellsAt)).lines, hP.rt, ?_,
      by decide, fun q hq' hx ↦ ?_⟩, chunk, w, h0, hw, hW w hw⟩
  · exact (H2.live _).2 (.inr ((live_iff H).2 (.inr (by rw [ProverAsm.Witness.LaterCall.live_eqL]; exact List.mem_append_left _ (List.mem_of_getElem? (i := 1) rfl)))))
  · obtain ⟨r, hr, hq'⟩ := hq'
    obtain rfl := List.mem_singleton.1 hr
    have h1 := held_at ⟨((0x100804E0#64, 0x80000) : BitVec 64 × Nat), List.mem_of_getElem? (i := 1) rfl, hq'⟩
    obtain ⟨r, hr, hx⟩ := hx
    rw [show traceBlocks (stC s d k (contE s d wins placed bP) cE d2).data.dmem (proveBuildLoc.trace (mS s d)) = _ from hq] at hr
    rw [trace_eq] at hr
    have h2 := runR_at r (trace_sub hr)
    have := ProverAsm.Witness.LayoutBuild.inRange_bound rfl hx (by omega)
    omega

end

#guard_axioms trace_drop_run

end ProverX64V3Clmul.Runtime.Witness.BuildRun
