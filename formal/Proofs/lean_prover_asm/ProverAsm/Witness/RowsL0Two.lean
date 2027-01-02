module

public import ProverAsm.Witness.RowsTwoPre
public import ProverAsm.Commit.X64.Rows.L0Handoff
import ProverAsm.Witness.TransformTwoOnce
import ProverAsm.Witness.WhirPre
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BalanceCallees.TasksNext.Arith
import ProverAsm.Heavy

/-!
# The state at the L0 call of `rows` for a codeword that is not kept, with two threads

`l0_handoff_two`: all that `SelectedRowsAtL0` (`ProverAsm/Commit/X64/Rows/SelectedTarget.lean`) asks of the state after
`group_positions` has returned, for a codeword of tag `2`, in the two-thread memory of `TwoState.lean`, on each host with the
facts of `HostFacts` and `ThreadFacts`, for each `S ≤ 65528`.

- The message is one lane of `2 ^ 16` zero words (`logN = 22`, `ρ = 1`), and the code has `2 ^ 17` rows of eight words. One query
  opens the group of the 16 rows from `0`.
- The deep pass starts at layer `3`. So the plan rebuilds the rows from the lanes (`RebuildsFromLanes`): the layers `1` and `2` in
  one gathered pass, then sub-blocks of `2 ^ 14` rows.
- `commit_keeping` gives tag `2` only above `2 ^ 32` bytes, and this codeword has `2 ^ 23`. So the program does not reach this
  state. The preconditions do not ask for the size, and the memory of `TwoState.lean` has no room for a codeword above it.
- The runtime `rtL` is the model library's (`wrt`) with an invariant that says nothing of the live blocks, so the call's buffers
  are live outside the model's heap, without its block headers. The placed code and the library's contracts are premises on the
  host. They are not here, and it is not shown that the contracts hold of `rtL`.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt rgN rgN' HeapInv)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent w usizeAt_of)
open ProverAsm.Statement (TablesAt tableRegions RodataSafe vtableRegions dispatchVtables tlsIndexRegions TlsIndexAt)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Commit.X64.Keep (dataBlocks codewordBlock)
open Deployment.C4.Target

@[expose] public section

/-! ## The data -/

abbrev rL : BitVec 64 := 0x20100000#64
abbrev pkL : BitVec 64 := off rL 1504
abbrev msgL : BitVec 64 := 0x20200000#64
abbrev nodesL : BitVec 64 := 0x20300000#64
abbrev evL : BitVec 64 := 0x20400000#64
abbrev tbL : BitVec 64 := 0x20410000#64
abbrev grpL : BitVec 64 := 0x20500000#64

/-- The words: the group's `Vec`, the message's length and address, the `ProverData`, and the group's positions. -/
def wsL : List (BitVec 64 × Nat) := [
  (off rL 336, 16), (off (off rL 336) 8, 0x20500000), (off (off rL 336) 16, 16), (off rL 560, 65536), (off rL 664, 0x20200000),
  (pkL, 2), (off pkL 8, 17), (off pkL 16, 8), (off pkL 24, 1), (off pkL 32, 3), (off pkL 40, 14), (off pkL 48, 1),
  (off pkL 72, 153), (off (off pkL 72) 8, 0x20400000), (off (off pkL 72) 16, 153), (off (off pkL 72) 24, 17),
  (off (off (off pkL 72) 24) 8, 0x20410000), (off (off (off pkL 72) 24) 16, 17), (off pkL 120, 16383),
  (off (off pkL 120) 8, 0x20300000), (off (off pkL 120) 16, 16383), (off (off pkL 120) 24, 4),
  (off (off pkL 120) 32, 131072), (off pkL 160, 8)] ++ (List.range 16).map fun i ↦ (off grpL (8 * i), i)

/-- The message. -/
@[irreducible] def msgW : List K := List.replicate 65536 0

/-- The code's word. -/
def wordL : Word := committedWord 22 1 msgW

/-- The tree's nodes from the cut on. -/
@[irreducible] def nodesW : List Digest256 := cutNodes 17 (cutOf 17) wordL

/-- The buffers: the message, the tree's nodes, the table's two. Only their lengths are ever computed. -/
def osL : List Ent := [
  (msgL, 524288, msgW.flatMap K.toBytes), (nodesL, 524256, nodesW.flatMap LeanVM.Protocol.KeccakHash.digestBytes),
  (evL, 1224, (nttEvals 17).flatMap K.toBytes), (tbL, 104448, (nttTables 17).flatMap K.toBytes)]

def esL : List Ent := wsL.map (fun p ↦ (p.1, 8, w p.2)) ++ osL

/-- Their places. -/
def layL : List (BitVec 64 × Nat) :=
  wsL.map (fun p ↦ (p.1, 8)) ++ [(msgL, 524288), (nodesL, 524256), (evL, 1224), (tbL, 104448)]

/-- The call's regions: the result, the `ProverData`'s codeword, the message, the group, the table with its buffers. -/
def rsL : List (BitVec 64 × Nat) := [(off rL 256, 24), (pkL, 72), (msgL, 524288), (grpL, 128), (off rL 1576, 48),
  (evL, 1224), (tbL, 104448)]

/-- The blocks of the call. -/
def liveL : List (BitVec 64 × Nat) := [(msgL, 524288), (nodesL, 524256), (evL, 1224), (tbL, 104448), (grpL, 128)]

/-- The runtime's state: `sT` with the call's blocks live. -/
def sL [Host] [End] : RtState := { sT with live := liveL ++ sT.live }

/-- **The model library's runtime**, its invariant without the live blocks. -/
def rtL : Runtime where
  budget := 64
  Inv σ d := ∃ l h, HeapInv { σ with live := l } d h
  inv_frame _ _ _ := fun ⟨l, h, hi⟩ he => ⟨l, h, hi.frame he⟩
  current := 0x98#64
  pre _ := True
  inv_rec _ _ := fun ⟨_, _, hi⟩ _ h0 hn => hi.record h0 hn
  inv_tls _ _ _ := fun ⟨_, _, hi⟩ ⟨_, _, hi'⟩ i _ _ => by
    obtain ⟨v, hw, h1, h2⟩ := hi.threads
    obtain ⟨v', hw', h1', h2'⟩ := hi'.threads
    obtain rfl := hw.2.symm.trans hw'.2
    dsimp only at h1 h1' h2 h2'
    rw [h1, h1', h2, h2']
    exact ⟨rfl, rfl⟩

section
variable [Host] [End]

/-- The state at the group's return. -/
def mL (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x20100000 }
  dmem := dT G C esL
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

end

end

public section

theorem msg_l0 : msgW.length = 65536 := by
  unfold msgW
  exact List.length_replicate

theorem lay_l0 : esL.map (fun e ↦ (e.1, e.2.1)) = layL := by
  unfold esL layL
  rw [List.map_append, List.map_map]
  rfl

theorem evals_l0 : (nttEvals 17).length = 153 := by
  simp only [nttEvals, evalRow, List.length_flatMap, List.length_map, List.length_range]
  decide

theorem nodes_eq : cutNodes 17 (cutOf 17) wordL = nodesW := by
  unfold nodesW
  rfl

theorem nodes_l0 : nodesW.length = 16383 := by
  unfold nodesW cutNodes
  simp only [List.length_flatMap, List.length_map, List.length_range]
  decide

theorem digests_len (xs : List Digest256) : (xs.flatMap LeanVM.Protocol.KeccakHash.digestBytes).length = 32 * xs.length :=
  ProverAsm.Witness.WhirPre.length_flatMap_digest xs

theorem data_l0 : Data esL where
  len e he := by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
      exact NativeRustc.length_wordBytes _
    · have h : ∀ e ∈ osL, e.2.2.length = e.2.1 := by
        unfold osL
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          ProverAsm.Contract.Commit.length_flatMap_toBytes, ProverAsm.Contract.Commit.length_nttTables, evals_l0,
          digests_len, nodes_l0, msg_l0]
        decide
      exact h e he
  lay := by
    rw [lay_l0]
    decide +kernel
  area x hx := by
    have h : ∀ r ∈ layL, 0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000 := by decide +kernel
    exact h (x.1, x.2.1) (lay_l0 ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- The words are of 64 bits. -/
theorem wsL_lt : ∀ p ∈ wsL, p.2 < 2 ^ 64 := by decide +kernel

theorem positions_l0 : l0Positions 22 1 msgW [0] = List.range 16 := by
  unfold l0Positions
  simp [ProverAsm.Model.Merkle.CutTree.groupPositions, ProverAsm.Model.Merkle.CutTree.groups,
    ProverAsm.Model.Merkle.dedupAdjacent, cutOf, List.range_eq_range']

/-- The plan rebuilds from the lanes. -/
theorem plan_l0 : planDeepStart 2 17 8 1 = 3 ∧ planFit (2 ^ 17) 8 = 14 ∧ RebuildsFromLanes 2 17 8 1 := by
  have h1 : planDeepStart 2 17 8 1 = 3 := by
    unfold planDeepStart planParLog
    rw [ProverAsm.Bus.X64.BalanceCallees.TasksNext.npot_eq (n := 2) (e := 1) (by decide) (by decide)]
    decide +kernel
  have h2 : planFit (2 ^ 17) 8 = 14 := by decide +kernel
  refine ⟨h1, h2, ?_⟩
  unfold RebuildsFromLanes
  rw [h1, h2]
  decide

theorem live_places : ∀ b ∈ liveL, 0x20100010 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x28000000 ∧ 0 < b.2 := by decide +kernel

theorem live_apart : liveL.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := by
  unfold Apart
  decide +kernel

/-- The image's objects that the call names. -/
theorem run_quiet : (∀ p ∈ tabParts runLayersTables, Quiet p.1 ∧ p.2.1 + p.2.2 ≤ 0x4000) ∧
    ((tabParts runLayersTables).map (·.1)).Nodup := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    exact parts_quiet _ (List.mem_map.mpr ⟨t, run_mem ht, rfl⟩)
  · unfold tabParts
    rw [List.map_map]
    exact tables_quiet.2.sublist ((List.sublist_append_left _ _).map _)

section
variable [Host] [End] {G C : Label → Nat} {S : Nat}

theorem uL (i : Nat) (h : i < wsL.length) : UsizeAt (dT G C esL) (wsL[i]'h).1 (wsL[i]'h).2 :=
  usizeAt_of (dT_holds data_l0 ((wsL[i]'h).1, 8, w (wsL[i]'h).2)
    (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.getElem_mem h, rfl⟩))) (wsL_lt _ (List.getElem_mem h))

theorem eL (i : Nat) (h : i < 4) : HoldsAt (dT G C esL) ((osL)[i]'h).1 ((osL)[i]'h).2.2 :=
  dT_holds data_l0 _ (List.mem_append_right _ (List.getElem_mem (l := osL) h))

theorem wordOfL (i : Nat) (h : i < wsL.length) : wordOf (dT G C esL) (wsL[i]'h).1 8 = (wsL[i]'h).2 :=
  (ProverAsm.Bus.X64.wordAt_of_usizeAt (uL i h)).2

theorem stack_l0 (hS : S ≤ 65528) : StackAt (mL G C) (S + 8) 0x200F0000 0x20100000 where
  rsp := rfl
  room := by omega
  low := by decide
  top := by decide

omit [End] in
theorem regs_l0 (hF : HostFacts G C) :
    CallRegs (rsL ++ (tabParts runLayersTables).map partOf) 0x200F0000 0x20100000 :=
  .append hF (area_regs (by decide +kernel) (by unfold Apart; decide +kernel)) (by decide +kernel)
    (parts_regs hF (fun p hp => (run_quiet.1 p hp).1) (fun p hp => (run_quiet.1 p hp).2) run_quiet.2 (by decide)) run_quiet.1

omit [Host] [End] in
/-- A thread's own bytes. -/
theorem tls_at [Host] (hT : ThreadFacts C) {i : Nat} (hi : i < 2) {q : BitVec 64} (h : TlsByte (scW C) i q) :
    (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) := by
  rcases h with h | h
  · have h : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes q := h
    rw [cell_eq hT] at h
    exact local_block hT hi scratch_mem h
  · obtain ⟨l, hl, -, h⟩ := word_local h
    exact local_block hT hi hl h

theorem mL_mem : (mL G C).dmem = dT G C esL := by
  unfold mL
  dsimp only

/-- **The runtime is at `sL`.** -/
theorem rtAt_l0 (hF : HostFacts G C) : RtAt rtL sL (dT G C esL) := by
  obtain ⟨⟨h, hi⟩, hla, hg⟩ := rtAt hF data_l0
  refine ⟨⟨_, h, hi⟩, ⟨fun b hb i hib => ?_, List.pairwise_append.mpr ⟨live_apart, hla.2.1, fun b hb b' hb' => ?_⟩,
    fun b hb => ?_⟩, ⟨hg.1, fun b hb => ?_, hg.2.2⟩⟩
  · rcases List.mem_append.mp hb with hb | hb
    · have h1 := live_places b hb
      have h2 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := b.1) hib)
      exact fun ho => by
        have := own_at ho
        omega
    · exact hla.1 b hb i hib
  · have h1 := live_places b hb
    have h2 := (hla.2.2 b' hb').2.1
    have h3 := (hla.2.2 b' hb').2.2.2.2.1
    have h4 := live_at hb' (q := b'.1 + BitVec.ofNat 64 (b'.2 - 1)) (ProverAsm.Runtime.inRange_add (by omega))
    unfold NoWrap at h2
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := b'.2 - 1) (by omega), Nat.mod_eq_of_lt (by omega)] at h4
    unfold Apart
    omega
  · rcases List.mem_append.mp hb with hb | hb
    · have h1 := live_places b hb
      refine ⟨fun i hi => dT_some data_l0 ?_, by unfold NoWrap; omega, fun h => ?_, by omega, h1.2.2, by omega⟩
      · have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := b.1) hi)
        omega
      · rw [h] at h1
        exact absurd h1.1 (by decide)
    · exact hla.2.2 b hb
  · rcases List.mem_append.mp hb with hb | hb
    · have h1 := live_places b hb
      refine got_free hF fun q hq => ?_
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      omega
    · exact hg.2.1 b hb

theorem rtPre_l0 (hF : HostFacts G C) (hS : S ≤ 65528) : RtPre rtL (S + 8) sL (mL G C) := by
  obtain ⟨h1, -, -, h4, -, h6⟩ := (stack_l0 (G := G) (C := C) hS).rtPre hF data_l0 mL_mem
  rw [RtPre, mL_mem] at *
  exact ⟨h1, (rtAt_l0 hF).1, (rtAt_l0 hF).2.1, h4, (rtAt_l0 hF).2.2, h6⟩

theorem pool_l0 (hF : HostFacts G C) (hT : ThreadFacts C) : PoolReady sL 2 pE wE cellW (scW C) (dT G C esL) := by
  have hp := pool_readyT hF hT data_l0
  refine ProverAsm.Runtime.PoolReady.of_agree_lines hp ⟨rfl, rfl⟩ (rtAt_l0 hF).2.1 (fun i hi q hq => ?_) (fun _ _ _ => rfl)
    (fun _ _ h => absurd h (Nat.lt_irrefl 0)) (fun b hb _ => List.mem_append_right _ hb) (fun _ _ h => .inl h)
    (fun b hb => ?_) fun _ _ => rfl
  · have h : TlsByte (scW C) i q := .inr hq
    exact dT_some data_l0 (by
      have := tls_at hT hi h
      omega)
  · rcases List.mem_append.mp hb with hb | hb
    · refine .inr fun i hi q hq h => ?_
      have h1 := live_places b hb
      have h2 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp h
      have := tls_at hT hi hq
      omega
    · exact .inl hb

/-! ## The `ProverData` -/

theorem ntt_l0 : NttAt (dT G C esL) (off pkL 72) evL tbL 17 :=
  ⟨⟨⟨153, uL 12 (by decide), uL 13 (by decide), by rw [evals_l0]; exact uL 14 (by decide), by rw [evals_l0], by decide, by decide,
      by decide⟩, by unfold NoWrap; rw [evals_l0]; decide, eL 2 (by decide)⟩,
    ⟨17, uL 15 (by decide), uL 16 (by decide), uL 17 (by decide), Nat.le_refl _, by decide, by decide, by decide⟩,
    by unfold NoWrap; rw [ProverAsm.Contract.Commit.length_nttTables]; decide, eL 3 (by decide)⟩

theorem data_at_l0 : ProverDataAt (dT G C esL) pkL ⟨evL, tbL, nodesL⟩ 22 1 msgW := by
  have hcw : CodewordAt (dT G C esL) pkL 17 1 8 (laneMsg msgW 1 8 65536) msgW :=
    ⟨uL 6 (by decide), uL 7 (by decide), uL 8 (by decide), 3, 14, uL 9 (by decide), uL 10 (by decide), by decide, by decide,
      .inr (.inr ⟨uL 5 (by decide), 1, uL 11 (by decide), fun _ => rfl⟩)⟩
  have htree : CutTreeAt (dT G C esL) (off pkL 120) nodesL 17 (cutOf 17) wordL := by
    unfold CutTreeAt
    rw [nodes_eq]
    exact ⟨⟨16383, uL 18 (by decide), uL 19 (by decide), by rw [nodes_l0]; exact uL 20 (by decide), by rw [nodes_l0],
      by decide, by decide, by decide⟩, ⟨by unfold NoWrap; rw [nodes_l0]; decide, eL 1 (by decide)⟩, uL 21 (by decide),
      uL 22 (by decide)⟩
  unfold ProverDataAt
  rw [msg_l0]
  exact ⟨hcw, ntt_l0, htree, uL 23 (by decide)⟩

/-- Position `i` of the group. -/
theorem group_l0 {i : Nat} (hi : i < 16) : UsizeAt (dT G C esL) (off grpL (8 * i)) i := by
  have hw : ∀ i < 16, wsL[24 + i]? = some (off grpL (8 * i), i) := by decide
  obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.mp (hw i hi)
  have := uL (G := G) (C := C) _ h
  rwa [e] at this

/-! ## The bytes that the dispatches only read -/

/-- A byte of the image that is of no static of the pool is off all that the call and its dispatches write. -/
theorem image_l0 (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65528) {l : Label} (hl : ∀ s ∈ busyStatics, s.1 ≠ l)
    {q : BitVec 64} (h : Win l q) : ((dT G C esL).get? q).isSome ∧ ¬sL.own q ∧ GotApart q 1 ∧ ¬scratchRet (mL G C) (S + 8) q ∧
      ¬InRegions ((scW C).regions 2) q ∧ ¬InRange (off rL 256) 24 q ∧
      ¬(DispatchReads pE wE 2 cellW (dT G C esL) q ∨ WorkerMem sL wE 2 tbE (dT G C esL) q) := by
  have hq := win_low hF h
  have hb : ¬ Busy q := busy_win hl h hq.2
  refine ⟨dT_some data_l0 (by omega), fun ho => ?_, got_byte hF (by omega), fun h => ?_, fun h => hb (scratch_busy hT h),
    fun h => ?_, fun h => hb (busy_at hF hT data_l0 h)⟩
  · have := own_at (show sT.own q from ho)
    omega
  · have := (stack_l0 hS).inside h
    omega
  · have := rgN (A := 0x20100100) (n := 24) h (by decide)
    omega

omit [End] in
theorem ro_l0 (hF : HostFacts G C) {q : BitVec 64}
    (h : InRegions (tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel] ++
      vtableRegions (dispatchVtables rowsVtables)) q) : ∃ l, (∀ s ∈ busyStatics, s.1 ≠ l) ∧ Win l q := by
  obtain ⟨r, hr, h⟩ := h
  rcases List.mem_append.mp hr with hr | hr
  · simp only [ProverAsm.Statement.tlsIndexRegions, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, index_quiet _ List.mem_cons_self, win_of0 hF (tls_label inTask_index) (n := 16) (by decide) h⟩
    · exact ⟨_, index_quiet _ (List.mem_cons_of_mem _ List.mem_cons_self),
        win_of0 hF (tls_label ProverAsm.Contract.Prove.EntryImage.scratch_mem) (n := 16) (by decide) h⟩
  · simp only [ProverAsm.Statement.vtableRegions, ProverAsm.Statement.dispatchVtables, List.map_map, List.mem_map] at hr
    obtain ⟨v, hv, rfl⟩ := hr
    exact ⟨v.1, rows_quiet v hv, win_of0 hF (slot_label (rows_slot v hv)) (n := 48) (by decide) h⟩

theorem it_l0 (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65528) : ((dT G C esL).get? itT).isSome ∧ ¬sL.own itT ∧
    GotApart itT 1 ∧ ¬scratchRet (mL G C) (S + 8) itT ∧ ¬InRegions ((scW C).regions 2) itT ∧ ¬InRange (off rL 256) 24 itT ∧
      ¬(DispatchReads pE wE 2 cellW (dT G C esL) itT ∨ WorkerMem sL wE 2 tbE (dT G C esL) itT) := by
  have hi := it_at hT
  refine ⟨dT_some data_l0 (by omega), fun ho => ?_, got_byte hF (by omega), fun h => ?_, it_scratch hT, fun h => ?_,
    it_used hF hT data_l0⟩
  · have := own_at (show sT.own itT from ho)
    omega
  · have := (stack_l0 hS).inside h
    omega
  · have := rgN (A := 0x20100100) (n := 24) h (by decide)
    omega

omit [End] in
/-- `IN_TASK` is none of the words that a worker's start only reads. -/
theorem it_ro_l0 (hF : HostFacts G C) (hT : ThreadFacts C) : ¬ ThreadRo itT := fun h => by
  have h1 := ro_low hF (.inl ⟨Nat.le_refl 2, h⟩)
  have h2 := it_at hT
  omega

/-- What the dispatches inside `rows` ask. -/
theorem inline_l0 (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65528) :
    InlineDispatchPre (S + 8) sL 2 pE wE (scW C) rowsVtables (mL G C) := by
  have hD := data_l0
  unfold InlineDispatchPre
  rw [mL_mem]
  refine ⟨?_, fun q h => (stack_l0 hS).scratch hF hT h, (index_at hF hD inTask_index).1, (index_at hF hD inTask_index).2.2, ?_⟩
  · refine rodata_safe hD fun r hr q hq => ?_
    have : InRegions (tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel] ++
        vtableRegions (dispatchVtables rowsVtables)) q := by
      rcases List.mem_append.mp hr with hr | hr
      · exact ⟨r, List.mem_append_right _ hr, hq⟩
      · obtain rfl := List.mem_singleton.mp hr
        exact ⟨_, List.mem_append_left _ List.mem_cons_self, hq⟩
    obtain ⟨l, -, hl⟩ := ro_l0 hF this
    have := win_low hF hl
    omega
  · exact ProverAsm.Witness.TranscriptTier.wordAt1 (b := 0) fun i hi => by
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      rw [show (scW C).tbs 0 + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 0 = itT from BitVec.add_zero _]
      exact it_clear hF hT hD

/-- **All that `SelectedRowsAtL0` asks of the state holds in one state**, with two threads and a codeword that is not kept. -/
theorem l0_handoff_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65528) :
    L0RowsHandoff rtL S sL 2 pE wE cellW (scW C) 22 1 ⟨evL, tbL, nodesL⟩ msgW msgW [0] msgL grpL (mL G C) := by
  have hD := data_l0
  have hs := stack_l0 (G := G) (C := C) hS
  have hR := regs_l0 hF
  have hlm := msg_l0
  have h2 : UsizeAt (dT G C esL) pkL 2 := uL 5 (by decide)
  have hbuf : CodewordBuf (dT G C esL) pkL = none := by
    unfold CodewordBuf
    rw [show wordOf (dT G C esL) pkL 8 = 2 from wordOfL 5 (by decide)]
    rfl
  have hts : tableRegions runLayersTables = (tabParts runLayersTables).map partOf := tab_parts _
  have low : ∀ r ∈ (tabParts runLayersTables).map partOf, ∀ q, InRange r.1 r.2 q → 4744 ≤ q.toNat ∧ q.toNat < 0x5000000 :=
    fun r hr q hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      have := win_low hF (win_of hF (run_quiet.1 p hp).1.1 (run_quiet.1 p hp).2 hq)
      omega
  have hq0 : ∀ q ∈ [0], q < 2 ^ 17 := by decide
  unfold L0RowsHandoff
  rw [hlm, positions_l0]
  dsimp only
  rw [show frameAt (mL G C) 1504 = pkL from rfl, mL_mem, hbuf]
  have hrs : [(frameAt (mL G C) 256, 24), (pkL, codewordBytes), (msgL, 8 * 65536), (grpL, 8 * (List.range 16).length)] ++
      (none : Option (BitVec 64 × Nat)).toList ++ nttRegions (frameAt (mL G C) 1576) evL tbL 17 = rsL := by
    unfold nttRegions
    rw [evals_l0]
    rfl
  rw [show 22 - 6 + 1 = 17 from rfl, hrs, hts]
  refine ⟨rfl, show (0x20100000#64).toNat % 16 = 0 by decide, rtPre_l0 hF hS, show 0x20100000 + 7768 ≤ 2 ^ 64 by decide,
    pool_l0 hF hT, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, hq0, data_at_l0,
    ⟨by rw [show planDeepStart 2 17 (rowWordsOf (65536 / 2 ^ (22 - 6))) 1 = 3 from plan_l0.1]; exact uL 9 (by decide),
      by rw [show planFit (2 ^ 17) (rowWordsOf (65536 / 2 ^ (22 - 6))) = 14 from plan_l0.2.1]; exact uL 10 (by decide),
      .inr (.inr ⟨h2, uL 11 (by decide), plan_l0.2.2⟩)⟩,
    ⟨fun _ => rfl, fun h => absurd h2 h⟩, uL 4 (by decide), uL 3 (by decide),
    ⟨⟨16, uL 0 (by decide), uL 1 (by decide), uL 2 (by decide), by decide, by decide, by decide, by decide⟩,
      show 0x20500000 + 8 * 16 ≤ 2 ^ 64 by decide, fun i hi => ?_⟩,
    fun _ => ⟨⟨by unfold NoWrap; rw [hlm]; decide, eL 0 (by decide)⟩, 524288, by decide, List.mem_append_left _ (by decide)⟩,
    ⟨16, uL 0 (by decide), List.mem_append_left _ (by decide)⟩, fun b hb => List.mem_append_left _ ?_,
    dT_mapped (A := 0x20100100) hD (by decide), hs.tables hF hD mL_mem fun t ht => transform_mem (run_mem ht),
    fun v hv => vtables_at (vs := rowsVtables) hF hD rows_slot hv, ?_,
    ProverAsm.Statement.Commit.X64.RegionsRo.of_regions (hR.regions hF hs), hR.free.scratch hF hT, hR.free.panic hF hT hs, ?_,
    inline_l0 hF hT hS,
    fun q hq => ?_, fun h => ?_, fun _ => it_ro_l0 hF hT, index_at hF hD inTask_index,
    index_at hF hD ProverAsm.Contract.Prove.EntryImage.scratch_mem, (loader_at (m := mL G C) hF hD mL_mem).scratch,
    dT_mapped (A := 0x201005E0) hD (by decide), by decide, by decide, fun b hb => ?_⟩
  · have h16 : i < 16 := by simpa using hi
    rw [List.getElem_range]
    exact group_l0 h16
  · unfold dataBlocks codewordBlock at hb
    rw [show wordOf (dT G C esL) pkL 8 = 2 from wordOfL 5 (by decide), ite_eq_left rfl,
      show wordOf (dT G C esL) (off pkL 72) 8 = 153 from wordOfL 12 (by decide),
      show wordOf (dT G C esL) (off pkL 96) 8 = 17 from wordOfL 15 (by decide),
      show wordOf (dT G C esL) (off pkL 120) 8 = 16383 from wordOfL 18 (by decide)] at hb
    revert b
    decide
  · refine rodata_safe hD fun r hr q hq => ?_
    rcases List.mem_append.mp hr with hr | hr
    · exact low r hr q hq
    · obtain rfl := List.mem_singleton.mp hr
      have := panic_at hF hq
      omega
  · exact (hR.free.shared hF hT hD mL_mem hs).of_none
  · rcases hq with rfl | hq
    · exact it_l0 hF hT hS
    · obtain ⟨l, h1, h2⟩ := ro_l0 hF hq
      exact image_l0 hF hT hS h1 h2
  · have hi : 0x30000000 ≤ itT.toNat ∧ itT.toNat < 0x30000098 := it_at hT
    obtain ⟨r, hr, hq⟩ := h
    have hq : InRange r.1 r.2 itT := hq
    rcases List.mem_append.mp hr with hr | hr
    · rcases hR.free r hr _ hq with h | ⟨l, -, h⟩
      · unfold Area at h
        omega
      · have := win_low hF h
        omega
    · obtain ⟨l, -, h⟩ := ro_l0 hF ⟨r, hr, hq⟩
      have := win_low hF h
      omega
  · have he : (rspOf (mL G C) - BitVec.ofNat 64 8).toNat = 0x200FFFF8 := show (0x20100000#64 - 8#64).toNat = _ by decide
    unfold Apart
    rw [he]
    rcases List.mem_append.mp hb with hb | hb
    · have := live_places b hb
      omega
    · have h2 := ((rtAt hF hD).2.1.2.2 b hb).2.1
      have h3 := ((rtAt hF hD).2.1.2.2 b hb).2.2.2.2.1
      have h4 := live_at hb (q := b.1 + BitVec.ofNat 64 (b.2 - 1)) (ProverAsm.Runtime.inRange_add (by omega))
      unfold NoWrap at h2
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := b.2 - 1) (by omega), Nat.mod_eq_of_lt (by omega)] at h4
      omega

end

end

#guard_axioms l0_handoff_two

end ProverAsm.Witness.TwoState
