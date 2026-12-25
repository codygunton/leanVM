module

public import ProverAsm.Commit.X64.Keep.Closed
public import ProverAsm.Commit.X64.Keep.SegZero
public import ProverAsm.Commit.X64.Keep.SinkPin

/-!
# The Merkle sink's segments at `commit_keeping`'s windows

`keepWin_env`: `SinkWin.Env`, what the sink's segments after the claim take beyond the window's layout, at the window
`keepWin`: the tables, the levels and the sizes from `CommitPre`, the builder's counters from the pins' entry, the
tree's shape, the permutation and the rows from the Merkle context, and the code and the callees' confined contracts
from the Merkle builder's placements (`MerklePlaced`), each callee's stack below `absorb`'s frame (`absorb_fits`).

`keepWin_env0`: `SinkWin.Env0`, what the first segment takes beyond that: the closure and `absorb` placed, the closure's
environment a table of the window, and the job's bytes mapped wherever memory represents the model (`keepWin_mapped`).

`keepRealizedIn_of_sink`: `KeepRealizedIn`, and with it `commit_keeping`'s contract (`keep_spec_of_sink`), from two
premises at every window (`AtKeepWins`), both the sink's side's: the first segment where the flags are not allocated yet
(`SinkWin.Seg0New`), and the calls' stacks off the bytes the flags may take (`SinkWin.StackOffArena`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Commit.TransformFacts
open ProverAsm.Model.Merkle LeanVM.Parameters

@[expose] public section

section
variable [Host] {rt : Runtime} {S Ss S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {σ : RtState} {d : MachineData} {a : BitVec 64} {w : Nat}

/-- **The window's blocks are among the tree's**: `2^b` windows of `2^(h - k - b)` blocks. -/
theorem keepWin_fit (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {lanes : Nat}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) (hcx : KeepCtx cx T lanes m0 msg) (hw0 : 0 < w)
    (hw : w ≤ 2 ^ pin.b) :
    2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1) + 2 ^ (cx.sh.h - cx.sh.b - pin.b) ≤ cx.G0 := by
  have hbb := (b_of_pin h hps).2
  rw [← hcx.hb, ← hcx.hh] at hbb
  have e : cx.G0 = 2 ^ (cx.sh.h - cx.sh.b - pin.b) * 2 ^ pin.b := by
    show 2 ^ (cx.sh.h - cx.sh.b) = _
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  rw [e, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hw0]
  exact Nat.mul_le_mul_left _ hw

/-- **The window's blocks are the model's** (`keepRows_blockRows`). -/
theorem keepWin_rows (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {lanes : Nat}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) (hcx : KeepCtx cx T lanes m0 msg)
    (hg : FlagsGap cx.G0 d.dmem a) (hw0 : 0 < w) (hw : w ≤ 2 ^ pin.b) :
    let W := keepWin rt Ss σ0 T sc lanes m0 msg pin cx a w
    ∀ i < W.wt, W.cx.rows (W.first0 + i) = rowsOf W.lh.rowBytes (W.blkR (W.row i)) := by
  intro W i hi
  have hG : W.first0 + i < cx.G0 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (keepWin_fit h hps hcx hw0 hw)
  have hrow : W.row i = (W.first0 + i) * 2 ^ cx.sh.b := by
    show W.aT.firstRow + i * 2 ^ cx.sh.b = _
    rw [show W.aT.firstRow = W.first0 * 2 ^ cx.sh.b from (keepWin_ok h hS hps hcx hg w).first, ← Nat.add_mul]
  have hβ : (W.first0 + i + 1) * 2 ^ keepLog T m0 ≤ 2 ^ codeLogOf m0 := by
    rw [← hcx.hb, ← hcx.hh, ← G0_mul cx]
    exact Nat.mul_le_mul_right _ hG
  rw [hrow]
  generalize W.first0 + i = β at hβ ⊢
  show cx.rows β = rowsOf (8 * rwOf m0) (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b
    (laneMsg msg (nLanesOf m0) (rwOf m0) (2 ^ (codeLogOf m0 - proveCommitLoc.rate m0))) (β * 2 ^ cx.sh.b))
  rw [hcx.hrows, hcx.hb]
  exact keepRows_blockRows h hβ

/-- **What the sink's segments need of the window** (`SinkWin.Env`), at `commit_keeping`'s windows and the tier's batch
width `4`: the `call_mut` slot's bytes the start's, the counters the pins', the sink's stack `Ss` holding `absorb`'s
with `S0` bytes for the runtime. -/
theorem keepWin_env (hM : MerklePlaced) (hSs : absorbStack S0 ≤ Ss)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σ d) (hcx : KeepCtx cx T 4 m0 msg)
    (hg : FlagsGap cx.G0 d.dmem a) (hw0 : 0 < w) (hw : w ≤ 2 ^ pin.b) :
    ∃ kq, (keepWin rt Ss σ0 T sc 4 m0 msg pin cx a w).Env (slotBytes m0.dmem) pin.ups kq S0 S0 S0 (completeStack S0)
      S0 := by
  obtain ⟨kq, hpq⟩ := hM.complete
  obtain ⟨-, fH, fM, fC⟩ := absorb_fits S0
  obtain ⟨hlen, hget⟩ := ups_of_pin hps
  exact ⟨kq,
    { tabs := fun _ ht ↦ List.mem_append_left _ ht
      slot := slotBytes_length _
      vtable := fun _ ↦ vtable_of_slotBytes h
      align := absorb_align h
      len := hlen
      uptr := hget
      nodes := nodes_lt (lanes := 4) h
      lh := hcx.hlh
      leaf := leafOk_builder0 (lanes := 4) h
      perm := hcx.hπ
      lanes := hcx.hl
      fit := keepWin_fit h hps hcx hw0 hw
      words := (log_rw_pos h).2
      words63 := by
        show 8 * (2 ^ cx.sh.b * rwOf m0) < 2 ^ 63
        rw [hcx.hb]; exact blockWords_lt h
      rows := keepWin_rows h hS hps hcx hg hw0 hw
      placed := hpq
      leafSpec := leafHashIn_placed hM
      leafStack := hSs
      hashSpec := hashManyIn_placed hM
      hashStack := fH.trans hSs
      memStack := fM.trans hSs
      climbStack := fC.trans hSs
      climbSpec := hashManyIn_placed hM
      climbFits := Nat.le_refl _ }⟩

/-- **The job's bytes are mapped** in every memory that represents a state of the model: the sink's invariant holds
there. -/
theorem keepWin_mapped (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {lanes : Nat}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) (hcx : KeepCtx cx T lanes m0 msg)
    (hg : FlagsGap cx.G0 d.dmem a) :
    let W := keepWin rt Ss σ0 T sc lanes m0 msg pin cx a w
    ∀ M s, W.Rep M s → ∀ q, W.J q → (M.get? q).isSome := by
  intro W M s hR q hq
  have hW : W.Ok := keepWin_ok h hS hps hcx hg w
  have hI := (sinkRep_merkle hW.layout hW.free
    (fun q hq ↦ hq.elim (hW.hdr q) fun hq ↦ hq.elim hW.builder (hW.read q)) (fun _ ↦ mem_merkleHeap) W.heap_hdr hR).1
  rcases (show keepJ m0 lanes pin q from hq) with hq | hq
  · exact (hI.1 q hq).2.2.2
  · obtain ⟨i, hi, rfl⟩ := hdr_of_hdrW' hq
    exact MerkleInv.mapped_hdr hI i hi

/-- **What the sink's first segment needs of the window** (`SinkWin.Env0`), at `commit_keeping`'s windows. -/
theorem keepWin_env0 {k : Nat} (hK : KeepPlaced k)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {lanes : Nat}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) (hcx : KeepCtx cx T lanes m0 msg)
    (hg : FlagsGap cx.G0 d.dmem a) : (keepWin rt Ss σ0 T sc lanes m0 msg pin cx a w).Env0 := by
  obtain ⟨kc, hpc⟩ := hK.sink
  obtain ⟨ka, hpa⟩ := hK.merkle.absorb
  exact
    { closure := ⟨kc, hpc, hpc.label (j := 0) rfl⟩
      absorb := ⟨ka, hpa, hpa.label (j := 0) rfl⟩
      entry := rfl
      envTab := ⟨(envTab m0).2, envTab_length m0, List.mem_append_right _ (List.mem_singleton_self _)⟩
      mapped := keepWin_mapped h hS hps hcx hg }

end

/-! ## The realization, from what is open of the sink -/

section
variable [Host] {rt : Runtime} {S0 S Sr Ss : Nat} {cell tb : BitVec 64} {off k : Nat}

/-- **`P` holds of every window** of `commit_keeping`'s sink: at every start, pins' entry, Merkle context and gap of the
hole for the flags, the tier's batch width `4`. -/
def AtKeepWins (rt : Runtime) (S Ss : Nat) (cell : BitVec 64) (P : SinkWin → Prop) : Prop :=
  ∀ σ0 T pool wp sc msg m0, CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0 →
    ∀ pin σ d, PinStart rt σ0 T pool wp cell 4 sc m0 pin σ d → ∀ cx, KeepCtx cx T 4 m0 msg →
      ∀ a, FlagsGap cx.G0 d.dmem a → (∀ i < cx.G0, InHole (a + BitVec.ofNat 64 i)) → ∀ w, 0 < w → w ≤ 2 ^ pin.b →
        P (keepWin rt Ss σ0 T sc 4 m0 msg pin cx a w)

/-- **The Merkle sink's code realizes its claims' steps on each window** (`KeepRealizedIn`), given the code placed and
the stack for `absorb`, from the sink's two open premises: `hnew`, the first segment where the flags are not allocated,
and `hoff`, the calls' stacks off the flags' bytes. `hoff` does not follow from what a call is given today (see
`SinkWin.StackOffArena`); it stands for a premise that the sink's `start` clause lacks. -/
theorem keepRealizedIn_of_sink (hK : KeepPlaced k) (hSs : absorbStack S0 ≤ Ss) (hS : 8 ≤ S)
    (hnew : AtKeepWins rt S Ss cell fun W ↦ W.Seg0New Host.exe W.Case)
    (hoff : AtKeepWins rt S Ss cell SinkWin.StackOffArena) : KeepRealizedIn rt S Ss 4 cell :=
  keepRealizedIn_of_segs hS fun σ0 T pool wp sc msg m0 h pin σ d hps cx hcx a hg hh w hw0 hw ↦ by
    have hW := keepWin_ok (Ss := Ss) h hS hps hcx hg w
    obtain ⟨_, hE⟩ := keepWin_env hK.merkle hSs h hS hps hcx hg hw0 hw
    exact ⟨_, hE.segs hW,
      hW.seg0_of_new hE (keepWin_env0 hK h hS hps hcx hg)
        (hnew σ0 T pool wp sc msg m0 h pin σ d hps cx hcx a hg hh w hw0 hw),
      hoff σ0 T pool wp sc msg m0 h pin σ d hps cx hcx a hg hh w hw0 hw⟩

/-- **`commit_keeping`'s contract** (`keep_spec_closed`) from its placements, the runtime's contracts, `transform`'s
contract at its entry facts, the stacks one inside the other, and the sink's two open premises. -/
theorem keep_spec_of_sink (hK : KeepPlaced k) {Sw : Nat} (hC : RuntimeContracts rt S0 Sw tb cell off)
    {jt : Label × List UInt8} (hjp : 0 < jt.2.length)
    (htr : TransformSpecAt (TransformEntry Host.exe rt Sr Ss cell jt) rt Sr Ss cell tb off)
    (hSs : absorbStack S0 ≤ Ss) (hfit : TransformFits Sr Ss) (hSr : Sr + 8 ≤ S)
    (hnew : AtKeepWins rt S Ss cell fun W ↦ W.Seg0New Host.exe W.Case)
    (hoff : AtKeepWins rt S Ss cell SinkWin.StackOffArena) :
    CommitSpecAt (CommitEntry proveCommitLoc jt cell S) rt S cell tb off (Host.addrOf (k + 3267))
      (Host.addrOf (k + 3673)) proveCommitLoc :=
  keep_spec_closed hK hC hjp htr hSs hfit hSr (keepRealizedIn_of_sink hK hSs (by omega) hnew hoff)

end

end

#guard_axioms keepWin_env
#guard_axioms keepWin_env0
#guard_axioms keepRealizedIn_of_sink
#guard_axioms keep_spec_of_sink

end ProverAsm.Commit.X64.Keep
