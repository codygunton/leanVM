import ProverX64V3Clmul.Runtime.Witness.Joint.States.LayerTwoJob
import ProverX64V3Clmul.Runtime.Witness.Joint.States.BusCalls
import ProverX64V3Clmul.Runtime.Witness.Joint.FillTwo
import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Libs
import ProverAsm.Witness.ColdLibFacts
import ProverAsm.Heavy

/-!
# The premises of `layer_to_skip` hold together, with two threads

`layer_skip_two`: on the model host `ColdLib.host2` with its one model library `holeLib` (`BusCalls.lean`), all premises of `ProveLayer.ToSkip.layer_to_skip` hold at one call of `prove_layer`, for each layer, with a ready pool of two
threads and the stack `layerStack`. So its three groups of callees (`ProductLib`, `SkipLib`, `PhaseLib`) hold there too: `layer_to_skip` makes them from these premises.

The call is that of `LayerTwo.lean`. `row_addOwn` gives it to a library that also owns bytes that are not mapped. The state is built: no run is shown to reach it. Nothing uses where the library's code is.
-/

namespace ProverAsm.Witness.LayerTwo

open NativeRustcX64 hiding rcAddr
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Runtime.LibcWitness (wrt)
open ProverAsm.Runtime.LibcWitness.Two (End tbE)
open ProverAsm.Witness.TwoState ProverAsm.Witness.WarmProve ProverAsm.Witness.EntryProve ProverAsm.Witness.KeccakValues ProverAsm.Witness.ImageWindows
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Witness.PlaceCells (startOf)
open ProverAsm.Witness.Place.All (cellsAt)
open ProverAsm.Statement.TranscriptTier (rcAddr rcSize psSize)
open ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip (LinkedAt)

/-- The call `a` whose library also owns the bytes `U`. -/
def rowArgs (a : Rows.LayerArgs) (U : BitVec 64 → Prop) : ProveLayer.Row.LayerArgs :=
  ⟨a.steps, a.col, a.fresh, a.σ.addOwn U, a.X, a.lines, a.Rd, a.claim, a.pb, a.wb, a.table, a.pads, a.sponge, a.proof, a.openings, a.heap⟩

/-- **The entry for a library that also owns bytes `U` that are not mapped.** -/
theorem row_addOwn [Kraken.Labels] {rt : Runtime} {S off n : Nat} {tb cell : BitVec 64} {a : Rows.LayerArgs} {m : MachineData} {U : BitVec 64 → Prop} (h : Rows.LayerEntry rt S tb cell off a n m) (hU : NoneOf U m.dmem) :
    ProveLayer.Row.LayerEntry (rt.unmapped U) S tb cell off (rowArgs a U) n m := by
  obtain ⟨⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, D, t15, t16⟩, w, rd, p4, p5, p6, p7, p8⟩ := h.pre
  have off' : ∀ {q : BitVec 64}, (m.dmem.get? q).isSome → ¬a.σ.own q → ¬(a.σ.addOwn U).own q := fun hm ho h' ↦ h'.elim ho (hU.absurd hm)
  have ready : Commit.X64.PoolReady (a.σ.addOwn U) a.X.T a.X.p a.X.wp a.X.cell a.sc m.dmem :=
    ProverAsm.Runtime.PoolReady.of_agree_lines h.ready ⟨rfl, rfl⟩ (t1.2.2.1.addOwn hU) (fun i hi q hq ↦ ((D.tls i hi).2.2.2.2.2.1 q hq).1) (fun _ _ _ ↦ rfl) (fun _ _ _ h ↦ h) (fun _ hb _ ↦ hb)
      (fun q _ h ↦ h.imp_right fun h ↦ by rw [hU q h]; rfl) (fun _ hb ↦ .inl hb) fun _ _ ↦ rfl
  have hrc : ∀ q, InRange rcAddr rcSize q → (m.dmem.get? q).isSome := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.KeccakGkr.Prove.eq_add_of_inRange hq
    have hl : ProverAsm.Statement.Keccak.rcBytes.length = rcSize := ProverAsm.Commit.X64.Keep.rcBytes_length
    rw [t5 i (by omega)]
    rfl
  have hps : ∀ q, InRange (reg m .rsi) psSize q → (m.dmem.get? q).isSome := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.KeccakGkr.Prove.eq_add_of_inRange hq
    exact ProverAsm.Transcript.X64Tier.SampleVec.ps_mapped t4 i hi
  have hrs := t6
  refine {
    pre := ⟨⟨rtPre_unmapped t1 hU, t2, t3, t4, t5, t6, t7, fun p hp ↦ ?_, t9, t10, t11, fun p hp ↦ ⟨(t12 p hp).1, off' (hp.elim (hrc p) (hps p)) (t12 p hp).2⟩, t13, ?_, t15, fun hT ↦ ?_⟩, w, fun p hp ↦ ?_, p4, p5, p6, p7, p8⟩
    image := ⟨h.image.1, fun q hq ↦ ?_⟩
    link := h.link
    step := h.step
    column := h.column
    point := h.point
    weights := h.weights
    reads := h.reads
    proof := h.proof
    ground := h.ground
    scratch := h.scratch
    ready := ready
    inTask := h.inTask
    thread := h.thread
    dtpoff := h.dtpoff
    atexit := h.atexit }
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := t8 p hp
    refine ⟨a1, a2, a3, a4, off' ?_ a5, a6⟩
    obtain ⟨r, hr, hq⟩ := hp
    obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.KeccakGkr.Prove.eq_add_of_inRange hq
    exact (hrs r hr).2 i hi
  · exact D.of_agree (fun _ _ ↦ rfl) (fun q hq ↦ off' (D.mapped q hq) (D.own q hq).1) (fun i hi ↦ (D.tls i hi).2.1) ⟨rfl, rfl⟩ (fun i hi q hq ↦ have hx := (D.tls i hi).2.2.2.2.2.1 q hq; ⟨hx.1, off' hx.1 hx.2.1⟩) fun _ hb ↦ .inl hb
  · have ht := t16 hT
    exact ⟨ht.itE, ready, ht.start, ht.itRo, ht.cellRo, ht.constRo⟩
  · obtain ⟨a1, a2⟩ := rd p hp
    exact ⟨off' (h.reads.1 p hp) a1, a2⟩
  · obtain ⟨a1, a2, a3⟩ := h.image.2 q hq
    exact ⟨a1, off' a1 a2, a3⟩

section
variable [Kraken.Labels] [End] {G C : Label → Nat}

/-- **The entry and what the linked file has there**, for a library that owns the hole. -/
theorem layer_linked_two {S B : Nat} (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x100000) {inputs : Array KeccakState} (h1 : 1 ≤ inputs.size) (h2 : inputs.size ≤ 512) {col : Array K}
    (hcol : ProverAsm.Model.KeccakGkr.Witness.WrittenBy 5 inputs col) {n : Nat} (hn : n < keccakDepth) {cl : KeccakClaim} (hp : cl.point.length = 6) (hw : cl.weights.length = 1600) (hmu : cl.mu.length = 16) :
    ∃ (a : ProveLayer.Row.LayerArgs) (m : MachineData), a.X.T = 2 ∧ ProveLayer.Row.LayerEntry ((wrt B).unmapped InHole) S tbP cellW (C scratchDtpoffLabel) a n m ∧ LinkedAt (C scratchDtpoffLabel) a m := by
  obtain ⟨a, m, e1, -, -, -, h, ⟨e2, e3⟩, ⟨_, g⟩, hd⟩ := layer_entry_good (B := B) hF hT hS h1 h2 hcol hn hp hw hmu
  refine ⟨rowArgs a InHole, m, e1, row_addOwn h fun q hq ↦ g.none' q (Nat.le_trans (by decide) hq.1), ⟨fun l hl ↦ ?_, fun i hi q h' ⟨r, hr, hq⟩ ↦ ?_, fun l hl ↦ ?_⟩⟩
  · have hw := (index_at hF data_mle hl).2.2
    have e := part_at hF (tls_label hl) (o := 8) (n := 8) (by decide)
    refine hw.of_agree fun i hi ↦ hd _ ?_
    have h2 : (addrOf l + 8#64).toNat = idxAddr proveLabels l + 8 := e.1
    have := e.2
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h2]
    omega
  · have hi : i < a.X.T := hi
    rw [e1] at hi
    have h' : TlsByte ⟨a.X.tbs, C scratchDtpoffLabel, a.lines⟩ i q := h'
    rw [e2] at h'
    have h3 := (fixed_off hF hr hq).1
    have key : ∀ x ∈ warmLocals, InRange (tbE i + addrOf x.1) x.2 q → False := fun x hx h ↦ by
      have := local_block hT hi hx h
      omega
    rcases h' with h | h | ⟨-, x, hx, h⟩
    · have h : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes q := h
      rw [cell_eq hT] at h
      exact key _ scratch_mem h
    · exact key _ worker_mem h
    · exact key x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) h
  · have hl' : l ∈ proveLabels := (by decide +kernel : ∀ l ∈ ProveLayer.ToSkip.layerVts, l ∈ proveLabels) l hl
    have h := part_at hF hl' (o := 0) (n := 48) (by decide)
    have e : (addrOf l).toNat = idxAddr proveLabels l + 0 := (congrArg BitVec.toNat (BitVec.add_zero _)).symm.trans h.1
    have := h.2
    show _ + 48 ≤ _
    omega

end

/-! ## On the host -/

open ProverAsm.Witness.ColdLib

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **All premises of `layer_to_skip` hold together**, with two threads, for each layer: the placed code of the prover, the contracts of the library, no data in the hole, the stack, the entry and what the linked file has there. -/
theorem layer_skip_two : ∃ (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off k S : Nat), ProveLayer.Row.BusCalls rt S0 Sw tb cell off ∧ HoleOff rt ∧ Placed ProveLayer.Row.layerCode k ∧ ProveLayer.Row.layerStack S0 ≤ S ∧
    rt.budget = S0 ∧ ∀ n < keccakDepth, ∃ (a : ProveLayer.Row.LayerArgs) (m : MachineData), a.X.T = 2 ∧ ProveLayer.Row.LayerEntry rt S tb cell off a n m ∧ LinkedAt off a m := by
  obtain ⟨_⟩ := end_exists
  have hB := States.busCalls_two (startOf cellsAt scratchDtpoffLabel)
  obtain ⟨k, hk⟩ := ProveLayer.ToSkip.placed_in hB.list 6 34 rfl rfl
  obtain ⟨col, -, hcol⟩ := column_exists 5 #[(default : KeccakState)]
  obtain ⟨cl, hp, hw, hmu⟩ := claim_exists
  refine ⟨_, _, _, _, _, _, k, ProveLayer.Row.layerStack States.holeLib.budget, ⟨hB.list, hB.more, hB.contracts, hB.df, Nat.le_trans (by omega) hB.worker⟩, States.holeOff_lib, hk, Nat.le_refl _, rfl, fun n hn ↦ ?_⟩
  obtain ⟨a, m, h1, h2, h3⟩ := layer_linked_two (B := States.libBudget) (S := ProveLayer.Row.layerStack States.holeLib.budget) hostFacts2 ColdFill.threads2 (by decide) (inputs := #[default]) (Nat.le_refl 1) (by decide) hcol hn hp hw hmu
  rw [show cellW = tbP + addrOf workerIdDtpoffLabel from by rw [tb_eq]; rfl] at h2
  exact ⟨a, m, h1, h2, h3⟩

#guard_axioms layer_skip_two

end ProverAsm.Witness.LayerTwo
