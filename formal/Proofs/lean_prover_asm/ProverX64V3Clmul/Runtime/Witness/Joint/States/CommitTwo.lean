import ProverX64V3Clmul.Runtime.Witness.Joint.States.BodyState
import ProverAsm.Heavy

/-!
# `prove_execution` at the end of the commitment, with two threads

**`commit_returned_two`**: all clauses of `CommitReturned` (`Shim/ProveJoin/BusInputs/Start.lean`) hold together at one state, with a ready pool of two threads whose second worker is there.

- The process is that of `BodyState.lean`, with the heap blocks `ownC` and the bytes of `CommitBytes.lean`.
- The input is that of `SmallInput.lean`, a run of one step. The witness, its commitment, the out-of-domain claim and the transcript are the specification's.
- The library is `holeLib`, which is code on the host `host2`, with the prover's functions placed.

**What it does not show**: that a run of the prover comes to this state. The state is built.
-/

namespace ProverAsm.Witness.CommitTwo

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Layout
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.BodyState ProverAsm.Witness.BusTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.EntryProve
open ProverAsm.Witness.Commit (Ent w LayOk)
open ProverAsm.Witness.LaterCall (σL)
open ProverAsm.Witness.ColdFill ProverAsm.Witness.Grown
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.WriterStart (image_where ownK)
open ProverAsm.Witness.LayoutHeap (toB)
open ProverX64V3Clmul.Runtime.Witness.Joint (Granted blocksAt)
open ProverX64V3Clmul.Shim.ProveJoin.Rows ProverX64V3Clmul.Shim.ProveJoin.BusInputs
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

/-- The bytes that are written after the entry. -/
def restC (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) : List Ent := trE sp 248 aProof 248 ++ fixE W z ps q

/-! ## The blocks -/

theorem own_pos {b : BitVec 64 × Nat} (hb : b ∈ ownC) : 0 < b.2 := by
  rcases List.mem_append.1 hb with h | h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    exact chain_at.2.2 c.2.1 (List.mem_map_of_mem (f := fun b : ProverAsm.Witness.LayoutHeap.Blk ↦ b.2.1) hc)
  · exact (show ∀ b ∈ regsR, 0 < b.2 by decide +kernel) b h
/-- The blocks that the opening takes. -/
def takP : List (BitVec 64 × Nat) := [(aProof, 248), (aEv, 528), (aTb, 67584), (aNodes, 131040), (aCw, 917504), (aQ, 409600), (aZ, 384)]

theorem filter_own : (ownC.filter fun c ↦ c.1 = aQ ∨ c.1 = aZ) = [(aQ, 409600), (aZ, 384)] := by
  unfold ownC
  rw [List.filter_append, List.filter_eq_nil_iff.2 fun r hr ↦ ?_]
  · decide +kernel
  · have h := toB_at hr
    have h1 : aQ.toNat = 0x1010e2e0 := rfl
    have h2 : aZ.toNat = 0x10282d20 := rfl
    have h0 := own_pos (List.mem_append_left _ hr)
    simp only [decide_eq_true_eq]
    rintro (e | e) <;> rw [e] at h <;> omega

theorem cols_ok : colsB.Nodup ∧ takP.Nodup ∧ (∀ c ∈ colsB, c ∈ regsR ∧ 0x1010e2d0 ≤ c.1.toNat ∧ c ∉ takP) ∧ ∀ c ∈ takP, c ∈ regsR ∧ 0x1010e2d0 ≤ c.1.toNat := by decide +kernel

section
variable {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K}

/-- **The commitment**, in each memory with the bytes, where its blocks are held. -/
theorem commitment_at {own : List (BitVec 64 × Nat)} {dx : DataMem} {M : MachineData} (H : InMem d W z ps q) (V : Vals W z ps sp q) (hp : Mapped d (fA 2192) 240) (hM : M.dmem = d) (t : ∀ b ∈ takP, b ∈ own) :
    CommitmentKept own 2 sInput W z (mxC dx) aQ q ⟨aEv, aTb, aNodes⟩ aZ M := by
  obtain ⟨hm, hl⟩ := mu_of V.honest
  unfold CommitmentKept
  rw [xf_eq, xf_eq, hm, hl, hM]
  refine ⟨hm ▸ V.cut, stack_at H V, .inr ⟨(aQ, 409600), t _ (by simp [takP]), rfl, by rw [V.len]⟩, committed_at H V hp,
    .inr ⟨(aZ, 384), t _ (by simp [takP]), rfl, by rw [V.point]⟩, fun b hb ↦ ?_, backing_at H V, V.len⟩
  rw [data_blocks H] at hb
  refine t b ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> simp [takP]

/-- The transcript's arguments. -/
abbrev psC (ps : ProverState) (sp : Sponge) : ProverAsm.Statement.Bus.X64.PsArgs := ⟨sp, ps.proof, [], ⟨⟨248, aProof⟩, ⟨0, 8⟩, []⟩⟩

theorem taken_at {own : List (BitVec 64 × Nat)} {dx : DataMem} {M : MachineData} (H : InMem d W z ps q) (hM : M.dmem = d) (hf : (own.filter fun c ↦ c.1 = aQ ∨ c.1 = aZ) = [(aQ, 409600), (aZ, 384)]) :
    takenLater own (psC ps sp).heap ⟨aEv, aTb, aNodes⟩ aQ aZ (mxC dx) M = takP := by
  unfold takenLater
  rw [xf_eq, hM, data_blocks H, hf]
  rfl

/-- The blocks of the `Layout`, as its drop frees them. -/
abbrev layC (d : DataMem) : List (BitVec 64 × Nat) := ProverAsm.Contract.Bus.LayoutDrop.layoutBlocks L1 d (fA 1896)

theorem lay_mem_at (H : InMem d W z ps q) {b : BitVec 64 × Nat} (h : b ∈ layC d) : b ∈ ownC ∧ b.1.toNat < 0x1010e2d0 := by
  have h := (lay_perm H).subset h
  have h1 := toB_at h
  have h2 := own_pos (List.mem_append_left regsR h)
  exact ⟨List.mem_append_left _ h, by omega⟩

end

/-! ## The state of the process -/

section
variable [Host] [End] {G C : Label → Nat} {σ : RtState} {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K}

omit [Host] [End] in
/-- A byte written after the entry is of the frame or of a held block. -/
theorem rest_at {e : Ent} (he : e ∈ restC W z ps sp q) :
    (0x3FE490 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x3FF008) ∨ (e.1, e.2.1) ∈ ownC := by
  have h : (e.1, e.2.1) ∈ (trR ++ (fw.map (fun p ↦ (fA p.1, 8)) ++ [(fA 1896, 208), (fA 2392, 24)])) ++ ownC := by
    have := List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he
    unfold restC trE fixE heapE at this
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil] at this
    rw [List.append_assoc, List.append_assoc]
    exact this
  refine (List.mem_append.1 h).imp (fun h ↦ ?_) id
  exact (show ∀ r ∈ trR ++ (fw.map (fun p ↦ (fA p.1, 8)) ++ [(fA 1896, 208), (fA 2392, 24)]), 0x3FE490 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x3FF008 by decide +kernel) _ h

omit [Host] [End] in
/-- **The blocks and the bytes of the cut.** -/
theorem parts (V : Vals W z ps sp q) : Parts W sizesC ownC (restC W z ps sp q) where
  honest := V.honest
  args := argsC V
  blocks b := by rw [show blocksAt 0x10100750 sizesC = ownC from own_eq]
  lay := own_lay
  at' r hr := by have := own_at hr; omega
  pos r hr := own_pos hr
  rest e he := (rest_at he).imp (fun h ↦ by omega) id
  saved o ho := by
    have h : ∀ o ∈ [2888, 2896, 2904, 2912, 2920, 2928], (o, 0) ∈ fw := by decide +kernel
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨_, h o ho, rfl⟩))

/-- The memory at the cut. -/
abbrev dmC (d : DataMem) (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) : DataMem := dmB d W (restC W z ps sp q)

/-- The body at the cut. -/
abbrev mdC (d : DataMem) : MachineData := mB { rsp := 0x3FE490 } d

/-- **What the process is**, on the values `V`. -/
structure Now (G C : Label → Nat) (σ : RtState) (d : DataMem) (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) : Prop where
  vals : Vals W z ps sp q
  proc : Proc G C σ d W sizesC ownC (restC W z ps sp q)

variable (P : Now G C σ d W z ps sp q)
include P

theorem Now.inMem : InMem (dmC d W z ps sp q) W z ps q := fun _ he ↦ P.proc.now.holds ((List.mem_append.1 he).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_right _ h))

theorem Now.inTr : InTr (dmC d W z ps sp q) sp 248 aProof 248 := fun _ he ↦ P.proc.now.holds (List.mem_append_right _ (List.mem_append_left _ he))

theorem Now.kept : ExecKept ProverAsm.Witness.States.holeLib sC (held σL) none 2 pE wE tbP cellW (C scratchDtpoffLabel) (scW C) [] [] (mxC (dxC G C W)) (held σ) 2 pE wE (scW C) ownC 0 (mdC (dmC d W z ps sp q)) :=
  P.proc.kept (by unfold fA; rfl)

/-! ## The commitment -/

theorem Now.commitment : CommitmentKept ownC 2 sInput W z (mxC (dxC G C W)) aQ q ⟨aEv, aTb, aNodes⟩ aZ (mdC (dmC d W z ps sp q)) :=
  commitment_at P.inMem P.vals (P.proc.mapped (by decide +kernel)) rfl fun b hb ↦ List.mem_append_right _ (cols_ok.2.2.2 b hb).1

theorem Now.taken : takenLater ownC (psC ps sp).heap ⟨aEv, aTb, aNodes⟩ aQ aZ (mxC (dxC G C W)) (mdC (dmC d W z ps sp q)) = takP := taken_at P.inMem rfl filter_own

theorem Now.lay_mem {b : BitVec 64 × Nat} (h : b ∈ layC (dmC d W z ps sp q)) : b ∈ ownC ∧ b.1.toNat < 0x1010e2d0 := lay_mem_at P.inMem h

/-! ## The state -/

/-- **All clauses of `CommitReturned` hold at the state.** -/
theorem Now.returned (cd : Nat) : CommitReturned cd sInput ProverAsm.Witness.States.holeLib sC (held σL) none 2 pE wE tbP cellW (C scratchDtpoffLabel) (scW C) [] [] (mxC (dxC G C W)) W z ps (held σ) 2 pE wE (scW C) ownC
    (psC ps sp) aQ q ⟨aEv, aTb, aNodes⟩ aZ colsB (layC (dmC d W z ps sp q)) L1 0x100000 0x101000 ⟨mdC (dmC d W z ps sp q), Host.addrOf (cd + commitEnd)⟩ := by
  have H := P.inMem
  have V := P.vals
  have hl := (rows_of V.honest)
  have t : ∀ b ∈ takP, b ∈ ownC := fun b hb ↦ List.mem_append_right _ (cols_ok.2.2.2 b hb).1
  have hk : W.rows.getD opKeccak 0 = 0 := by rw [hl]; rfl
  obtain ⟨l1, l2, l3, -⟩ := layoutMem V.honest
  exact {
    pc := rfl
    start := V.start
    kept := P.kept
    transcript := by
      refine ⟨V.holds, rfl, rfl, ?_, fun b hb ↦ ?_⟩
      · rw [xf_eq]
        exact ps_at H V P.inTr (P.proc.live.2 (.inl (t _ (by simp [takP])))) (P.proc.mapped (by decide)) (P.proc.now.file.table _ ProverAsm.Witness.TwoState.rc_table).1
      · obtain rfl := List.mem_singleton.1 (show b ∈ [(aProof, 248)] from hb)
        exact t _ (by simp [takP])
    commitment := P.commitment
    layoutAt := by rw [xf_eq]; exact ⟨layout_at H, l1, l2, l3, height1⟩
    sides := fun d' hd ↦ by
      rw [xf_eq] at hd
      obtain ⟨h1, h2, h3⟩ := sides_at H V.honest (fun b hb ↦ by have := toB_at hb; unfold NoWrap; omega) hd
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> rw [xf_eq]
      · exact h1
      · exact h2
      · exact h3
    columnsAt := by rw [xf_eq, xf_eq]; exact columns_at H V.honest
    virtual := fun s hs ↦ by rw [xf_eq]; exact virt_at H V.honest s hs
    program := by
      rw [xf_eq]
      obtain ⟨c1, c2, c3⟩ := code_at H V.honest
      refine ⟨by unfold NoWrap; decide, wordAt H (by decide +kernel), ProverAsm.Bus.X64.wordAt_of_usizeAt c1, ProverAsm.Bus.X64.wordAt_of_usizeAt c2, c3, by decide, by decide, fun p hp ↦ ?_⟩
      rw [V.honest.code_length] at hp
      have hn : 0x100000 ≤ p.toNat ∧ p.toNat < 0x102000 := by
        rcases hp with hp | hp
        · have := ProverAsm.Runtime.LibcWitness.rgN (A := 0x100000) (n := 152) hp (by decide); omega
        · have := ProverAsm.Runtime.LibcWitness.rgN (A := 0x101000) (n := 8 * 32) hp (by decide); omega
      obtain ⟨o, h2, h3, -⟩ := P.proc.ok (p := p) (.inl (by omega))
      exact ⟨⟨o.mapped, fun h ↦ by have := stk h; omega, o.own, o.regs, fun h ↦ by have := (P.proc.blk h).2; omega, fun h ↦ o.work (.inl (.inl h)), fun _ ↦ h3, h2⟩, o.got, fun ⟨r, hr, hx⟩ ↦ by
        have := image_where P.proc.hF (List.mem_append_left _ hr) hx
        omega, o.work⟩
    bound := by rw [xf_eq]; exact wordAt H (by decide +kernel)
    shape := by rw [xf_eq, xf_eq, xf_eq, hk]; exact ⟨wordAt H (by decide +kernel), wordAt H (by decide +kernel), wordAt H (by decide +kernel)⟩
    input := fun p hp ↦ by
      rw [xf_eq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact wordAt H (by decide +kernel)
    result := by rw [xf_eq]; exact wordAt H (v := 0x102000) (by decide +kernel)
    threads := by unfold FewThreads; decide
    held := by
      rw [P.taken]
      refine ⟨fun c hc ↦ ?_, List.nodup_append'.2 ⟨cols_ok.1, (lay_perm H).nodup_iff.2 (nodup_of layB_apart fun b hb ↦ own_pos (List.mem_append_left _ hb)), fun c hc hx ↦ ?_⟩, cols_ok.2.1, fun c hc hx ↦ ?_⟩
      · exact (List.mem_append.1 hc).elim (fun h ↦ List.mem_append_right _ (cols_ok.2.2.1 c h).1) fun h ↦ (P.lay_mem h).1
      · have := (cols_ok.2.2.1 c hc).2.1
        have := (P.lay_mem hx).2
        omega
      · rcases List.mem_append.1 hx with h | h
        · exact (cols_ok.2.2.1 c h).2.2 hc
        · have := (cols_ok.2.2.2 c hc).2
          have := (P.lay_mem h).2
          omega }

end

/-! ## On the host -/

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **There is such a process.** -/
theorem proc_exists [End] : ∃ σ d W z ps sp q, Now slotOf (startOf cellsAt) σ d W z ps sp q := by
  obtain ⟨W, z, ps, sp, q, V⟩ := vals_exist
  obtain ⟨σ, d, h⟩ := heap_exists hostFacts2 (argsC V)
  exact ⟨σ, d, W, z, ps, sp, q, V, hostFacts2, threads2, parts V, h⟩

/-- **`CommitReturned` can hold**: with the library `holeLib`, whose contracts hold, on a host with the prover's code, and with a ready pool of two threads whose second worker is there. -/
theorem commit_returned_two : ∃ cd S σ pool wp tb cell off sc mx W z ps σ' pool' wp' sc' own t q stack bufs zb columns layout L program bytes st, Placed execCode cd ∧
    CommitReturned cd sInput ProverAsm.Witness.States.holeLib S σ none 2 pool wp tb cell off sc [] [] mx W z ps σ' 2 pool' wp' sc' own t q stack bufs zb columns layout L program bytes st ∧
    PoolReady σ' 2 pool' wp' cell sc' st.data.dmem ∧ σ'.tls 1 ≠ 0 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨σ, d, W, z, ps, sp, q, P⟩ := proc_exists
  obtain ⟨cd, hc⟩ : ∃ cd, Placed execCode cd := execution2
  exact ⟨cd, _, _, _, _, _, _, _, _, _, W, z, ps, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, P.returned cd, P.proc.now.ready, P.proc.now.second⟩

#guard_axioms commit_returned_two

end ProverAsm.Witness.CommitTwo
