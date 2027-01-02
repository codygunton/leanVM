import ProverX64V3Clmul.Shim.ProveJoin.Rows.Reduction
import ProverX64V3Clmul.KeccakGkr.Prove.Spec
import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueImage
import ProverX64V3Clmul.Mle.EvalPar.Named
import ProverX64V3Clmul.KeccakGkr.SlotWeights.Spec
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Transcript.X64Tier.Callees
import ProverAsm.Runtime.X64.RustAlloc
import ProverAsm.Runtime.X64.RustAllocZeroed
import ProverAsm.Whir.Open.Target.Span
import ProverAsm.Heavy

/-!
# What `Witness::prove` needs of its callees, from the program and the C library

`proveNeeds_of`: each contract of `ProveNeeds` but those of `prove_layer` and `open`, from the placed code, the library's contracts (`BusCalls`) and the row's entry (`KeccakCall`). Every stack is within `keccakNeed`.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Rows

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.X64 (proverDirs)
open ProverAsm.Statement.TranscriptTier (duplexStack)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverAsm.Contract.Bus.Rows Deployment.C2.Target
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Prove
open ProverX64V3Clmul.Mle.EvalPar (claimStack calleeStack closed_budget)
open ProverX64V3Clmul.Mle.FillTab (stackFor levelBytes)
open LeanVM.Parameters

section
variable [Host]

/-- A function of the prover, by its place in the lists. -/
theorem placed_in (h : ListPlaced) (a b : Nat) {dir : List (String × List Directive)} {l : String} {F : List Directive} (ha : proverDirs[a]? = some dir) (hb : dir[b]? = some (l, F)) : ∃ k, Placed F k :=
  h (l, F) (List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)

/-- **`eq_table` returns or an allocation was refused**, for fewer than `2 ^ 56` threads. -/
theorem eqTable_in {rt : Runtime} {S0 Sw off : Nat} {tb cell : BitVec 64} (hL : ListPlaced) (h : RuntimeContracts rt S0 Sw tb cell off) (hw : claimStack S0 ≤ Sw) {X : Mle.FillTab.Disp} (htb : X.tb = tb) (hcell : X.cell = cell)
    (hoff : X.off = off) (hT : FewThreads X.T) : Mle.EqTab.EqTableIn AllocAbort rt (calleeStack S0) X := fun S σ lines D r m hm ↦ by
  obtain ⟨-, -, -, -, h5, -, -, -, h9, -, h11, h12, -⟩ := contracts_up h.1 (Nat.le_refl S0)
  obtain ⟨_, p1⟩ := placed_in hL 3 24 rfl rfl
  obtain ⟨_, p2⟩ := placed_in hL 3 27 rfl rfl
  obtain ⟨_, p3⟩ := placed_in hL 3 26 rfl rfl
  obtain ⟨_, p4⟩ := placed_in hL 8 4 rfl rfl
  have hd := h.2.1 (claimStack S0) (closed_budget S0).2.2.1 hw
  refine (Mle.EvalPar.eqTable_named_libc p1 p2 p3 p4 h.1.1.1 h5 h9 h11 h12 hd htb hcell hoff S σ lines D r m hm).mono fun st ↦ Or.imp_right fun hs ↦ ?_
  cases hs.named hT with
  | lib mem at_ =>
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp mem
    exact .of_raw at_.1 at_.2
  | sub mem => exact absurd mem List.not_mem_nil
  | claim mem => exact absurd mem List.not_mem_nil
  | record mem => exact absurd mem List.not_mem_nil

omit [Host] in
private theorem scratch_ret {m : MachineData} {n : Nat} {q : BitVec 64} (h : scratch m n q) : scratchRet m n q := by
  unfold scratch InRange at h
  unfold scratchRet InRange
  omega

/-- **The drop of a disabled span** writes only its stack, so the library's state stays. -/
theorem spanDrop_at (hM : MorePlaced) {rt : Runtime} {N : Nat} (hN : 40 ≤ N) : SpanDropSpec rt N := fun σ m ⟨hp, hdf, hw, hnw, hap⟩ ↦ by
  obtain ⟨_, hk⟩ := hM (_, ProverX64V3Clmul.Runtime.EnteredSpanDrop.code) (List.mem_of_getElem? (i := 18) rfl)
  have h1 := hp.1.1
  have hx := (rspOf m).isLt
  have h2 := hp.1.2.1
  have sub : ∀ n ≤ N, (rspOf m - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - n := fun n hn ↦ by
    rw [toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e1 := sub N (Nat.le_refl N)
  have e2 := sub 40 hN
  have hsub : ∀ q, scratch m 40 q → scratch m N q := fun q hq ↦ by
    unfold scratch at hq ⊢
    rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq ⊢
    omega
  have hstk : ∀ i < 48, rspOf m - BitVec.ofNat 64 40 + BitVec.ofNat 64 i = rspOf m - BitVec.ofNat 64 N + BitVec.ofNat 64 (N - 40 + i) := fun i hi ↦ by
    refine BitVec.eq_of_toNat_eq ?_
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), e1, e2]
    omega
  refine (ProverAsm.Whir.Open.Target.span_spec hk m ⟨(⟨by omega, h2, fun i hi ↦ ?_⟩ : StackOk m 40), hw, hnw, (?_ : Apart (reg m .rdi) 8 (rspOf m - BitVec.ofNat 64 40) 48)⟩).mono fun st ⟨a, b, hs, hkept, hsv, hd⟩ ↦ ⟨a, b, ?_, hd.trans hdf⟩
  · show (m.dmem.get? (rspOf m - BitVec.ofNat 64 40 + BitVec.ofNat 64 i)).isSome
    rw [hstk i hi]
    exact hp.1.2.2 _ (by omega)
  · unfold Apart at hap ⊢
    omega
  · have f := Frame.of_same ⟨hp.2.1, hp.2.2.1, hp.2.2.2.2.1⟩ hkept hs (fun p h ho ↦ hp.2.2.2.1 p (scratch_ret (hsub p h)) ho) fun l hl i hi h ↦ hp.2.2.2.2.2 l hl i hi (scratch_ret (hsub _ h))
    exact ⟨⟨hsv, fun p _ ↦ hkept p⟩, f.2.1, f.2.2.1, fun p hq ↦ hs p fun h ↦ hq (.inr (.inl (hsub p h))), fun _ h ↦ .inl h, f.2.2.2.2.2⟩

variable {rt : Runtime} {S S0 Sw off steps : Nat} {tb cell : BitVec 64} {col : Array K} {c : Call}

/-- **The call with the stack of `eq_table`'s callees that the library gives.** Nothing but the bound `eqStack` speaks of it. -/
def atStack (c : Call) (S0 : Nat) : Call := { c with Sc := calleeStack S0 }

theorem KeccakCall.atStack (H : KeccakCall rt S tb cell off steps col c) (hS : keccakNeed S0 ≤ S) : KeccakCall rt S tb cell off steps col (atStack c S0) :=
  { H with
    pre := { H.pre with
      hSc := (closed_budget S0).2.2.2.2.2.1
      eqStack := by
        have h1 := H.pre.nLog59
        have h2 := H.sizes.2
        have h3 : S0 + 122880 ≤ S := hS
        have e : proveFrame = 2000 := rfl
        have a3 : calleeStack S0 = max S0 24 + 280 := rfl
        have h4 : SlotWeights.frameBytes + Mle.EqTab.frameSize + stackFor c.w.shape.nLog (calleeStack S0) ≤ c.S := by
          unfold stackFor SlotWeights.frameBytes Mle.EqTab.frameSize levelBytes
          omega
        exact h4 } }

/-- **The thread's block is the one that `__tls_get_addr` uses**: the offset word of the `tls_index` is `0`. -/
theorem KeccakCall.block (H : KeccakCall rt S tb cell off steps col c) : c.X.dtp = 0 ∧ c.X.tb = tb := by
  have h1 := H.pre.disp.tlsIdx.1
  have h2 := H.index inTaskTlsIndexLabel (by decide +kernel)
  have h0 : c.X.dtp = 0 := h1.2.symm.trans h2.2
  have h : c.X.tb + BitVec.ofNat 64 c.X.dtp + addrOf inTaskDtpoffLabel = tb + addrOf inTaskDtpoffLabel := H.inTask.1
  rw [h0] at h
  exact ⟨h0, by bv_omega⟩

/-- **What the run takes of the program and the library**, but for the contracts of `prove_layer` and `open` at their calls. -/
theorem proveNeeds_of {pl : LayerProver} (hB : BusCalls rt S0 Sw tb cell off) (hO : HoleOff rt) (hS : keccakNeed S0 ≤ S) (hb : rt.budget = S0) (H : KeccakCall rt S tb cell off steps col c) (hSc : c.Sc = calleeStack S0)
    (hlayer : LayerAt c pl) (hopen : OpenAt c pl) : ProveNeeds c pl := by
  have hL := hB.list
  have hC := hB.contracts
  have hw := hB.worker
  have he := H.pre
  obtain ⟨t1, t2, t3⟩ := H.thread
  obtain ⟨t4, t5⟩ := H.block
  have h3 : S0 + 122880 ≤ S := hS
  have h4 : c.S + 2000 = S := H.sizes.2
  have hS' : S0 + 120880 ≤ c.S := by omega
  obtain rfl : c.rt = rt := H.sizes.1
  have up : ∀ {n}, S0 ≤ n → _ := fun {n} h ↦ contracts_up hC.1 (S' := n) h
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, -, m11, m12, -⟩ := up (n := c.S) (by omega)
  have hcs : claimStack S0 = max S0 24 + 152 := rfl
  have hfl : 24 ≤ S0 ∨ S0 < 24 := by omega
  have hfit : Fit c := ⟨H.weights, H.ground, H.proof, H.few⟩
  have heq : Mle.EqTab.EqTableIn AllocAbort c.rt c.Sc c.X := by
    rw [hSc]; exact eqTable_in hL hC (by omega) t5 t2 t3 H.few
  have hdr : DrainSpecMachine c.rt (S0 + 68736) c.X.cell c.X.off := by rw [t2, t3]; exact hC.2.1 _ (by omega) hw
  have hsd : S0 + 68736 + drainFrame + 8 ≤ c.S := by show S0 + 68736 + 128 + 8 ≤ c.S; omega
  obtain ⟨_, q1⟩ := placed_in hL 12 9 rfl rfl
  obtain ⟨_, q2⟩ := placed_in hL 12 2 rfl rfl
  obtain ⟨_, q3⟩ := placed_in hL 4 42 rfl rfl
  obtain ⟨_, q4⟩ := placed_in hL 4 44 rfl rfl
  obtain ⟨_, q5⟩ := placed_in hL 3 26 rfl rfl
  obtain ⟨_, q6⟩ := placed_in hL 6 16 rfl rfl
  obtain ⟨_, q7⟩ := placed_in hL 11 28 rfl rfl
  obtain ⟨_, q8⟩ := placed_in hL 11 34 rfl rfl
  obtain ⟨_, q9⟩ := placed_in hL 10 48 rfl rfl
  obtain ⟨_, r1⟩ := placed_in hL 10 14 rfl rfl
  obtain ⟨kT, r2⟩ := placed_in hL 6 18 rfl rfl
  obtain ⟨kn, r3⟩ := placed_in hL 3 2 rfl rfl
  obtain ⟨k4, r4⟩ := placed_in hL 6 20 rfl rfl
  obtain ⟨k5, r5⟩ := placed_in hL 6 9 rfl rfl
  obtain ⟨_, f8⟩ := placed_in hL 6 7 rfl rfl
  obtain ⟨_, f16⟩ := placed_in hL 6 4 rfl rfl
  obtain ⟨_, f32⟩ := placed_in hL 6 5 rfl rfl
  obtain ⟨_, f64⟩ := placed_in hL 6 6 rfl rfl
  have hsmall := up (n := S0 + 120000) (by omega)
  refine {
    fit := hfit
    image := by have h := H.image; rw [← H.sizes.2] at h; exact h
    sampleVec := ProverAsm.Transcript.X64Tier.Callees.sampleVec_spec_of_runtime q1 q2 hC (by show S0 + 112 ≤ c.S; omega) (by show 48 + 120 + 128 + 112 ≤ c.S; omega)
    malloc := m5
    memcpy := m1
    free := m9
    rustAlloc := ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec q3 m5 hsmall.2.2.2.2.2.2.2.1 (by omega)
    rustAllocZeroed := ProverAsm.Runtime.X64.RustAllocZeroed.rust_alloc_zeroed_spec q4 m6 hsmall.2.2.2.2.2.2.2.1 hsmall.2.2.1 (by omega)
    fillDbl := fun r ↦ Mle.FillDbl.fill_eq_doubling_df q5 r
    eqTable := heq
    slotWeights := fun σ lines D pp wp m hm ↦ SlotWeights.sw_in q6 heq (up (n := c.S - SlotWeights.frameBytes) (by show S0 ≤ c.S - 128; omega)).2.2.2.2.1
      (by rw [show c.S - SlotWeights.frameBytes + SlotWeights.frameBytes = c.S from Nat.sub_add_cancel (by show 128 ≤ c.S; omega)]; exact m9)
      (fun _ _ _ st _ _ _ h ↦ .of_raw h.1 h.2) (fun h ↦ absurd (swFits_prove he H.weights) h) hm
    scans := ⟨m5, m7, growOne_named q7 q8 hsmall.2.2.2.2.1 hsmall.2.2.2.2.2.2.1 (by omega)⟩
    duplex := ProverAsm.Transcript.X64Tier.Duplex.duplex_spec q2
    reserve := ProverAsm.Runtime.X64.ReserveFs.reserve_grow_spec q9 r1 hsmall.2.2.2.2.1 hsmall.2.2.2.2.2.2.1 (by omega) True
    folds := ⟨⟨kT, kn, r2, r3, fun σ d h ↦ hO σ d h.1, ⟨S0 + 68736, hdr, ?_, hsd⟩, ⟨tb, ?_⟩⟩, m5, by rw [t5]; exact m11, m12⟩
    sums := ⟨⟨k4, r4⟩, fun N hN ↦ ?_, ⟨S0 + 68736, hdr.claims, ?_, hsd⟩, ⟨S0, S0 + 68736, (up (Nat.le_refl S0)).2.2.1, ?_, by omega⟩, m5, m3, m9, m1⟩
    value := ⟨⟨k5, r5⟩, ?_, ⟨S0 + 68736, hdr, by rw [hb]; omega, hsd⟩, m8, H.few⟩
    layer := hlayer
    «open» := hopen
    spanDrop := spanDrop_at hB.more (by omega) }
  · rw [hb]
    have e : BitFold.newFrame ≤ 60000 := by decide
    show 216 + (BitFold.newFrame + S0) ≤ _
    omega
  · subst hb
    exact ProverAsm.Contract.Prove.EntryImage.loneLib_of_contracts hC.1 hB.df.bcmp
  · simp only [FoldGroup.chunkCounts, List.mem_cons, List.not_mem_nil, or_false] at hN
    rcases hN with rfl | rfl | rfl | rfl
    · exact ⟨_, f8⟩
    · exact ⟨_, f16⟩
    · exact ⟨_, f32⟩
    · exact ⟨_, f64⟩
  · rw [hb]
    have e : StepSums.fsz StepSums.L2 + FoldGroup.frame 64 ≤ 60000 := by decide
    unfold StepSums.stackRoom
    omega
  · have e : StepSums.fsz StepSums.L2 + FoldGroup.frame 64 ≤ 60000 := by decide
    unfold StepSums.stackRoom
    omega
  · have hmem : ∀ q, InRange (addrOf workerIdTlsIndexLabel) 16 q → ProverAsm.Contract.Prove.EntryImage.FixedByte q := fun q hq ↦
      ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, (show workerIdTlsIndexLabel ∈ proveImageAll.tls by decide +kernel), rfl⟩)), hq⟩
    obtain ⟨⟨-, -, -, hscr, -, hcnw, -⟩, -⟩ := H.ready
    have hT0 : 0 < c.X.T := Nat.lt_of_le_of_lt (Nat.zero_le _) he.disp.pub.w0
    refine WorkerIdx.of_link H.link (by rw [t2]; exact hcnw) (fun q hq ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩) he.disp he.there t1 H.inTask.1 (fun q hq ↦ ?_) (H.index _ (by decide +kernel))
    · rw [he.disp.cellE] at h
      exact H.threads 0 hT0 q (.inr (.inl h)) (hmem q hq)
    · rw [t3] at h
      exact H.threads 0 hT0 q (.inl h) (hmem q hq)
    · obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := H.image.2 q (hmem q hq)
      rw [← H.sizes.2] at g3
      exact ⟨g1, g2, g3, fun h ↦ g4 ⟨_, List.mem_singleton_self _, h⟩, g5, g6, g7⟩

end

end ProverX64V3Clmul.Shim.ProveJoin.Rows

#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.Rows.proveNeeds_of
