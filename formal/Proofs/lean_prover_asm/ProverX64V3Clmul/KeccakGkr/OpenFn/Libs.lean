module

public import ProverX64V3Clmul.KeccakGkr.Rows.Stack
public import ProverX64V3Clmul.KeccakGkr.OpenFn.OpenStart
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Slices.Run
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.NextRound
public import ProverX64V3Clmul.KeccakGkr.OpenFn.SlotRound
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Libs
public import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldSpec
public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Spec
public import ProverX64V3Clmul.KeccakGkr.StepSums.Claim
import ProverX64V3Clmul.KeccakGkr.Layer.Bind.Callees
import ProverAsm.Runtime.X64.RustAlloc
import ProverAsm.Runtime.X64.FinishGrowKg
import ProverAsm.Runtime.X64.GrowOneKg
import ProverAsm.Contract.Prove.RunLibs
import ProverX64V3Clmul.Runtime.AllocAbortOf
import ProverAsm.Heavy

/-!
# What `open` needs of its callees, from the program and the C library (x86-64)

- `OpenCtx`: the premises at one call of `open`: the placed code, the contracts of the C library (`BusCalls`), a library whose states have no data in the hole (`HoleOff`), the stack `openStack`, the entry;
- `OpenLibs`: what the parts of `open` take of their callees, of the linked file and of the dispatches, in one record;
- `OpenCtx.libs`: the second from the first. No part has a premise of its own;
- `OpenLibs.steps`: the premises of the rounds over the step (`StepsCtx`).
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (addScalarStack DuplexSpec)
open ProverAsm.Contract.Bus.Rows (BusCalls)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll FixedByte)
open ProverAsm.Runtime.X64.GrowOneCopies (f192GrowOneSym)
open ProverAsm.Runtime.X64.GrowOneKg (growOneSym)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.EvalPar (claimStack calleeStack closed_budget)
open ProverX64V3Clmul.Mle.FillTab (stackFor levelBytes)
open ProverX64V3Clmul.KeccakGkr.Rows (openStack)
open ProverX64V3Clmul.KeccakGkr.SlotFold (FoldSpec)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip (placed_in holeKept_of)

set_option Elab.async false

@[expose] public section

/-- **The premises at one call of `open`**, placed at `k`, of a program whose library has `S0` bytes of stack. -/
structure OpenCtx [Host] (S0 Sw : Nat) (tb cell : BitVec 64) (off k : Nat) (c : OCall) : Prop where
  calls : BusCalls c.rt S0 Sw tb cell off
  hole : HoleOff c.rt
  placed : Placed openCode k
  stack : openStack S0 ≤ c.N
  budget : c.rt.budget = S0
  thread : c.X.tbs 0 = tb ∧ c.X.cell = cell ∧ c.X.off = off
  entry : OEntry c

/-- The stack of a claim of a job of `open`: that of the step sums, the largest. -/
def claimRoom (S0 : Nat) : Nat := 7536 + S0

/-- The vtables of the jobs that `open` publishes: the folds, the step sums, the first rows, a fold of the rows, the slices. -/
def openVts : List Label := [foldK.vt, sumK.vt, firstK.vt, nextK.vt, ".Lanon.1c3fde9392cb6b7d548c96c127253740.10"]

/-- **What `open` takes of its callees, of the linked file and of the dispatches**, its library with `S0` bytes of stack. -/
structure OpenLibs [Host] (S0 k : Nat) (c : OCall) : Prop where
  code : Placed openCode k
  budget : c.rt.budget = S0
  lib : Lib c S0
  rustAlloc : RustAllocSpec c.rt (S0 + 16)
  eqTable : EqTableAbort c.rt (calleeStack S0) c.X
  start : ∃ kf kn kg ks k3, StartLib k c (S0 + 96) (frameSize + stackFor 1 (calleeStack S0)) (calleeStack S0) (claimRoom S0) S0 kf kn kg ks k3
  slices : SlicesCtx k S0 (calleeStack S0) S0 (claimRoom S0) (S0 + 16) c
  addScalar : AddScalarAt c.rt (S0 + 80)
  duplex : DuplexSpec
  growPoint : GrowOneAbortFor f192GrowOneSym 24 8 c.rt (S0 + 96)
  fold : ∀ σ T cp tab ch, FoldSpec c.rt (S0 + 96) σ T cp tab ch
  site : SiteLib c (claimRoom S0)
  threads : 128 * c.X.T < 2 ^ 63
  idx : WordAt c.m0.dmem (addrOf workerIdTlsIndexLabel + 8#64) 8 0
  vts : ∀ l ∈ openVts, NoWrap (addrOf l) (vtableCall + 8)
  rows : ∃ k1, Placed OpenRowsAndSumsClosure1.code k1
  first : ∃ k2, Placed OpenRowsAndSumsClosure12.code k2
  /-- Each callee's stack is below the frame. -/
  fits : ∀ {n}, n ≤ 7000 + S0 → Fits c n
  eqFits : frameSize + stackFor c.P (calleeStack S0) ≤ 7000 + S0

end

public section

variable [Host] {S0 Sw off k : Nat} {tb cell : BitVec 64} {c : OCall}

omit [Host] in
/-- **No byte that the program only reads is one that the pool or its threads use.** -/
theorem OEntry.imgFree [Kraken.Labels] (he : OEntry c) : ImgFree c := fun q hq hu ↦ by
  have hX := he.disp
  have hth := he.there
  have hfile := he.facts.threads
  have hW : ¬c.X.W c.lines c.m0.dmem q := (he.image.2 q hq).2.2.2.2.2.2
  obtain ⟨r, hr, hin⟩ := hq
  have hpos : 0 < c.X.T := by
    obtain ⟨_, _, -, -, -, -, h1⟩ := he.facts.ready.1.1
    exact h1
  have hc : ¬InRange c.X.cell 8 q := fun hx ↦ hfile 0 hpos q (.inr (.inl (hX.cellE ▸ hx))) ⟨r, hr, hin⟩
  have hst : ∀ (l : Label) (n m : Nat), (l, m) ∈ proveImageAll.statics → n ≤ m → ¬InRange (addrOf l) n q :=
    fun l n m hm hn hx ↦ he.link.off r hr (addrOf l, m) (List.mem_map.mpr ⟨(l, m), hm, rfl⟩) q hin (Nat.lt_of_lt_of_le hx hn)
  rcases hu with h | ((h | h | h) | h | h) | ⟨i, hi, h⟩ | ⟨i, hi, ⟨hT, h1, h2, h3⟩ | h⟩ | ⟨hT, h⟩
  · exact hW h
  · exact hst topologyLabel _ 24 (by decide +kernel) (by decide) h
  · exact hst poolLabel _ 16 (by decide +kernel) (by decide) h
  · exact hst globalPanicCountLabel _ 8 (by decide +kernel) (by decide) h
  · exact hW (.inr (.inl h))
  · exact hc h
  · exact hfile i hi q (.inl h) ⟨r, hr, hin⟩
  · have hr := ((hth hT).ready.1.2.2.2.2.2.2.1 hT).2.2.2 i h1 hi
    rw [hr.2.2.1 h2] at h3
    exact hW (.inl ⟨hT, .inr (.inl (.inl ⟨i, h1, hi, .inl (by rw [← hX.thr]; exact h3)⟩))⟩)
  · rcases Nat.eq_zero_or_pos i with rfl | h1
    · exact hc (by rw [hX.cellE]; exact h)
    · exact hW (.inl ⟨by omega, .inr (.inr ⟨i, h1, hi, h⟩)⟩)
  · exact hW (.inl ⟨hT, .inr (.inl h)⟩)

omit [Host] in
/-- **The threads are fewer than `2 ^ 63 / 128`**, as the workers' array is in a live block. -/
theorem OEntry.few [Kraken.Labels] (he : OEntry c) : 640 * c.X.T < 2 ^ 63 :=
  ProveLayer.Round.threads_room he.facts.ready.1.2.2.2.2.2.2.1 fun b hb ↦ (he.rt.2.2.1.2.2 b hb).2.2.2.1

omit [Host] in
/-- **The vtables of the jobs do not wrap around**: the linked image has each whole. -/
theorem OEntry.vts [Kraken.Labels] (he : OEntry c) : ∀ l ∈ openVts, NoWrap (addrOf l) (vtableCall + 8) := fun l hl ↦ by
  have hr : (l, 48) ∈ proveImageAll.reads := (by decide +kernel : ∀ l ∈ openVts, (l, 48) ∈ proveImageAll.reads) l hl
  exact he.link.noWrap (addrOf l, 48) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hr, rfl⟩))))))

omit [Host] in
/-- **`__tls_get_addr` uses the thread's block**: the offset of `IN_TASK`'s index is `0`. -/
theorem OEntry.block [Kraken.Labels] (he : OEntry c) : c.X.tb = c.X.tbs 0 := by
  have h1 := he.disp.tlsIdx.1
  have h2 := he.facts.index inTaskTlsIndexLabel (by decide +kernel)
  have h0 : c.X.dtp = 0 := h1.2.symm.trans h2.2
  have h3 : c.X.tb + BitVec.ofNat 64 c.X.dtp + addrOf inTaskDtpoffLabel = c.X.tbs 0 + addrOf inTaskDtpoffLabel := he.facts.inTask
  rw [h0, show BitVec.ofNat 64 0 = (0#64) from rfl, BitVec.add_zero] at h3
  rw [← BitVec.add_sub_cancel c.X.tb (addrOf inTaskDtpoffLabel), h3, BitVec.add_sub_cancel]

/-- **What `open` needs of its callees**, from the premises at the call. -/
theorem OpenCtx.libs (C : OpenCtx S0 Sw tb cell off k c) : OpenLibs S0 k c := by
  have hL := C.calls.list
  have hC := C.calls.contracts
  have hw := C.calls.worker
  have hb := C.budget
  have he := C.entry
  obtain ⟨t1, t2, t3⟩ := C.thread
  have hT := he.few
  have hS' : 8552 + S0 ≤ c.N := C.stack
  have fits : ∀ {n}, n ≤ 7000 + S0 → Fits c n := fun {n} hn ↦ by
    show n + 888 ≤ c.N
    omega
  have e6 : calleeStack S0 = max S0 24 + 280 := rfl
  have e7 : claimStack S0 = max S0 24 + 152 := rfl
  have e8 : frameSize = 64 := rfl
  have heqS : ∀ n ≤ 59, frameSize + stackFor n (calleeStack S0) ≤ 7000 + S0 := fun n hn ↦ by
    unfold stackFor
    have e' : levelBytes = 240 := rfl
    have : n / 10 + 1 ≤ 6 := by omega
    have := Nat.mul_le_mul_left levelBytes this
    omega
  have hnv := he.nv_lt
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8, h9, -, h11, h12, -⟩ := contracts_up hC.1 (Nat.le_refl S0)
  have u := contracts_up hC.1 (show S0 ≤ S0 + 16 by omega)
  obtain ⟨_, q1⟩ := placed_in hL 4 42 rfl rfl
  obtain ⟨_, q2⟩ := placed_in hL 12 2 rfl rfl
  obtain ⟨_, q3⟩ := placed_in hL 6 16 rfl rfl
  obtain ⟨_, q4⟩ := placed_in hL 11 28 rfl rfl
  obtain ⟨_, q5⟩ := placed_in hL 11 34 rfl rfl
  obtain ⟨_, q6⟩ := placed_in hL 3 14 rfl rfl
  obtain ⟨kg, q7⟩ := placed_in hL 11 32 rfl rfl
  obtain ⟨_, q8⟩ := placed_in hL 6 53 rfl rfl
  obtain ⟨_, q9⟩ := placed_in hL 6 0 rfl rfl
  obtain ⟨_, r1⟩ := placed_in hL 11 3 rfl rfl
  obtain ⟨kf, r2⟩ := placed_in hL 6 17 rfl rfl
  obtain ⟨kn, r3⟩ := placed_in hL 3 2 rfl rfl
  obtain ⟨ks, r4⟩ := placed_in hL 6 51 rfl rfl
  obtain ⟨_, r5⟩ := placed_in hL 6 19 rfl rfl
  obtain ⟨_, r6⟩ := placed_in hL 6 12 rfl rfl
  obtain ⟨_, r7⟩ := placed_in hL 6 13 rfl rfl
  obtain ⟨_, f8⟩ := placed_in hL 6 7 rfl rfl
  obtain ⟨_, f16⟩ := placed_in hL 6 4 rfl rfl
  obtain ⟨_, f32⟩ := placed_in hL 6 5 rfl rfl
  obtain ⟨_, f64⟩ := placed_in hL 6 6 rfl rfl
  have heq : EqTableAbort c.rt (calleeStack S0) c.X := ProveLayer.ToSkip.eqTable_at hL hC (by omega) (he.block.trans t1) t2 t3 (by omega)
  have hdS : claimRoom S0 + drainFrame + 8 ≤ c.dc.S := he.fits (show claimRoom S0 + 128 + 888 ≤ c.N by unfold claimRoom; omega)
  have site : SiteLib c (claimRoom S0) := {
    free := he.imgFree
    cellNw := he.facts.ready.1.2.2.2.2.2.1
    hole := fun σ m hm ↦ C.hole σ m hm.1
    budget := by unfold claimRoom; omega
    stack := hdS
    drain := by
      rw [t2, t3]
      exact hC.2.1 _ (by unfold claimRoom; omega) (by unfold claimRoom; omega)
    lone := by
      rw [t1]
      subst hb
      exact ProverAsm.Contract.Prove.EntryImage.loneLib_of_contracts hC.1 C.calls.df.bcmp }
  have rustAlloc : RustAllocSpec c.rt (S0 + 16) := ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec q1 u.2.2.2.2.1 h8 (Nat.le_refl _)
  have duplex : DuplexSpec := ProverAsm.Transcript.X64Tier.Duplex.duplex_spec q2
  have groups : StepSums.FoldsPlaced := fun N hN ↦ by
    simp only [FoldGroup.chunkCounts, List.mem_cons, List.not_mem_nil, or_false] at hN
    rcases hN with rfl | rfl | rfl | rfl
    · exact ⟨_, f8⟩
    · exact ⟨_, f16⟩
    · exact ⟨_, f32⟩
    · exact ⟨_, f64⟩
  exact {
    code := C.placed
    budget := hb
    lib := ⟨fits (by omega), h5, h6, h8, h9, h3, h1⟩
    rustAlloc := rustAlloc
    eqTable := heq
    start := by
      obtain ⟨v1, -, v3, -, v5, v6, v7, v8, v9, -, v11, -, -⟩ := contracts_up hC.1 (show S0 ≤ S0 + 96 by omega)
      exact ⟨kf, kn, kg, ks, _, {
        code := C.placed
        lib := ⟨fits (by omega), v5, v6, v8, v9, v3, v1⟩
        realloc := v7
        grow := fun _ _ _ ⟨hm, hf⟩ ↦ (ProverAsm.Runtime.X64.GrowOneKg.grow_one_run q4 (ProverAsm.Runtime.X64.FinishGrowKg.fg_spec q5 h5 h7 (S := S0 + 48) (Nat.le_refl _)) (by omega) hm).mono
          fun _ h ↦ h.imp_right fun h ↦ .of_stop (h.2 hf).alloc
        rustAlloc := ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec q1 v5 h8 (by omega)
        tls := by rw [he.block, t1]; exact v11
        plt := h12
        duplex := duplex
        weights := fun σ lines D sh cl pp wp first count hfit m hm ↦ (SlotWeights.sw_in q3 heq (contracts_up hC.1 (by unfold stackFor; omega)).2.2.2.2.1 (contracts_up hC.1 (by unfold stackFor; omega)).2.2.2.2.2.2.2.2.1
          (fun _ _ _ st _ _ _ h ↦ .of_raw h.1 h.2) (fun h ↦ absurd hfit h) hm).mono fun st ↦ Or.imp_left fun ⟨a, b, h⟩ ↦ ⟨a, b, h, by
            obtain ⟨_, _, σ', _, hF, -⟩ := h
            exact holeKept_of C.hole hF.2.1⟩
        room := ⟨by omega, Nat.le_refl _, fits (by
          have e1 : stackFor 1 (calleeStack S0) = 240 * 1 + (max S0 24 + 280) := rfl
          have e3 : SlotWeights.frameBytes = 128 := rfl
          omega)⟩
        site := site
        jobs := ⟨r2, r3, q7, r4⟩
        sums := r5
        groups := groups
        claims := ⟨by
          have e : BitFold.newStack S0 = BitFold.newFrame + S0 := rfl
          have e' : 216 + BitFold.newFrame ≤ 7536 := by decide
          unfold claimRoom
          omega, Nat.le_of_eq hb, by
          have e : StepSums.fsz StepSums.L1 + FoldGroup.frame 64 ≤ 7536 := by decide +kernel
          rw [hb]
          unfold StepSums.stackRoom claimRoom
          omega⟩
        vts := ⟨he.vts _ (by decide), he.vts _ (by decide)⟩ }⟩
    slices := {
      code := C.placed
      jobs := ⟨[kf, kn, kg, ks], .cons r2 (.cons r3 (.cons q7 (.cons r4 .nil)))⟩
      lib := {
        lib := ⟨fits (by omega), h5, h6, h8, h9, h3, h1⟩
        eq := heq
        eqS := by omega
        eqF := fits (heqS _ (by omega))
        eqF8 := fits (heqS _ (by decide))
        fold := bitFold_abort r3 h5 h3 h1
        foldF := fits (by
          have e : BitFold.newStack S0 = BitFold.newFrame + S0 := rfl
          have e' : BitFold.newFrame ≤ 7000 := by decide
          omega) }
      alloc := rustAlloc
      allocRoom := fits (by omega)
      site := site
      siteRoom := by unfold claimRoom; omega
      file := ⟨he.imgFree, he.facts.index _ (by decide +kernel), he.vts _ (by decide)⟩
      threads := by omega }
    addScalar := ProveLayer.ToSkip.addScalar_at hL hC C.hole
    duplex := duplex
    growPoint := Layer.Bind.f192_grow_abort q6 q7 h5 h7 (Nat.le_refl _)
    fold := fun σ T cp tab ch ↦ SlotFold.Fold.fold_spec q8 q9 r1 q5 h5 h7 (Nat.le_refl _)
    site := site
    threads := by omega
    idx := he.facts.index _ (by decide +kernel)
    vts := he.vts
    rows := ⟨_, r6⟩
    first := ⟨_, r7⟩
    fits := fits
    eqFits := heqS _ (by have : c.P + 4 = c.nv := rfl; omega) }

/-- **The premises of the rounds over the step.** -/
theorem OpenLibs.steps (L : OpenLibs S0 k c) : ∃ k1 k2, StepsCtx k k1 k2 S0 (claimRoom S0) (S0 + 80) c := by
  obtain ⟨k1, h1⟩ := L.rows
  obtain ⟨k2, h2⟩ := L.first
  have hb := L.budget
  exact ⟨k1, k2, {
    code := L.code
    fold := h1
    first := h2
    lib := L.lib
    site := L.site
    foldRoom := by rw [hb]; have e : RowsSums.C1.fsz ≤ 7536 := by decide
                   unfold claimRoom; omega
    firstRoom := by rw [hb]; have e : RowsSums.C12.fsz ≤ 7536 := by decide
                    unfold claimRoom; omega
    file := ⟨L.site.free, L.idx, L.vts _ (by decide), L.vts _ (by decide)⟩
    threads := L.threads
    add := L.addScalar
    addRoom := L.fits (by unfold addScalarStack ProverAsm.Statement.TranscriptTier.duplexStack; omega)
    duplex := L.duplex }⟩

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.OpenCtx.libs
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.OpenLibs.steps
