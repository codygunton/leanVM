module

public import ProverX64V3Clmul.Ntt.GatheredRun.LayersWide
public import ProverX64V3Clmul.Ntt.Fill.Spec
public import ProverX64V3Clmul.Ntt.Fill.Model
public import ProverX64V3Clmul.Mle.MleEval.Pre
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: its call of `Stage::fill`

`fill_call` proves `FillCall` for a placed `Stage::fill`, from `Fill.fill_in`: its record is in the pass, its message is
the job's, and the stage is in the worker's lines. The words that it writes are the group `GJob.msgG`.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Model.Ntt ProverX64V3Clmul.Ntt.Fill
open ProverAsm.Contract.Commit.TransformJobs (gpassWords)

set_option Elab.async false

public section

/-! ## Words -/

/-- A word of 8 bytes as the leaf's proof states it. -/
theorem kword {d : DataMem} {a v : BitVec 64} {n : Nat} (h : ProverAsm.Runtime.WordAt d a 8 n) (hv : n = v.toNat) :
    KeccakF.WordAt d a v := fun i hi => by
  subst hv
  have hi' : i < 8 := by simpa using hi
  rw [List.getElem_map, List.getElem_range, ProverAsm.Runtime.WordAt.byte h hi', Sym.byteOf, Nat.pow_mul]

/-- A part of a region is in the region. -/
theorem part_in {a q : BitVec 64} {o n k : Nat} (h : o + n ≤ k) (hq : InRange (a + BitVec.ofNat 64 o) n q) :
    InRange a k q := by
  have hlt : (q - (a + BitVec.ofNat 64 o)).toNat < n := hq
  rw [← BarFix.at_off (a + BitVec.ofNat 64 o) q, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ProverAsm.Runtime.inRange_ofLt (by omega)

/-- **The word that `Stage::fill` writes is the group's.** -/
theorem msgG_fill {y : GJob} (hok : y.gp.Ok) {x t : Nat} (hx : 8 * x + 8 ≤ y.gp.step) {r l : Nat} (hr : r < y.rows)
    (hl : l < 64) : fillWord (stageOf y.gp y.msgPtr y.len y.nLanes) (Fill.msgWord y.msg) (8 * x) t r l =
      (y.msgG x t r l).lane.toBitVec := by
  rw [fillWord_stageFill y.gp y.msg y.msgPtr y.len y.nLanes x t r hl]
  have hb : 8 * x + l / 8 + r * y.gp.step < y.gp.B := by
    have m : (r + 1) * y.gp.step ≤ y.rows * y.gp.step := Nat.mul_le_mul_right _ hr
    rw [Nat.add_mul, Nat.one_mul] at m
    have e : y.gp.B = y.rows * y.gp.step := y.gp.B_eq hok.layer_g
    omega
  show (laneWord y.msg y.nLanes y.gp.B y.gp.numNtts (8 * x + l / 8 % 8 + r * y.gp.step) (8 * t + l % 8)).lane.toBitVec =
    (laneWord y.msg y.nLanes y.gp.B y.gp.numNtts ((8 * x + l / 8 + r * y.gp.step) % y.gp.B)
      (8 * t + l % 8)).lane.toBitVec
  rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (show l / 8 < 8 by omega)]

/-! ## The call -/

namespace LoopCx

section
variable [Host] {X : LoopCx} {N : Nat} {m : MachineData}

/-- The callee's stack is the claim's, below the frame. -/
theorem Turn.leaf (T : X.Turn N) (H : X.In m.dmem) {S : Nat} (hS : S + 512 ≤ X.D.S) (hsp : rspOf m = fr X.m0 0) :
    StackOk m S ∧ (∀ q, InRange (stackBelow m S) (S + 8) q → scratchRet X.m0 X.D.S q) ∧
      ∀ q, InRange (stackBelow m S) S q → InRange (rspOf X.m0 - BitVec.ofNat 64 X.D.S) (X.D.S - 504) q := by
  obtain ⟨h0, hN⟩ := T.stack H
  have eb : (rspOf m).toNat + 512 = (rspOf X.m0).toNat := by
    rw [hsp]
    exact fr0_toNat h0 hN
  have h1 := h0.1
  have h2 := h0.2.1
  have hb : S ≤ (rspOf m).toNat := by omega
  have n1 : S + 8 ≤ S + 512 + 8 := by omega
  have n2 : S + 504 ≤ S + 512 := by omega
  have h3 : ∀ q, InRange (stackBelow m S) (S + 8) q → scratchRet X.m0 X.D.S q := fun q hq =>
    callee_in h0 eb hS (below_toNat hb) n1 hq
  exact ⟨⟨hb, by omega, fun j hj => (H.loop.foot _ (.inr (.inl (h3 _
    (ProverAsm.Runtime.inRange_ofLt hj))))).1⟩, h3, fun q hq =>
      callee_low h0 eb hS (below_toNat hb) n2 hq⟩

/-- The record of `Stage::fill` in the pass. -/
theorem Turn.record (_T : X.Turn N) (H : X.In m.dmem) : StageAt m.dmem (X.y.pass + 32#64)
    (stageOf X.y.gp X.y.msgPtr X.y.len X.y.nLanes) := by
  have hI := H.loop.inv
  have hu : ∀ w ∈ gpassWords X.y.gp X.y.src X.y.stream, w.2 < 2 ^ 64 := fun w hw => (hI.1.2.2.2.2.2.1 w hw).1
  have hg : ∀ (i o v : Nat), (gpassWords X.y.gp X.y.src X.y.stream)[i]? = some (o, v) → v < 2 ^ 64 :=
    fun i o v hi => hu (o, v) (List.mem_of_getElem? hi)
  have at' : ∀ (i o v : Nat) (a : BitVec 64), (gpassWords X.y.gp X.y.src X.y.stream)[i]? = some (o, v) →
      X.y.pass + BitVec.ofNat 64 o = a → KeccakF.WordAt m.dmem a (BitVec.ofNat 64 v) := fun i o v a hi ha => by
    subst ha
    exact kword (hI.word i o v hi) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hg i o v hi)])
  have ea : ∀ a b : Nat, X.y.pass + BitVec.ofNat 64 (a + b) = X.y.pass + BitVec.ofNat 64 a + BitVec.ofNat 64 b :=
    fun a b => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨kword (hI.word 21 32 X.y.msgPtr.toNat rfl) rfl, at' 22 40 X.y.len _ rfl (ea 32 8),
    at' 23 48 X.y.nLanes _ rfl (ea 32 16), at' 1 56 X.y.gp.logStep _ rfl (ea 32 24),
    at' 2 64 X.y.gp.B _ rfl (ea 32 32), at' 3 72 X.y.gp.numNtts _ rfl (ea 32 40), hg 22 40 _ rfl, hg 23 48 _ rfl,
    hg 1 56 _ rfl, hg 2 64 _ rfl, hg 3 72 _ rfl⟩

/-- The message's words. -/
theorem Turn.message (_T : X.Turn N) (H : X.In m.dmem) : NoWrap X.y.msgPtr (8 * X.y.len) ∧
    ∀ w < X.y.len, KeccakF.WordAt m.dmem (X.y.msgPtr + BitVec.ofNat 64 (8 * w)) (Fill.msgWord X.y.msg w) := by
  obtain ⟨hk, hs⟩ := H.loop.inv.2.2.2
  have hl : X.y.msg.toList.length = X.y.len := by rw [Array.length_toList, hs]
  have hn := hk.1
  rw [hl] at hn
  refine ⟨hn, fun w hw => kword (ProverX64V3Clmul.Mle.MleEval.ksAt_word hk (i := w) (by rw [hl]; exact hw)) ?_⟩
  unfold Fill.msgWord
  rw [show X.y.msg.toList.getD w 0 = X.y.msg.getD w 0 by
    rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, Array.getD_eq_getD_getElem?]]
  rfl

/-- **The closure's call of `Stage::fill`.** -/
theorem fill_call {k kf : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.StageFill.code kf) (hN : 696 ≤ N) :
    FillCall k N := by
  intro X x t st T H h1 h2 ht hpc hret hsp hdf hdi hsi hdx hcx h8
  have hok := T.site.gpOk
  have hroom := T.room
  obtain ⟨g1, g2, g3, -, -⟩ := GJob.group_bounds T.grow.small
  have hgr : X.y.group = X.y.rows * 64 := rfl
  have hq0 : X.y.group / 64 = X.y.rows := by omega
  obtain ⟨hst, h3, hlow⟩ := T.leaf H (S := fillStack) (by unfold fillStack; omega) hsp
  obtain ⟨⟨l1, l2⟩, -⟩ := H.loop.groups
  have hlines : ∀ q, X.grp X.line.1 q → InWords (X.γ.tok X.c.worker) q := fun q hq =>
    lines_words H.loop.tok (l1 q hq)
  have e8 : 8 * X.y.group = 64 * (8 * X.y.rows) := by omega
  have hstage : ∀ q, InRange X.line.1 (8 * X.y.group) q → X.grp X.line.1 q := fun q hq => by
    rw [e8] at hq
    exact hq
  -- the task's place
  have htask : 8 * x + 8 ≤ X.y.gp.step := by
    have h5 := T.co.2.1
    rw [T.tasks] at h5
    omega
  have hlen : (reg st.data .rdx).toNat = X.y.group := by
    rw [hdx, BitVec.toNat_ofNat]
    omega
  have hBe : X.y.gp.B = X.y.rows * X.y.gp.step := X.y.gp.B_eq hok.layer_g
  have hrec := T.record H
  obtain ⟨hmw, hmsg⟩ := T.message H
  have hBlt : X.y.gp.B < 2 ^ 64 := hrec.2.2.2.2.2.2.2.2.2.1
  have hnlt : X.y.gp.numNtts < 2 ^ 64 := hrec.2.2.2.2.2.2.2.2.2.2
  have hrows : 0 < X.y.rows := Nat.two_pow_pos _
  have hstB : X.y.gp.step ≤ X.y.gp.B := by
    rw [hBe]
    exact Nat.le_mul_of_pos_left _ hrows
  have hcx' : (reg st.data .rcx).toNat = 8 * x := by
    rw [hcx, BitVec.toNat_ofNat]
    omega
  have h8' : (reg st.data .r8).toNat = t := by
    rw [h8, BitVec.toNat_ofNat]
    omega
  have hmn : X.y.nLanes * X.y.gp.B = X.y.len := T.lane.words.symm
  have hm0 : 0 < X.y.len := by
    rw [T.lane.words]
    exact Nat.mul_pos T.lane.data (Nat.two_pow_pos _)
  -- the shared regions
  have hRs : ∀ q, InRange (X.y.pass + 32#64) 48 q → X.y.R q := fun q hq => X.pass_R (part_in (by decide) hq)
  have hRm : ∀ q, InRange X.y.msgPtr (8 * X.y.len) q → X.y.R q := fun q hq =>
    .inl ⟨(X.y.msgPtr, 8 * X.y.len), by simp [GJob.reads], hq⟩
  have off_shared : ∀ {a : BitVec 64} {n : Nat}, 0 < n → (∀ q, InRange a n q → X.y.R q) →
      Apart (stackBelow st.data fillStack) (fillStack + 8) a n := fun hn ha =>
    apart_of (by decide) hn fun q hq hq' => (T.shared H (ha q hq')).2 (h3 q hq)
  let R : Fill.Run := ⟨stageOf X.y.gp X.y.msgPtr X.y.len X.y.nLanes, Fill.msgWord X.y.msg, st.data⟩
  have hP : R.Pre := by
    refine ⟨hst, ?_, fun w hw => hmsg w (by rw [← hmn]; exact hw), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show StageAt st.data.dmem (reg st.data .rdi) _
      rw [hdi]
      exact hrec
    · show FillArgs _ (reg st.data .rdx).toNat (reg st.data .rcx).toNat (reg st.data .r8).toNat
      rw [hlen, hcx', h8']
      refine ⟨by omega, ht, T.lane.lanes, ?_, fun _ => ?_, Nat.le_of_eq hmn⟩
      · show X.y.gp.D - X.y.gp.layer - X.y.gp.g < 64
        have := T.lane.dim
        omega
      · show 8 * x + (X.y.group / 64 - 1) * X.y.gp.step + 8 ≤ X.y.gp.B
        rw [hq0, hBe]
        have e : X.y.rows * X.y.gp.step = (X.y.rows - 1) * X.y.gp.step + X.y.gp.step := by
          conv_lhs => rw [show X.y.rows = X.y.rows - 1 + 1 by omega]
          rw [Nat.add_mul, Nat.one_mul]
        omega
    · show Mapped st.data.dmem (reg st.data .rsi) (8 * (reg st.data .rdx).toNat)
      rw [hsi, hlen]
      intro i hi
      obtain ⟨b, hb', hin⟩ := hlines _ (hstage _ (ProverAsm.Runtime.inRange_ofLt hi))
      exact (H.loop.foot _ (.inr (.inr (.inr ⟨b, hb', .inl trivial, hin⟩)))).1
    · show 8 * (reg st.data .rdx).toNat < 2 ^ 63
      rw [hlen]
      omega
    · show NoWrap (reg st.data .rdi) 48
      rw [hdi]
      have hw := T.site.passNw
      unfold NoWrap at hw ⊢
      rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    · show NoWrap X.y.msgPtr (8 * (X.y.nLanes * X.y.gp.B))
      rw [hmn]
      exact hmw
    · show NoWrap (reg st.data .rsi) (8 * (reg st.data .rdx).toNat)
      rw [hsi, hlen, e8]
      exact l2
    · show Apart (stackBelow st.data fillStack) (fillStack + 8) (reg st.data .rdi) 48
      rw [hdi]
      exact off_shared (by decide) hRs
    · show Apart (stackBelow st.data fillStack) (fillStack + 8) X.y.msgPtr (8 * (X.y.nLanes * X.y.gp.B))
      rw [hmn]
      exact off_shared (by omega) hRm
    · refine ⟨?_, ?_⟩
      · show Apart (stackBelow st.data fillStack) (fillStack + 8) (reg st.data .rsi) (8 * (reg st.data .rdx).toNat)
        rw [hsi, hlen]
        exact apart_of (by decide) (by omega) fun q hq hq' =>
          H.loop.off T.site T.co (.inr (hlines q (hstage q hq'))) (h3 q hq)
      · show Apart X.y.msgPtr (8 * (X.y.nLanes * X.y.gp.B)) (reg st.data .rsi) (8 * (reg st.data .rdx).toNat)
        rw [hmn, hsi, hlen]
        exact apart_of (by omega) (by omega) fun q hq hq' =>
          (T.site.use (c := X.c) (.inl (hRm q hq))).2.2.1 (H.loop.rt q (hlines q (hstage q hq')))
  have hw : ∀ q, InWords (X.γ.tok X.c.worker) q → jWr X.D True X.y.W X.c X.m0 X.γ q := fun q ⟨b, hb, hin⟩ =>
    .inr (.inr (.inr ⟨b, hb, .inl trivial, hin⟩))
  have hS : ∀ q, InRange (reg st.data .rsi) (8 * (reg st.data .rdx).toNat) q → X.grp X.line.1 q := fun q hq => by
    rw [hsi, hlen] at hq
    exact hstage q hq
  have hrd : ∀ q, R.Rd q → jRd X.D True (fun _ => X.y.R) X.y.W X.c X.m0 X.γ q := fun q hq => by
    rcases hq with hq | hq | hq | hq
    · exact .inr (.inr (.inr (.inl (h3 q hq))))
    · have hq' : InRange (reg st.data .rdi) 48 q := hq
      rw [hdi] at hq'
      exact .inl (hRs q hq')
    · have hq' : InRange X.y.msgPtr (8 * (X.y.nLanes * X.y.gp.B)) q := hq
      rw [hmn] at hq'
      exact .inl (hRm q hq')
    · exact .inr (.inr (hw q (hlines q (hS q hq))))
  have hwr : ∀ q, R.Wr q → jWr X.D True X.y.W X.c X.m0 X.γ q := fun q hq => by
    rcases hq with hq | hq
    · exact .inr (.inl (h3 q hq))
    · exact hw q (hlines q (hS q hq))
  have run := (fill_in hp R hP).accMono hrd hwr
  have es : (⟨R.m0, Kraken.label! fillLabel⟩ : MachineState) = st := by
    show _ = (⟨st.data, st.pc⟩ : MachineState)
    rw [hpc]
    rfl
  rw [es] at run
  refine Eventually.monoR (toRun run) fun s ⟨p1, p2, rows, same, saved, df⟩ => .inr
    ⟨⟨p1.trans hret, p2, df.trans hdf, saved.1, saved.2, same.mono fun q hq => ?_⟩,
      GroupAt.of_bytes fun r hr l hl => ?_⟩
  · rcases hq with hq | hq
    · exact .inl (hS q hq)
    · exact .inr (.inl (hlow q hq))
  · have h := rows r (by
      show r < (reg st.data .rdx).toNat / 64
      rw [hlen, hq0]
      exact hr) l hl
    have ev : fillWord (stageOf X.y.gp X.y.msgPtr X.y.len X.y.nLanes) (Fill.msgWord X.y.msg) (reg st.data .rcx).toNat
        (reg st.data .r8).toNat r l = (X.y.msgG x t r l).lane.toBitVec := by
      rw [hcx', h8']
      exact msgG_fill hok htask hr hl
    have h' : KeccakF.WordAt s.data.dmem (reg st.data .rsi + BitVec.ofNat 64 (8 * (64 * r + l)))
        (X.y.msgG x t r l).lane.toBitVec := by
      rw [← ev]
      exact h
    rw [hsi, Nat.mul_comm 64 r] at h'
    have eb : (X.y.msgG x t r l).toBytes = (List.range 8).map (Sym.byteOf (X.y.msgG x t r l).lane.toBitVec) :=
      NativeRustcX64.Hasher.wordBytes_ofBitVec _
    rw [eb]
    exact h'

end

end LoopCx

end

#guard_axioms LoopCx.fill_call

end ProverX64V3Clmul.Ntt.GatheredRun
