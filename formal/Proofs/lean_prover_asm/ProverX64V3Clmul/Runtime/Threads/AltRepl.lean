import ProverX64V3Clmul.Ntt.Replicate.FnPool
import ProverX64V3Clmul.Runtime.Threads.WalkLib

/-!
# Replicate's stretch pieces in the landed `ProgPc` form (BETWEEN-ALTLIB, round 5)

`WalkLib.step1AccP` (a step within `Rd` and `Wr` from a place of the program) is the landed form in which a walk's
steps are off the library's places (`Eventually.offLib`). It had `walk_thenP` for `walk_then`; here:

- `walk_casesRoBP`: `walk_casesRoB` (the walk re-run with read-only bytes, `Elf/X64/Sym/Cfg/AccRoB.lean`) in that form,
  by `Start.walk_okPc` at the environment with the read-only bytes, as `run_reachesRoB` is `run_reachesE` there;
- `release_accP`: `FnPool.release_acc` in that form. Its proof is `release_acc`'s with `walk_casesRoBP` for
  `walk_casesRoB`;
- `done_accP`: `FnDone.done_spec` within `doneRW` (the frame with the return address, and `IN_TASK`) in that form. Its
  proof is `done_spec`'s with `walk_thenP` for `walk_then`.

The two proofs are copies of the landed ones with the walker changed (this file is outside the module system, which
`WalkLib`'s users need). When the rebuild lands, the landed theorems can become corollaries (`release_acc` of
`release_accP` by `step1AccP`'s first half) and the copies go.
-/

namespace ProverAsm.Threads

open NativeRustcX64 NativeRustcX64.Sym

section
variable [Host] {env : Env} {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- **`walk_casesRoB`, each step at a directive of the walked code** (`Start.walk_okPc` at the environment with the
read-only bytes `rb`). -/
theorem walk_casesRoBP {Rd Wr : BitVec 64 → Prop} (hp : Placed code k) {i : Nat} {S : SState}
    {rb : List (Nat × Nat × Nat)} {lv : List Leaf}
    (hw : runRoB code jt cuts i S rb = some lv) (hwf : env.WFRo)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, ¬ ({ env with roBytes := rb } : Env).RoB r i → Wr (b + BitVec.ofNat 64 i))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Eventually (step1AccP Rd Wr) R st') :
    Eventually (step1AccP Rd Wr) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  obtain ⟨lv', hw', rfl⟩ := Option.map_eq_some_iff.mp hw
  rw [hm.roBytes] at hret cont
  have h := Start.walk_okPc (jt := jt) (C := fun _ ↦ True) (env := { env with roBytes := rb }) hp
    (fun _ _ ↦ trivial) hwf.withRoB _ [] i _ _ lv' hw' (dropN_eq i code).symm trivial
    (fun lf hlf ↦ hret (lf.withRoB env.roBytes) (List.mem_map_of_mem hlf)) trivial d hm.withRoB
  refine eventually_trans _ _ _ _ (Eventually.of_imp (fun _ _ ⟨h1, a, h2, _, j, h4, _, h6⟩ =>
      ⟨Kraken.Effects.AllAcc.mono (Env.rd_sub hRd) (Env.wr_subB hWr) h1, code, k, j, hp, h6, h4 ▸ h2⟩) h)
    fun st ⟨lf, hlf, h⟩ => cont _ (List.mem_map_of_mem hlf) st h.ofRoB

end

end ProverAsm.Threads

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.Runtime
  LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.SourceReplicate (code)
open ProverX64V3Clmul.Ntt.Replicate (replStack Capture CaptureAt chunk)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add)
open ProverX64V3Clmul.Mle.FillTab (region_byte wordAt_of_bytesAt_n)
open ProverX64V3Clmul.Trace (eval_load apart_of_not_inRange get?_of_unwritten)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverX64V3Clmul.Calib (frame_add load_ret)

section
variable [Host] {k kt : Nat} {rt : Runtime} {X : RX}

/-- What `replicate`'s end reads and writes: the frame, `176` bytes below the entry's RSP with the return address,
and `IN_TASK`. None of the `Pool`'s bytes, its generation and `Pool::entry` among them. -/
def doneRW (X : RX) (q : BitVec 64) : Prop :=
  InRange (stackBelow X.m0 176) 184 q ∨ InRange X.it 1 q

/-- **`release_acc` in the `ProgPc` form (`step1AccP`)**, to `IN_TASK`'s clear: it reads the `Pool` and
`GLOBAL_PANIC_COUNT` (`releaseRd`) and writes the `Pool` but its generation and `Pool::entry` (`releaseWr`). -/
theorem release_accP (hp : Placed code k) (h : X.Pre rt) (hS : 176 ≤ X.S) (hT : 2 ≤ X.T) {σ' : RtState}
    {lc : Nat → BitVec 64 × Nat} {st5 : MachineState} (hA : AtWait k rt X σ' lc st5) :
    Eventually (ProverAsm.Threads.step1AccP (releaseRd X) (releaseWr X)) (AtDone k rt X σ' lc) st5 := by
  obtain ⟨hfb, h1, h2, -, hFnw⟩ := h.geo hS
  unfold NoWrap at hFnw
  have PP := h.poolPre hT
  have hpnw := (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2
  set M5 := st5.data.dmem with hM5
  have hgpc : NoPanic M5 := WordAt.of_agree h.ready.1.2.2.2.2.2.2.2.2 fun i hi ↦
    hA.inv.fixed h (.inr (.inl (inRange_add_lt hi)))
  have hgnw : NoWrap (addrOf globalPanicCountLabel) 8 := by rw [← panicCountAddr_eq]; exact h.panicFree.1.1
  let env5 : Env := { Env.ofMachine st5.data [(X.pool, poolBytes), (addrOf globalPanicCountLabel, 8)] with
    roRegions := [1] }
  have h12 : Apart X.pool poolBytes (addrOf globalPanicCountLabel) 8 :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ (PP.statics _ ⟨hT, .inl hin⟩).2 (inRange_add_lt hi)
  have hwf5 : env5.WFRo := by
    refine Env.wf_of_ro (env := env5) ⟨⟨fun i hi ↦
      hA.inv.wr_some h (.inr (.inr (.inr ⟨hT, inRange_add_lt hi⟩))), hpnw⟩, ⟨hgpc.1, hgnw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne e1 e2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp e1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp e2).1
    have hr0 : r = 0 := by simp only [env5, List.mem_singleton] at hr; omega
    subst hr0
    obtain rfl : r' = 1 := by omega
    cases e1; cases e2
    exact h12
  have hLg : env5.load 1 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt M5 (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
                  rw [BitVec.add_zero]; exact hgpc)
  have hL544 : env5.load 0 544 4 = BitVec.ofNat 64 0 := eval_load hA.panicFutex
  have hL548 : env5.load 0 548 1 = BitVec.ofNat 64 0 := eval_load hA.panicPoison
  have hL536 : env5.load 0 536 4 = BitVec.ofNat 64 1 := eval_load hA.lock
  have hL552 : env5.load 0 552 8 = BitVec.ofNat 64 0 := eval_load hA.payload
  have hm5' : Match env5 unlockS st5.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩
      ⟨by show reg st5.data .r14 = X.pool + BitVec.ofInt 64 0; rw [hA.r14, Trace.add_ofInt_zero],
        by show reg st5.data .rbx = X.pool + BitVec.ofInt 64 536; exact hA.rbx, trivial⟩
      ⟨rfl, trivial⟩ trivial trivial
  have c_g : gpcU.eval env5 = false := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .shl .W64 (env5.load 1 0 8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W64 (env5.load 1 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
    rw [hLg]; decide
  have c_pp : ppU.eval env5 = false := by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env5.load 0 548 1))
      (UnOp.apply (.zext .W8) .W32 (env5.load 0 548 1))) (BitVec.ofNat 64 0)) = false
    rw [hL548]; decide
  have c_pl : plU.eval env5 = true := by
    show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) (env5.load 0 544 4) = true
    rw [hL544]; decide
  have c_l2 : l2U.eval env5 = false := by
    show CmpOp.apply .eq .W32 (env5.load 0 536 4) (BitVec.ofNat 64 2) = false
    rw [hL536]; decide
  have c_np : npU.eval env5 = true := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env5.load 0 552 8) (env5.load 0 552 8))
      (BitVec.ofNat 64 0) = true
    rw [hL552]; decide
  have c_wp : wpU.eval env5 = false := by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg st5.data .rbp) (reg st5.data .rbp))
      (BitVec.ofNat 64 0)) = false
    rw [hA.rbp]; decide
  have hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env5.regions[r]? = some (b, n) → ∀ i < n,
      releaseRd X (b + BitVec.ofNat 64 i) := Env.rd_of_ranges fun x hx q hq ↦ by
    simp only [env5, Env.ofMachine, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl hq
    · exact .inr hq
  have hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env5.regions[r]? = some (b, n) → r ∉ env5.roRegions →
      ∀ i < n, ¬ ({ env5 with roBytes := [(0, 0, 8), (0, 256, 8)] } : Env).RoB r i →
      releaseWr X (b + BitVec.ofNat 64 i) := by
    intro r b n hb hro i hi hrb
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp hb).1
    obtain rfl : r = 0 := by simp only [env5, List.mem_singleton] at hro; omega
    obtain ⟨rfl, rfl⟩ : X.pool = b ∧ poolBytes = n := by
      simpa [env5, Env.ofMachine] using hb
    exact releaseWr_of hi (fun h8 ↦ hrb ⟨(0, 0, 8), by simp, rfl, Nat.zero_le _, h8⟩)
      fun h256 ↦ hrb ⟨(0, 256, 8), by simp, rfl, h256.1, h256.2⟩
  refine ProverAsm.Threads.walk_casesRoBP hp (wUnlockB_eq.trans wUnlock) hwf5
    (fun lf hlf ↦ retOk_of_isAt (unlockLeaves _ wUnlock lf hlf).1) hRd hWr hA.pc hm5' fun lf hlf st6 h6 ↦ ?_
  obtain ⟨hm6, hcs6, hpc6⟩ := h6
  rcases (unlockLeaves _ wUnlock lf hlf).2 with ⟨hst6, hmem6, hwi6, hk6⟩ | ⟨c, hc, hcin⟩
  swap
  · have hev := mem_of_allOf hcs6 hcin
    simp only [unlockBad, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [c_g] at hev; cases hev
    · rw [c_pp] at hev; cases hev
    · rw [c_pl] at hev; cases hev
    · rw [c_l2] at hev; cases hev
    · rw [c_np] at hev; cases hev
    · rw [c_wp] at hev; cases hev
  rw [hst6] at hpc6
  set M6 := st6.data.dmem with hM6
  have hb0 : env5.regions[0]? = some (X.pool, poolBytes) := rfl
  have hoff : ∀ q, ¬ InRange X.pool poolBytes q → M6.get? q = M5.get? q := fun q hq ↦
    get?_of_unwritten hm6 hwf5 hwi6 fun r hr b sz hb hin ↦ by
      rw [List.mem_singleton] at hr; subst hr; rw [hb0] at hb; cases hb; exact hq hin
  have hin6 : ∀ i < poolBytes, (i < 536 ∨ 540 ≤ i ∧ i < 544 ∨ 548 ≤ i ∧ i < 552 ∨ 560 ≤ i) →
      M6.get? (X.pool + BitVec.ofNat 64 i) = M5.get? (X.pool + BitVec.ofNat 64 i) := fun i hi hj ↦
    region_byte hm6 hb0 hi (by
      rw [hmem6]
      simp only [findWrite, true_and, show ¬ (536 ≤ i ∧ i < 536 + 4) by omega,
        show ¬ (544 ≤ i ∧ i < 544 + 4) by omega, show ¬ (552 ≤ i ∧ i < 552 + 8) by omega, ite_false])
  have hw6 : ∀ {o n : Nat}, o + n ≤ poolBytes → wroteAt 0 o n (.lit 0) lf.S.mem = true →
      WordAt M6 (X.pool + BitVec.ofNat 64 o) n 0 := fun ho hw' ↦
    wordAt_of_bytesAt_n (x := BitVec.ofNat 64 0) (hm6.bytesAt_write hb0 ho (wroteAt_get hw'))
      (Nat.pow_pos (by decide))
  have hP6 : ∀ {o n v : Nat}, o + n ≤ poolBytes ∧
      (o + n ≤ 536 ∨ 540 ≤ o ∧ o + n ≤ 544 ∨ 548 ≤ o ∧ o + n ≤ 552 ∨ 560 ≤ o) →
      WordAt M5 (X.pool + BitVec.ofNat 64 o) n v → WordAt M6 (X.pool + BitVec.ofNat 64 o) n v := fun hon hw ↦
    hw.of_agree fun j hj ↦ by
      rw [add_off]
      exact hin6 _ (by omega) (by omega)
  have j5 : ∀ {o : Nat}, WordAt M6 (X.pool + BitVec.ofNat 64 o) 4 0 → WordAt M6 (X.pool + BitVec.ofNat 64 (o + 4)) 1 0 →
      WordAt M6 (X.pool + BitVec.ofNat 64 o) 5 0 := fun h1 h2 ↦
    ProverX64V3Clmul.Runtime.WordAt.zero_append h1 (by rw [add_off]; exact h2)
  have hnpf : ∀ q, InRange X.fb 184 q → ¬ InRange X.pool poolBytes q := fun q hq hin ↦
    fb_not_reads h hS hq (.inl ⟨hT, .inl hin⟩)
  have hrsp6 : rspOf st6.data = X.fb + 8#64 := by
    show reg st6.data .rsp = _
    rw [reg_of_keepsAll (fun r v h ↦ hm6.regs r v h) hk6 (List.mem_singleton_self _)]
    exact hA.rsp
  refine .done _ ⟨hpc6, hrsp6, hm6.df.trans hA.df,
    hA.inv.writes h (hm6.kept_ro hwf5) fun q hq ↦ hoff q fun hin ↦ hq (.inr (.inr (.inr ⟨hT, hin⟩))),
    hA.frame.of_agree fun q hq ↦ hoff q (hnpf q (frameBytes_fb hFnw hq)), fun j hj ↦ bytesAt_fb
        (fun i hi ↦ ?_) hA.itSlot j hj,
    fun _ ↦ ⟨j5 (o := 536) (hw6 (by decide) (by rw [hmem6]; decide)) (hP6 (by decide) hA.poison),
      j5 (o := 544) (hw6 (by decide) (by rw [hmem6]; decide)) (hP6 (by decide) hA.panicPoison),
      hw6 (o := 552) (by decide) (by rw [hmem6]; decide), hP6 (by decide) hA.workers, hP6 (by decide) hA.len, ?_⟩,
          fun q hq ↦ ?_⟩
  · have hi8 : i < 8 := by simpa using hi
    exact hoff _ (hnpf _ (inRange_add_lt (by omega)))
  · obtain ⟨v, hv, hw⟩ := hA.closed
    exact ⟨v, hv, hP6 (by decide) hw⟩
  · exact (hoff q fun hin ↦ (h.reads (.inl ⟨hT, .inl hin⟩)).2.2.2
      ⟨_, List.mem_append_right _ RX.Pre.win_mem, hq⟩).trans (hA.win q hq)


/-- **`done_spec` within `doneRW`, in the `ProgPc` form**: `IN_TASK` cleared, the pops and `ret`, to `replicate`'s return. -/
theorem done_accP (hp : Placed code k) (h : X.Pre rt) (hS : 176 ≤ X.S) {σ' : RtState}
    {lc : Nat → BitVec 64 × Nat} {st : MachineState} (hA : AtDone k rt X σ' lc st) (firstRow : Nat) :
    Eventually (ProverAsm.Threads.step1AccP (doneRW X) (doneRW X)) (Goal rt X firstRow) st := by
  obtain ⟨hfb, h1, h2, hFmap, hFnw⟩ := h.geo hS
  have hst := h.stackOk
  have hinv := hA.inv
  set d := st.data.dmem with hd
  have hitR := h.it_byte.1
  have A01 : Apart X.fb 184 X.it 1 := ProverX64V3Clmul.Mle.EqTabSer.apart_of_out (by decide) (by decide) hFnw
    fun j hj hin ↦ by
      obtain rfl : j = 0 := by omega
      rw [BitVec.add_zero] at hin
      exact hitR (h.fb_scratchRet hS hin)
  have hitM : (d.get? X.it).isSome := hinv.wr_some h (.inr (.inl rfl))
  set env := ProverX64V3Clmul.Calib.frameEnv X.m0 st.data 176 [(X.it, 1)] with henv
  have hwf : env.WFRo := (Env.wf_of (env := env)
    ⟨⟨hinv.fbMapped h hS, hFnw⟩,
      ⟨fun i hi ↦ by
        obtain rfl : i = 0 := (by omega)
        show (d.get? (X.it + BitVec.ofNat 64 0)).isSome = true
        rw [BitVec.add_zero]; exact hitM, X.it.isLt⟩, trivial⟩
    (List.pairwise_cons.mpr ⟨fun b hb ↦ by
      simp only [List.mem_singleton] at hb; subst hb; exact A01, List.pairwise_singleton _ _⟩)).toWFRo
  have hm0 : Match env doneS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨by show reg st.data .rsp = X.fb + BitVec.ofInt 64 8; exact hA.rsp, trivial⟩ trivial trivial
      ⟨by
        show env.load 0 24 8 = X.it + BitVec.ofInt 64 0
        rw [Trace.add_ofInt_zero]
        exact KeccakF.load_of_wordAt hA.itSlot, trivial⟩
  obtain ⟨hmem, hsp, hbx, h12, h13, h14, h15, hbp⟩ := doneFacts
  have hRdD : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      doneRW X (b + BitVec.ofNat 64 i) := Env.rd_of_ranges fun x hx q hq ↦ by
    simp only [env, Env.ofMachine, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl hq
    · exact .inr hq
  refine ProverAsm.Threads.walk_thenP hp wDone hwf (by simp [AllOf, Stop.RetOk]) hRdD
    (fun r b n hb _ i hi ↦ hRdD r b n hb i hi) hA.pc hm0 ⟨fun st' h1 ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := h1
  -- The return address, the entry's.
  have hret : ∀ j < 8, d.get? (rspOf X.m0 + BitVec.ofNat 64 j) = X.m0.dmem.get? (rspOf X.m0 + BitVec.ofNat 64 j) :=
    fun j hj ↦ hinv.same _ (h.notChg (h.ret_byte hj).1 (h.ret_byte hj).2)
  have hpc' : st'.pc = retOf X.m0 := by rw [hpc]; exact load_ret (ProverX64V3Clmul.Runtime.StackOk.mono hst hS) hret
  -- Memory: `IN_TASK` cleared, the rest kept.
  have hag : ∀ q, q ≠ X.it → st'.data.dmem.get? q = d.get? q := fun q hq ↦
    hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1', h2'⟩ ↦ by
      rw [hmem] at hw
      simp only [List.mem_singleton] at hw
      subst hw
      simp only [env, Env.ofMachine, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have := X.it.isLt
      simp at h1' h2'
      exact hq (BitVec.eq_of_toNat_eq (by omega))
  have hclr : st'.data.dmem.get? X.it = some 0 := by
    have := hm.mem 1 X.it 1 rfl 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this, memByte, hmem]
    simp [findWrite, Sym.byteOf, Sym.eval]
  have hit0 : X.m0.dmem.get? X.it = some 0 := by
    have := WordAt.byte h.inTask (i := 0) (by decide)
    rw [BitVec.add_zero] at this
    rw [this]; rfl
  have hk : Kept d st'.data.dmem := hm.kept_ro hwf
  have hinv' : RInv rt X σ' lc st'.data.dmem := hinv.writes h hk fun q hq ↦ hag q fun he ↦ hq (.inr (.inl he))
  -- The callee-saved registers, the pushed words.
  have hsave : ∀ (r : Reg64) (j : Nat) (sv : Sym), j < 6 → savedAt j = r → wDone.S0.reg r = some sv →
      sv = .load 0 (128 + 8 * j) 8 → reg st'.data r = reg X.m0 r := fun r j sv hj hr hs he ↦ by
    rw [show reg st'.data r = sv.eval env from hm.regs _ _ hs, he]
    rw [← hr]
    exact KeccakF.load_of_wordAt (hA.frame.saves j hj)
  have hsv : SavedOff X.Rt X.m0 st'.data := ⟨fun r hr ↦ by
      cases r <;> simp [calleeSaved] at hr
      · exact hsave .rbx 0 _ (by decide) rfl hbx rfl
      · exact hsave .rbp 5 _ (by decide) rfl hbp rfl
      · exact hsave .r12 1 _ (by decide) rfl h12 rfl
      · exact hsave .r13 2 _ (by decide) rfl h13 rfl
      · exact hsave .r14 3 _ (by decide) rfl h14 rfl
      · exact hsave .r15 4 _ (by decide) rfl h15 rfl,
    fun q hn hq ↦ hk q (hinv.kept q hn hq)⟩
  refine .done _ ⟨hpc', ?_, hinv'.post h (by rw [hclr, hit0]) ?_ ?_ hsv (hm.df.trans hA.df) firstRow⟩
  · show st'.data.regs.get64 .rsp = _
    rw [hm.regs _ _ hsp]
    exact ProverX64V3Clmul.Calib.frame_rsp (m0 := X.m0) 176 8
  · -- The `Pool`'s words: `IN_TASK` is none of its bytes.
    exact fun hT ↦ (hA.words hT).keep fun q hq ↦ hag q fun he ↦ (h.poolPre hT).itApart (he ▸ ⟨hT, .inl hq⟩)
  · intro q hq
    rw [hag q fun he ↦ h.it_region RX.Pre.win_mem (he ▸ hq)]
    exact hA.win q hq


end

end ProverX64V3Clmul.Ntt.ReplicateFn
