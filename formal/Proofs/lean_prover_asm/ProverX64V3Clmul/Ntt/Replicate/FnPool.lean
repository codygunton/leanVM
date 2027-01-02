module

public import ProverX64V3Clmul.Ntt.Replicate.FnDispatch
public import Elf.X64.Sym.Regions
import ProverAsm.Heavy

/-!
# `replicate`'s pool path: the locks' release (x86-64)

`release`: from the end of the wait (127, `AtWait`), both locks released without a wake and no payload, to `IN_TASK`'s
clear (351,
`AtDone`): the `Pool`'s words are again those of a pool between two dispatches. `pool_path`: the lock (`pool_lock`), the
dispatch (`pool_dispatch`) and this.

`release_acc`: the same, each step reading only the `Pool` and `GLOBAL_PANIC_COUNT` and writing only the `Pool` but its
generation and `Pool::entry` (`releaseWr`), the words late workers read: the walk re-run with those bytes read-only
(`wUnlockB`, `walk_casesRoB`), the `Pool` one region.
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Ntt.SourceReplicate (code)
open ProverX64V3Clmul.Ntt.Replicate (replStack)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add)
open ProverX64V3Clmul.Mle.FillTab (region_byte wordAt_of_bytesAt_n)
open ProverX64V3Clmul.Trace (eval_load apart_of_not_inRange get?_of_unwritten)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

public section

variable [Host] {k kt : Nat} {rt : Runtime} {X : RX}

/-- What the locks' release reads: the `Pool` and `GLOBAL_PANIC_COUNT`. -/
def releaseRd (X : RX) (q : BitVec 64) : Prop :=
  InRange X.pool poolBytes q ∨ InRange (addrOf globalPanicCountLabel) 8 q

/-- What the locks' release writes: the `Pool` but its generation (offset 0) and `Pool::entry` (offset 256). -/
def releaseWr (X : RX) (q : BitVec 64) : Prop :=
  InRange X.pool poolBytes q ∧ ¬ InRange X.pool 8 q ∧ ¬ InRange (X.pool + 256#64) 8 q

omit [Host] in
/-- A byte of the `Pool` off its generation and `Pool::entry` is one `releaseWr` allows. -/
theorem releaseWr_of {i : Nat} (hi : i < poolBytes) (h8 : ¬ i < 8) (h256 : ¬ (256 ≤ i ∧ i < 264)) :
    releaseWr X (X.pool + BitVec.ofNat 64 i) := by
  have hx : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat]; unfold poolBytes at hi; omega
  refine ⟨inRange_ofNat hi, ?_, ?_⟩ <;> unfold InRange
  · rw [BitVec.add_comm, BitVec.add_sub_cancel, hx]; omega
  · generalize BitVec.ofNat 64 i = y at hx
    unfold poolBytes at hi
    bv_omega

/-- **The locks' release, each step within its footprint**, to `IN_TASK`'s clear: it reads the `Pool` and
`GLOBAL_PANIC_COUNT` (`releaseRd`) and writes the `Pool` but its generation and `Pool::entry` (`releaseWr`). -/
theorem release_acc (hp : Placed code k) (h : X.Pre rt) (hS : 176 ≤ X.S) (hT : 2 ≤ X.T) {σ' : RtState}
    {lc : Nat → BitVec 64 × Nat} {st5 : MachineState} (hA : AtWait k rt X σ' lc st5) :
    Eventually (step1Acc (releaseRd X) (releaseWr X) Host.exe) (AtDone k rt X σ' lc) st5 := by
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
  refine walk_casesRoB hp (wUnlockB_eq.trans wUnlock) hwf5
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

/-- **The locks' release**, to `IN_TASK`'s clear. -/
theorem release (hp : Placed code k) (h : X.Pre rt) (hS : 176 ≤ X.S) (hT : 2 ≤ X.T) {σ' : RtState}
    {lc : Nat → BitVec 64 × Nat} {st5 : MachineState} (hA : AtWait k rt X σ' lc st5) :
    Eventually (step1 Host.exe) (AtDone k rt X σ' lc) st5 :=
  (release_acc hp h hS hT hA).step1

/-- **The pool's path**: from `POOL`'s test (68) with two tasks and two threads, to `IN_TASK`'s clear (351). -/
theorem pool_path (hp : Placed code k) (hpT : Placed ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0.code kt)
    (h : X.Pre rt)
    (hT : 2 ≤ X.T) (hN : 2 ≤ ntask X.cap) {Smc : Nat} (hd : TaskDrains rt (replStack Smc) X.cell X.sc.off)
    (hbud : rt.budget ≤ Smc) (hSd : replStack Smc + drainFrame + 176 ≤ X.S) {σ1 : RtState} {st : MachineState}
    (hA : AtGo 68 k rt X σ1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ' lc, AtDone k rt X σ' lc st') st :=
  Eventually.bind (pool_lock hp h (by omega) hT hA) fun _ h1 ↦
    Eventually.bind (pool_dispatch hp hpT h hT hN hd hbud hSd h1) fun _ ⟨σ', lc, h2⟩ ↦
      (release hp h (by omega) hT h2).mono fun _ h3 ↦ ⟨σ', lc, h3⟩

end

#guard_axioms release
#guard_axioms release_acc
#guard_axioms pool_path

end ProverX64V3Clmul.Ntt.ReplicateFn
