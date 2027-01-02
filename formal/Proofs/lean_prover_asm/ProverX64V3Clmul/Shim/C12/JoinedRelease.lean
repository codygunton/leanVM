module

public import ProverX64V3Clmul.Shim.C12.JoinedReleaseStatement
public import ProverX64V3Clmul.Runtime.DispKit.JoinWalk
public import ProverX64V3Clmul.Runtime.Publish
public import ProverAsm.Runtime.Ranges
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Runtime.LibcWitness.DispatchRoom

/-!
# C12.13: the wait of a published dispatch and the release of its locks

`joinedDispatchReleaseAt_holds`: the site's check gives `QuietWait` (`Quiet.quietWait_of`), so the pool's one contract
(`DrainSpecMachine`) takes the machine from the opening to the end of the wait, `D.un`, where the job's `post` holds of
the real memory. There the table's state gives the release's registers, `post` gives the frame's words, `IN_TASK`, the
`Pool`'s words (as at the call's view `m`, `JoinAt`) and `GLOBAL_PANIC_COUNT` (as `before`'s), and the release's walk
(`unlock_gen`) clears `IN_TASK`, frees the locks and reaches `K.done`, writing only `IN_TASK` and the `Pool`'s locks and
payload. Those are off the runtime's state (`post`), the results and the dispatch's fixed bytes, so the runtime's state,
the results and the pool between dispatches (`PoolReady.carry`) carry to the end.
-/

namespace ProverFVDraft.Runtime

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime (JoinAt wordAt_zero_iff RtAt.of_same)
open ProverAsm.Statement.Commit.X64

public section

/-- An address `a` bytes into a region and `b` further. -/
private theorem addr_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- Byte `i` of the `n` bytes from `a`, for any `n` above `i`. -/
private theorem inRange_add {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- A byte of a region that does not wrap around, by its address. -/
private theorem inRange_toNat {a q : BitVec 64} {n : Nat} (hnw : a.toNat + n ≤ 2 ^ 64) (h : InRange a n q) :
    a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + n := by
  unfold InRange at h
  bv_omega

/-- A byte of the `Pool` off its counter and its counts. -/
private theorem pool_keep {p : BitVec 64} (hnw : NoWrap p poolBytes) {a : Nat} (ha : a < poolBytes)
    (hc : ¬ (128 ≤ a ∧ a < 136)) (he : ¬ (256 ≤ a ∧ a < 264)) (hx : ¬ (384 ≤ a ∧ a < 392)) :
    InRange p poolBytes (p + BitVec.ofNat 64 a) ∧ ¬ Counts p (p + BitVec.ofNat 64 a) ∧
      ¬ InRange (p + BitVec.ofNat 64 poolCounter) 8 (p + BitVec.ofNat 64 a) := by
  unfold NoWrap at hnw
  simp only [InRange, Counts, poolEntry, poolExited, poolCounter, poolBytes] at *
  refine ⟨?_, ?_, ?_⟩ <;> bv_omega

/-- A zero word's last bytes are a zero word. -/
private theorem wordAt_zero_drop {d : DataMem} {a : BitVec 64} {n : Nat} (h : WordAt d a n 0) {o k : Nat}
    (hk : o + k ≤ n) : WordAt d (a + BitVec.ofNat 64 o) k 0 :=
  wordAt_zero_iff.mpr fun i hi ↦ by
    rw [addr_add]
    exact wordAt_zero_iff.mp h (o + i) (by omega)

/-- A zero word's first bytes are a zero word. -/
private theorem wordAt_zero_take {d : DataMem} {a : BitVec 64} {n : Nat} (h : WordAt d a n 0) {k : Nat}
    (hk : k ≤ n) : WordAt d a k 0 :=
  wordAt_zero_iff.mpr fun i hi ↦ wordAt_zero_iff.mp h i (by omega)

/-- A zero word of `k` bytes and a zero byte after it. -/
private theorem wordAt_zero_snoc {d : DataMem} {a : BitVec 64} {k : Nat} (h : WordAt d a k 0)
    (h1 : d.get? (a + BitVec.ofNat 64 k) = some 0) : WordAt d a (k + 1) 0 :=
  wordAt_zero_iff.mpr fun i hi ↦ by
    by_cases hik : i < k
    · exact wordAt_zero_iff.mp h i hik
    · obtain rfl : i = k := by omega
      exact h1

/-- **C12.13: a published dispatch's wait, then the release of its locks.** -/
theorem joinedDispatchReleaseAt_holds [Host] {code : List Directive} {K : DispSite}
    (D : DispCode code K) (k n S : Nat) (c : DispCtx) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (before : DataMem) (m : MachineData) (o : MachineState)
    (offs : List Nat) (kn : List (Reg64 × Nat)) (priv : BitVec 64 → Prop)
    (J : MachineState → Prop) (μ : MachineState → Nat) (out : BitVec 64) (expected : List UInt8) :
    joinedDispatchReleaseAt D k n S c σ lines before m o offs kn priv J μ out expected := by
  unfold joinedDispatchReleaseAt joinedDispatchRelease
  intro hstat p wp T job lock w f ctx tb result region post hp hbu hud _ _ _ hitE hd hready hpre hrdi hcellE hrt htls
    hloc hthere hroom hjoin hwfm hit1 hitW hlockW hout hopen hok hret hJ hkn hc hle hinstr htab hsafe
  have hT : 2 ≤ T := hthere.two
  have hpp : PoolPre p wp T c.X.it c.X.cell σ before := by
    have := hready.1.2.1 hT
    rwa [← hitE] at this
  have hnpb : NoPanic before := hready.1.2.2.2.2.2.2.2.2
  have hnw : NoWrap p poolBytes := hjoin.nw
  -- The site's wait, then the pool's one contract to its end.
  have hf : Quiet.Frag f (k + K.back) := Quiet.Frag.of_placed hp K.back (w + 1)
  have hqw := Quiet.quietWait_of (K := ctx) hf hok hJ hkn hret hc
  have hstops : StopsOk (fun _ : MachineState ↦ False) := ⟨fun _ h ↦ h.elim, .inl fun _ h ↦ h.elim⟩
  have hrun := hd T job 0 σ c.X.tbs lines post ctx.Slot (Host.addrOf (k + K.back + w)) priv J
    (Quiet.Inv ctx (k + K.back) tb) (fun _ _ ↦ False) μ wp o m hpre hcellE hrt htls hready.2.1 hloc hthere hroom
    (by rw [hrdi]; exact hjoin.entry) (by rw [hrdi]; exact hjoin.exited) hopen (by rw [hrdi]; exact hqw) (fun _ ↦ hstops) hsafe
  refine hrun.1.mono fun u hu ↦ ?_
  rcases hu with hfalse | ⟨hpcu, hIu, ⟨j, hj, hwj⟩, γ, hγ⟩
  · exact hfalse.elim fun _ h ↦ h.2.elim
  obtain ⟨hres, hrtu, hthr, ⟨ls, htlsu, hoffu⟩, hmapu, hkeep, hfix, hwok, hidsu, hlivep, hthrl⟩ := hγ
  rw [hrdi] at hwj
  have hpcu' : u.pc = Host.addrOf (k + D.un) := by
    rw [hpcu, show k + K.back + w = k + D.un by omega]
  -- The `Pool`'s words at the end of the wait are the call's view's.
  have keepW : ∀ {a v : Nat} (b : Nat), a + b ≤ poolBytes →
      (∀ i < b, ¬ (128 ≤ a + i ∧ a + i < 136) ∧ ¬ (256 ≤ a + i ∧ a + i < 264) ∧ ¬ (384 ≤ a + i ∧ a + i < 392)) →
      WordAt m.dmem (p + BitVec.ofNat 64 a) b v → WordAt u.data.dmem (p + BitVec.ofNat 64 a) b v :=
    fun b hab hoff hw ↦ LocalJob.wordAt_congr hw fun i hi ↦ by
      rw [addr_add]
      obtain ⟨h1, h2, h3⟩ := hoff i hi
      exact hkeep _ (.inr (.inr (.inr (pool_keep hnw (by omega) h1 h2 h3))))
  have hlu : WordAt u.data.dmem lock 4 1 := keepW 4 (by decide) (fun i hi ↦ by
    simp only [poolDispatchLock]; omega) hjoin.lock
  have hpoisu : WordAt u.data.dmem (p + BitVec.ofNat 64 540) 1 0 := keepW 1 (by decide) (fun i hi ↦ by omega) hjoin.poison
  have hpl5u : WordAt u.data.dmem (p + BitVec.ofNat 64 poolPanicLock) 5 0 := keepW 5 (by decide) (fun i hi ↦ by
    simp only [poolPanicLock]; omega) hjoin.panicLock
  have hpayu : WordAt u.data.dmem (p + BitVec.ofNat 64 poolPanicPayload) 8 0 := keepW 8 (by decide) (fun i hi ↦ by
    simp only [poolPanicPayload]; omega) hjoin.payload
  have harr := hthere.array
  rw [hrdi] at harr
  have hwpu : WordAt u.data.dmem (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat := keepW 8 (by decide) (fun i hi ↦ by
    simp only [poolWorkers]; omega) harr.1
  have hlenu : WordAt u.data.dmem (p + BitVec.ofNat 64 poolWorkersLen) 8 T := keepW 8 (by decide) (fun i hi ↦ by
    simp only [poolWorkersLen]; omega) harr.2
  have hitu : WordAt u.data.dmem c.X.it 1 1 := LocalJob.wordAt_congr hit1 fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero]
    exact hkeep _ (.inr (.inr (.inl rfl)))
  have hitWu : K.itRegs = [] → WordAt u.data.dmem (c.base + BitVec.ofNat 64 K.itO) 8 c.X.it.toNat := fun h ↦
    LocalJob.wordAt_congr (hitW h) fun i hi ↦ hkeep _ (.inl ⟨h, inRange_add hi⟩)
  have hlockWu : D.lk = true → WordAt u.data.dmem (c.base + BitVec.ofNat 64 D.lockO) 8 lock.toNat := fun h ↦
    LocalJob.wordAt_congr (hlockW h) fun i hi ↦ hkeep _ (.inr (.inl ⟨h, inRange_add hi⟩))
  have hnpu : NoPanic u.data.dmem := LocalJob.wordAt_congr hnpb fun i hi ↦ hfix _ (.inr (.inl (inRange_add hi)))
  -- The release's environment is well formed at the end of the wait: its regions stayed mapped.
  have hwfu : (unEnv K c p u.data).WFRo := unEnv_wfRo hwfm hmapu
  -- The table's state at the end of the wait.
  obtain ⟨x, hx, hxw, t, hsat⟩ := Quiet.Inv.out hf hIu hpcu hle hinstr
  have hx' : (w, x.2) ∈ tb := by
    obtain ⟨x1, x2⟩ := x
    simp only at hxw
    subst hxw
    exact hx
  obtain ⟨hrspu, hpRu, hitRu, hlockRu⟩ := htab x.2 hx' t u.data hsat
  have hU := unlock_gen (fun _ ↦ True) hp D.wU D.okU hwfu hpcu' hrspu hpRu hitWu hitRu hlockWu hlockRu hlu
    (wordAt_zero_take hpl5u (by decide)) (by rw [← addr_add]; exact wordAt_zero_drop hpl5u (by decide)) hpayu hnpu
    fun _ _ _ _ _ _ ↦ trivial
  refine ⟨hpcu', hlu, hitu, j, hj, hwj, γ.rt, ls, hres, ?_⟩
  refine hU.mono fun st' ⟨hpc', hrsp', hdf', _, hkept', hit0', hsame', hpool', hl0', hpl0', hpay0'⟩ ↦ ?_
  -- What the release keeps.
  have hpk : ∀ (a : Nat) {b v : Nat}, a + b ≤ poolBytes →
      (∀ i < b, ¬ ((536 ≤ a + i ∧ a + i < 540) ∨ (544 ≤ a + i ∧ a + i < 548) ∨ (552 ≤ a + i ∧ a + i < 560))) →
      WordAt u.data.dmem (p + BitVec.ofNat 64 a) b v → WordAt st'.data.dmem (p + BitVec.ofNat 64 a) b v :=
    fun a b v hab hoff hw ↦ LocalJob.wordAt_congr hw fun i hi ↦ by
      rw [addr_add]
      exact hpool' (a + i) (by omega) (hoff i hi)
  have hwj' : Waited p j st'.data.dmem :=
    ⟨hpk poolEntry (by decide) (fun i hi ↦ by simp only [poolEntry]; omega) hwj.1,
      hpk poolExited (by decide) (fun i hi ↦ by simp only [poolExited]; omega) hwj.2⟩
  have hW : SameOutside u.data.dmem st'.data.dmem (fun q ↦ q = c.X.it ∨ InRange p poolBytes q) :=
    fun q hq ↦ hsame' q (fun h ↦ hq (.inl h)) fun h ↦ hq (.inr h)
  have hrt' : RtAt c.rt γ.rt st'.data.dmem := RtAt.of_same hrtu hkept' hW (fun q hq ↦ (hoffu q hq).1)
    fun l hl i hi hq ↦ (hoffu _ hq).2.1 l hl i hi (by simp [InRange])
  have htls' : TlsScratch γ.rt T c.X.tbs c.X.off ls st'.data.dmem :=
    LibcWitness.tlsScratch_congr htlsu hkept' fun i hi q hq ↦ hW q fun h ↦ (hoffu q h).2.2 i hi (.inl hq)
  -- `IN_TASK` and the `Pool` are off the dispatch's fixed bytes.
  have hgpcNw := hwfm.noWrap 3 _ _ (by rw [unEnv_regions]; rfl)
  have hitGpc := hwfm.disjointOf 1 3 _ _ _ _ (by rw [unEnv_roRegions]; decide) (by decide)
    (by rw [unEnv_regions]; rfl) (by rw [unEnv_regions]; rfl)
  have hwpNw : NoWrap wp (workerBytes * T) := hpp.pool.2.2.2.2.2.2.2.2.2.2.1
  have hpw := hpp.workers
  unfold NoWrap at hnw hwpNw
  unfold Apart at hpw
  have hfixW : ∀ q, PoolFixed T wp c.X.cell q → ¬ (q = c.X.it ∨ InRange p poolBytes q) := by
    rintro q (hq | hq | ⟨-, hq⟩) (rfl | hq')
    · exact hstat hq
    · exact (hpp.statics q ⟨hT, .inl hq'⟩).1 hq
    · have := inRange_toNat hgpcNw hq
      omega
    · exact (hpp.statics q ⟨hT, .inl hq'⟩).2 hq
    · refine hpp.itApart ⟨hT, .inr (.inl ?_)⟩
      unfold InRange at hq ⊢
      unfold workerBytes at *
      omega
    · have h1 := inRange_toNat (show wp.toNat + workerBytes ≤ 2 ^ 64 by unfold workerBytes at *; omega) hq
      have h2 := inRange_toNat hnw hq'
      unfold workerBytes poolBytes at *
      omega
  have hpw' : 2 ≤ T → PoolWords p wp T st'.data.dmem := fun _ ↦
    ⟨wordAt_zero_snoc hl0' (by
        rw [← (wordAt_zero_iff.mp hpoisu 0 (by decide)), BitVec.add_zero, addr_add]
        exact hpool' 540 (by decide) (by decide)),
      wordAt_zero_snoc hpl0' (by
        rw [addr_add, hpool' _ (by decide) (by decide), ← addr_add]
        exact wordAt_zero_iff.mp hpl5u 4 (by decide)),
      hpay0', hpk poolWorkers (by decide) (fun i hi ↦ by simp only [poolWorkers]; omega) hwpu,
      hpk poolWorkersLen (by decide) (fun i hi ↦ by simp only [poolWorkersLen]; omega) hlenu,
      ⟨entryClosed + j, by omega, hwj'.1⟩⟩
  have hag : ∀ q, PoolFixed T wp c.X.cell q → st'.data.dmem.get? q = before.get? q := fun q hq ↦
    (hW q (hfixW q hq)).trans (hfix q hq)
  have harrW : ∀ q, InRange wp (workerBytes * T) q → ¬ (q = c.X.it ∨ InRange p poolBytes q) := by
    rintro q hq (rfl | hq')
    · exact hpp.itApart ⟨hT, .inr (.inl hq)⟩
    · have h1 := inRange_toNat hwpNw hq
      have h2 := inRange_toNat hnw hq'
      omega
  have hwk : 2 ≤ T → Woken T wp σ.thr before st'.data.dmem := fun _ ↦
    hwok.trans (Woken.of_kept fun q hq ↦ hW q (harrW q hq))
  -- A worker's `WORKER_ID` is not `IN_TASK` (what the threads may write is off it) and in no live block, as the `Pool` is.
  have hidW : ∀ q, IdMem T c.X.tbs q → ¬ (q = c.X.it ∨ InRange p poolBytes q) := by
    rintro q ⟨i, h0, hi, hin⟩ (rfl | hq)
    · rw [hitE] at hin
      exact (hready.2.2.2.1 hT).1 (.inr ⟨i, h0, hi, hin⟩)
    · exact (hready.1.2.2.2.1 i hi).2.2.2.2.2.2 q (.inr (.inl hin)) _ (hready.1.2.2.2.2.2.2.1 hT).1 hq
  have hids : WorkerIdsSet T wp c.X.tbs before → WorkerIdsSet T wp c.X.tbs st'.data.dmem := fun hw ↦
    (hidsu hw).of_same (fun _ q hq ↦ hW q (harrW q hq)) fun q hq ↦ hW q (hidW q hq)
  have hready' := ProverAsm.Runtime.PoolReady.carry hready hthr hrt'.2.1 hrt'.2.2 htls' hlivep hthrl hpw' hag hwk hids
  -- The results stay, and late activity leaves them.
  have hout' : ∀ i < expected.length, ¬ (out + BitVec.ofNat 64 i = c.X.it ∨ InRange p poolBytes (out + BitVec.ofNat 64 i)) :=
    fun i hi h ↦ h.elim (hout _ (inRange_add hi)).1 (hout _ (inRange_add hi)).2
  have hres' : BytesAt st'.data.dmem out expected :=
    bytesAt_congr hres.1 fun i hi ↦ hW _ (hout' i hi)
  refine ⟨hpc', hrsp', hdf'.trans hsat.df, hwj', wordAt_zero_iff.mpr fun i hi ↦ ?_, hl0', hpl0', hpay0', hthr, hrt',
    hready', ⟨hres', hres.2⟩, fun σ'' d'' hL ↦ bytesAt_congr hres' fun i hi ↦ hL.same _ ?_⟩
  · obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero]
    exact hit0'
  · have hq := inRange_add (a := out) hi
    rintro (h | h | h)
    · exact (hres.2 _ hq).2 h
    · exact (hres.2 _ hq).1 h
    · rw [hres' i hi] at h
      cases h

#guard_axioms joinedDispatchReleaseAt_holds

end

end ProverFVDraft.Runtime
