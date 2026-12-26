module

public import ProverX64V3Clmul.Runtime.DispKit.View
public import ProverX64V3Clmul.Runtime.DispKit.Join
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# Inline pool dispatches: from the end of the site's wait to the dispatch's end (x86-64)

Where the site's wait for the workers ends (`AtOutK`), the pool's contract gives the job's result, the pool's counts (`Waited`)
and what the pool's threads wrote when they started late (`LateFree`, `Woken`). The site still holds the dispatch lock and
`IN_TASK`. `release_step` takes it from there through the locks' release to the dispatch's end (`AtDoneK`).
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (PubBytes Statics)
open ProverX64V3Clmul.Trace (apart_of_not_inRange apart_symm)

@[expose] public section

section
variable [Host]

/-- **Where the site's wait ends** (`un`), against the opening state `o` and the view `m`: the registers `pR` and `kr` as at `o`; the
wait over; the job's result (`Val`) and the runtime's step from the view to this memory, which changed only in `drain`'s
stack, the `Pool`'s counter and counts, the output's bytes `Bf`, the runtime's memory, and where late starts write. -/
structure AtOutK (k : Nat) (c : DispCtx) (pR : Reg64) (kr : List Reg64) (un Sd : Nat) (σc : RtState)
    (lines : Nat → BitVec 64 × Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (o m : MachineData) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + un)
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  regs : ∀ r ∈ pR :: kr, reg st.data r = reg o r
  waited : ∃ j, Waited c.X.p j st.data.dmem
  kept : KeptOff (RtMem σc c.X.T lines m.dmem) m.dmem st.data.dmem
  step : RtStep c.rt c.X.T c.X.tbs c.X.off σc lines σ' lines' m st.data
  same : SameOutside m.dmem st.data.dmem (fun q ↦ scratch m (Sd + drainFrame) q ∨
    InRange (c.X.p + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts c.X.p q ∨ Bf q ∨ RtMem σc c.X.T lines m.dmem q ∨
      LateFree σc c.X.wp c.X.T c.X.tbs q)
  woken : Woken c.X.T c.X.wp σc.thr m.dmem st.data.dmem
  val : Val σc lines σ' lines' m st.data

/-- **The pool's part of a dispatch**: from the opening store, for the view `m` of `drain`'s entry, the machine reaches a
stop in `Stp` or the end of the site's wait with the job's result (`AtOutK`). `OpenCode.run_of_drain` gives it from the pool's contract. -/
def PoolRun {code : List Directive} {K : DispSite} {rs : List (Reg64 × Sym)} {pool : Nat} (Stp : MachineState → Prop)
    (D : OpenCode code K rs pool) (k : Nat) (c : DispCtx) (n Sd : Nat) (σc : RtState) (lines : Nat → BitVec 64 × Nat)
    (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop)
    (d0 : MachineData) : Prop :=
  ∀ v o m, AtOpenK K k c D.pR D.kr D.op n d0 v o → (∀ r ∈ K.callRegs, reg o.data r.1 = r.2.eval c d0) →
    ViewOf c (Host.addrOf (k + K.back)) o.data m →
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ σ' lines', AtOutK k c D.pR D.kr D.un Sd σc lines Bf Val o.data m σ' lines' st) o

end

end

public section

/-- **The pool between two dispatches, with workers that started since** (`Woken`), from the pool `d0` before the publication: as
`PoolAt.of_join`, the workers' array `Woken` in place of unchanged. -/
theorem poolAt_woken [Kraken.Labels] {p wp : BitVec 64} {T : Nat} {thr : Nat → BitVec 64} {d0 d : DataMem}
    (hp : PoolAt p wp T d0)
    (hk : ∀ q, InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨ PoolMem p wp T d0 q → (d0.get? q).isSome → (d.get? q).isSome)
    (hrec : ∀ i, 0 < i → i < T → ∀ q, InRange (thr i) threadBytes q → (d.get? q).isSome)
    (hag : ∀ i < poolBytes, ¬ OpenOff i → ¬ (256 ≤ i ∧ i < 264) → 8 ≤ i → ¬ UnlockOff i →
      d.get? (p + BitVec.ofNat 64 i) = d0.get? (p + BitVec.ofNat 64 i))
    (hw : Woken T wp thr d0 d) (h0 : ∀ i < workerBytes, d.get? (wp + BitVec.ofNat 64 i) = d0.get? (wp + BitVec.ofNat 64 i))
    (hst : ∀ q, Statics q → d.get? q = d0.get? q)
    (hl : WordAt d (p + BitVec.ofNat 64 poolDispatchLock) 4 0)
    (hpl : WordAt d (p + BitVec.ofNat 64 poolPanicLock) 4 0)
    (hpay : WordAt d (p + BitVec.ofNat 64 poolPanicPayload) 8 0) : PoolAt p wp T d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11, h12, h13⟩ := hp
  have hS : ∀ {a : BitVec 64} {n v : Nat}, (∀ i < n, Statics (a + BitVec.ofNat 64 i)) → WordAt d0 a n v → WordAt d a n v :=
    fun ha hw ↦ hw.of_agree fun i hi ↦ hst _ (ha i hi)
  have hP : ∀ {a v : Nat}, 560 ≤ a → a + 8 ≤ poolBytes → WordAt d0 (p + BitVec.ofNat 64 a) 8 v →
      WordAt d (p + BitVec.ofNat 64 a) 8 v := fun h1 h2 hw ↦ hw.of_agree fun i hi ↦ by
    rw [add_add_ofNat]
    exact hag _ (by omega) (by unfold OpenOff; omega) (by omega) (by omega) (by unfold UnlockOff; omega)
  -- each lock's poison byte is kept
  have hpo : ∀ {a : Nat}, a = 536 ∨ a = 544 → WordAt d0 (p + BitVec.ofNat 64 a) 5 0 → WordAt d (p + BitVec.ofNat 64 a) 4 0 →
      WordAt d (p + BitVec.ofNat 64 a) 5 0 := fun {a} ha h5 h4 ↦ by
    have hb := ProverX64V3Clmul.Runtime.WordAt.zero_sub h5 (o := 4) (m := 1) (by decide)
    refine ProverX64V3Clmul.Runtime.WordAt.zero_append h4 (hb.of_agree fun i hi ↦ ?_)
    obtain rfl : i = 0 := by omega
    rw [add_add_ofNat, add_add_ofNat]
    exact hag _ (by unfold poolBytes; omega) (by unfold OpenOff; omega) (by omega) (by omega) (by unfold UnlockOff; omega)
  refine ⟨hS (fun i hi ↦ .inr (.inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) (by unfold poolStaticBytes; omega)))) h1,
    hS (fun i hi ↦ .inr (.inl (by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
      exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by unfold poolStaticBytes; omega)))) h2,
    fun i hi ↦ hk _ (.inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)) (h3 i hi), h4,
    hpo (.inl rfl) h5 hl, hpo (.inr rfl) h6 hpl, hpay, hP (by decide) (by decide) h8, hP (by decide) (by decide) h9,
    fun i hi ↦ hk _ (.inr (.inl ?_)) (h10 i hi), h11, fun q hq ↦ ?_,
    hS (fun i hi ↦ .inr (.inr (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))) h13⟩
  · unfold NoWrap at h11
    unfold InRange
    bv_omega
  · obtain ⟨hT, hq | hq | ⟨i, hi, hon, hq⟩⟩ := hq
    · exact hk q (.inl hq) (h12 q ⟨hT, .inl hq⟩)
    · exact hk q (.inr (.inl hq)) (h12 q ⟨hT, .inr (.inl hq)⟩)
    · have key : ∀ {i}, i < T → WordAt d0 (onceAddr wp i) 4 0 → threadOf d wp i = threadOf d0 wp i →
          InRange (parkerOf d wp i) 4 q → (d.get? q).isSome := fun {i} hi h e hq ↦ by
        have hm : PoolMem p wp T d0 q := ⟨hT, .inr (.inr ⟨i, hi, h, by
          have e' : parkerOf d wp i = parkerOf d0 wp i := by
            show threadOf d wp i + _ = threadOf d0 wp i + _; rw [e]
          show InRange (parkerOf d0 wp i) 4 q
          rw [← e']; exact hq⟩)⟩
        exact hk q (.inr (.inr hm)) (h12 q hm)
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · refine key hi (WordAt.of_agree hon fun j hj ↦ ?_) (congrArg _ (wordOf_congr fun j hj ↦ ?_)) hq
        · unfold onceAddr
          rw [add_add_ofNat]
          exact (h0 _ (by unfold workerOnce workerBytes; omega)).symm
        · rw [add_add_ofNat]
          exact h0 _ (by unfold workerBytes; omega)
      · obtain ⟨w1, w2⟩ := hw i hpos hi
        by_cases h : WordAt d0 (onceAddr wp i) 4 0
        · exact key hi h (w1 h).2 hq
        · have := prk_rec (d := d) (wp := wp) (i := i) hq
          rw [w2 h hon] at this
          exact hrec i hpos hi q this

variable [Host] {code : List Directive} {K : DispSite} {rs : List (Reg64 × Sym)} {k : Nat} {c : DispCtx}
  {lines : Nat → BitVec 64 × Nat} {σc : RtState} {n : Nat} {sh : MachineState}

/-- **The locks' release**: from the end of the site's wait to the dispatch's end. -/
theorem release_step {pool : Nat} (D : OpenCode code K rs pool) (hp : Placed code k) (hh : AtHeadK K k c σc lines n sh)
    (H : HeadThere K c σc lines sh.data) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) {Bf : BitVec 64 → Prop}
    (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines sh.data.dmem q)
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop}
    {v : Reg64 → BitVec 64} {o : MachineState} (ho : AtOpenK K k c D.pR D.kr D.op n sh.data v o)
    (hcr : ∀ r ∈ K.callRegs, reg o.data r.1 = r.2.eval c sh.data) {back : Int64} {m : MachineData}
    (hv : ViewOf c back o.data m) {σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {st : MachineState}
    (h : AtOutK k c D.pR D.kr D.un Sd σc lines Bf Val o.data m σ' lines' st) :
    Eventually (step1 Host.exe) (AtDoneK K k c σc lines Bf Val sh.data σ' lines') st := by
  have hI := hh.inv
  have hT := ho.T2
  have PP := hI.pool hT
  have hpa := PP.pool
  have hf := hI.fr
  have := hf.lo; have := hf.top; have := hf.f16; have := hf.S8
  have hpnw := (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).2
  have hsl8 : ∀ s ∈ K.slots, 16 ≤ s.1 ∧ s.1 + s.2.1 ≤ (K.fsz - 8) ∧ 0 < s.2.1 ∧ s.2.1 ≤ 8 := fun s hs ↦
    of_decide_eq_true (List.all_eq_true.mp D.okSl s hs)
  have hPm : ∀ i < poolBytes, InRange c.X.p poolBytes (c.X.p + BitVec.ofNat 64 i) := fun i hi ↦
    ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
  have hGS : ∀ i < 8, Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inr (.inr (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))
  have hS0 : ∀ q, InRange c.base K.fsz q → ¬ c.X.Shared lines sh.data.dmem q := fun q hq ↦ hI.stackX q (hf.frame_stk hq)
  have hret : ∀ q, InRange (c.base + 8#64) 8 q → InRange c.base 16 q := fun q hq ↦ by
    unfold InRange at hq ⊢
    bv_omega
  have hretP : ∀ q, InRange (c.base + 8#64) 8 q → ¬ InRange c.X.p poolBytes q := fun q hq hin ↦
    hS0 q (low_frame hf (hret q hq)) (.inl (.inl ⟨hT, hT, .inl hin⟩))
  have harrIn : ∀ {i a : Nat}, i < c.X.T → a < workerBytes →
      InRange c.X.wp (workerBytes * c.X.T) (c.X.wp + BitVec.ofNat 64 (workerBytes * i + a)) := fun {i a} hi ha ↦ by
    have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
    have h2 := (ProverX64V3Clmul.Runtime.PoolAt.array hpa).2
    unfold NoWrap at h2
    rw [Nat.mul_succ] at h1
    refine ProverX64V3Clmul.Runtime.inRange_add ?_ (by omega)
    unfold workerBytes at *
    omega
  have hentIn : ∀ {i q}, i < c.X.T → InRange (c.X.wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q →
      InRange c.X.wp (workerBytes * c.X.T) q := fun hi hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    rw [add_add_ofNat]
    exact harrIn hi hj
  -- what late starts write is off the call's stack, the `Pool` and the statics
  have late : ∀ q, LateFree σc c.X.wp c.X.T c.X.tbs q → ¬ K.Stk c q ∧ ¬ InRange c.X.p poolBytes q ∧ ¬ Statics q ∧
      q ≠ c.X.it := fun q hq ↦ by
    rcases hq with hq | ⟨i, -, hi, hq⟩
    · obtain ⟨l1, -, l3, l4⟩ := H.late hT q hq
      exact ⟨(H.thr q (.inl hq)).2.1, l1, fun h ↦ h.elim (fun h ↦ l3 (.inl h)) fun h ↦ h.elim (fun h ↦ l3 (.inr (.inl h))) l4,
        (H.thr q (.inl hq)).2.2⟩
    · have ha := hentIn hi hq
      refine ⟨fun hs ↦ hI.stackX q hs (.inl (.inl ⟨hT, hT, .inr (.inl ha)⟩)), fun hin ↦
        ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers hpnw
          (ProverX64V3Clmul.Runtime.PoolAt.array hpa).2 ha hin, PP.not_statics ⟨hT, .inr (.inl ha)⟩, fun e ↦ ?_⟩
      exact PP.itApart ⟨hT, .inr (.inl (e ▸ ha))⟩
  -- a byte of the call's stack and a fixed byte: none the runtime could change
  have nrt : ∀ q, K.Stk c q ∨ c.X.Fixed sh.data.dmem q → ¬ RtMem σc c.X.T lines m.dmem q := by
    rintro q (hq | hq) (h | h | ⟨i, hi, hin⟩)
    · exact hI.stkOwn q hq h
    · exact not_isNone_of_isSome (hv.mapped ho (hI.stkMapped q hq)) h
    · exact hI.stackX q hq (.inl (.inr (.inr ⟨i, hi, hin⟩)))
    · exact (hI.own q (DispPool.shared_of_fixed hq)).1 h
    · exact not_isNone_of_isSome (hv.mapped ho (hI.mapped q (DispPool.shared_of_fixed hq))) h
    · exact hI.linesApart i hi q hin hq
  have cnt : ∀ {q}, InRange (c.X.p + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts c.X.p q → InRange c.X.p poolBytes q := fun h ↦
    h.elim counter_pool counts_pool
  have low : ∀ q, scratch m (Sd + drainFrame) q → InRange c.base 16 q ∨ InRange c.lo (c.S - 8) q := fun q hq ↦
    callee_low hf hv.rsp hSd hq
  -- memory from the view to here: a fixed byte, a frame byte from `16`
  have fixS : ∀ {q}, c.X.Fixed sh.data.dmem q → ¬ (InRange (c.X.p + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts c.X.p q) →
      ¬ LateFree σc c.X.wp c.X.T c.X.tbs q → st.data.dmem.get? q = m.dmem.get? q := fun {q} hq h1 h2 ↦
    h.same q fun hx ↦ by
      rcases hx with hx | hx | hx | hx | hx | hx
      · exact hI.stackX q ((low q hx).elim (fun h ↦ hf.frame_stk (low_frame hf h)) fun h ↦ (hf.out_stack h).1)
          (DispPool.shared_of_fixed hq)
      · exact h1 (.inl hx)
      · exact h1 (.inr hx)
      · exact (hBf q hx).2 (DispPool.shared_of_fixed hq)
      · exact nrt q (.inr hq) hx
      · exact h2 hx
  have frS : ∀ {a : Nat}, 16 ≤ a → a < K.fsz →
      st.data.dmem.get? (c.base + BitVec.ofNat 64 a) = m.dmem.get? (c.base + BitVec.ofNat 64 a) := fun {a} h16 ha ↦ by
    obtain ⟨f1, f2, f3⟩ := frame_hi hf h16 ha
    refine h.same _ fun hx ↦ ?_
    rcases hx with hx | hx | hx | hx | hx | hx
    · exact (low _ hx).elim f2 f3
    · exact hI.stackX _ f1 (.inl (.inl ⟨hT, hT, .inl (cnt (.inl hx))⟩))
    · exact hI.stackX _ f1 (.inl (.inl ⟨hT, hT, .inl (cnt (.inr hx))⟩))
    · exact (hBf _ hx).1 f1
    · exact nrt _ (.inl f1) hx
    · exact (late _ hx).1 f1
  have frV : ∀ {a : Nat}, 16 ≤ a → a < K.fsz →
      m.dmem.get? (c.base + BitVec.ofNat 64 a) = o.data.dmem.get? (c.base + BitVec.ofNat 64 a) := fun {a} h16 ha ↦ by
    obtain ⟨f1, f2, -⟩ := frame_hi hf h16 ha
    have np : ∀ {b}, b + 8 ≤ poolBytes → ¬ InRange (c.X.p + BitVec.ofNat 64 b) 8 (c.base + BitVec.ofNat 64 a) := fun hb h' ↦ by
      obtain ⟨j, hj, e⟩ := eq_add_of_inRange h'
      rw [add_add_ofNat] at e
      exact hI.stackX _ f1 (.inl (.inl ⟨hT, hT, .inl (e ▸ hPm _ (by omega))⟩))
    exact hv.same _ (fun h' ↦ f2 (hret _ h')) (fun h' ↦ np (b := 0) (by decide) (by simpa using h')) (np (b := poolEntry) (by decide))
  -- the `Pool` off the words that move
  have poolV : ∀ {i}, i < poolBytes → 8 ≤ i → i < 256 ∨ 264 ≤ i → i < 128 ∨ 136 ≤ i → i < 384 ∨ 392 ≤ i →
      st.data.dmem.get? (c.X.p + BitVec.ofNat 64 i) = o.data.dmem.get? (c.X.p + BitVec.ofNat 64 i) := fun {i} hi h8 h1 h2 h3 ↦ by
    refine (fixS (.inl ⟨hT, hT, .inl (hPm i hi)⟩) (fun h' ↦ h'.elim (not_counter hpnw hi h2) fun h' ↦ ?_)
      fun h' ↦ (late _ h').2.1 (hPm i hi)).trans (hv.pool hretP hpnw hi h8 h1)
    unfold NoWrap poolBytes at hpnw
    unfold poolBytes at hi
    unfold Counts InRange poolEntry poolExited at h'
    bv_omega
  have hPW : ∀ {a w x : Nat}, 536 ≤ a → a + w ≤ poolBytes → WordAt o.data.dmem (c.X.p + BitVec.ofNat 64 a) w x →
      WordAt st.data.dmem (c.X.p + BitVec.ofNat 64 a) w x := fun h1 h2 hw ↦ hw.of_agree fun j hj ↦ by
    rw [add_add_ofNat]
    exact poolV (by omega) (by omega) (.inr (by omega)) (.inr (by omega)) (.inr (by omega))
  have hPO : ∀ {a w x : Nat}, 540 ≤ a → a + w ≤ poolBytes → WordAt sh.data.dmem (c.X.p + BitVec.ofNat 64 a) w x →
      WordAt o.data.dmem (c.X.p + BitVec.ofNat 64 a) w x := fun h1 h2 hw ↦ hw.of_agree fun j hj ↦ by
    rw [add_add_ofNat]
    exact ho.mem.pool _ (by omega) (by unfold OpenOff; omega)
  have hstat : ∀ {q}, Statics q → st.data.dmem.get? q = sh.data.dmem.get? q := fun {q} hq ↦ by
    obtain ⟨-, b, e⟩ := statics_shared hI hT hq
    refine (fixS (.inr (.inr (.inl hq))) (fun h' ↦ PP.not_statics ⟨hT, .inl (cnt h')⟩ hq) fun h' ↦ (late q h').2.2.1 hq).trans
      (hv.old hI ho (fun hs ↦ hI.stackX q hs (.inr (.inl hq))) (fun h ↦ b ⟨hT, h⟩) e)
  have hslot : ∀ s ∈ K.slots, WordAt st.data.dmem (c.base + BitVec.ofNat 64 s.1) s.2.1 (s.2.2.eval c sh.data).toNat :=
    fun s hs ↦ (ho.mem.keep.slots s hs).of_agree fun i hi ↦ by
      have := hsl8 s hs
      rw [add_add_ofNat]
      exact (frS (by omega) (by omega)).trans (frV (by omega) (by omega))
  have hslot8 : ∀ s ∈ K.slots, s.2.1 = 8 →
      WordAt st.data.dmem (c.base + BitVec.ofNat 64 s.1) 8 (s.2.2.eval c sh.data).toNat := fun s hs h8 ↦ by
    have := hslot s hs
    rwa [h8] at this
  have hfrF : ∀ a, frameFree K a 8 = true → ∀ i < 8,
      st.data.dmem.get? (c.base + BitVec.ofNat 64 (a + i)) = sh.data.dmem.get? (c.base + BitVec.ofNat 64 (a + i)) := fun a ha i hi ↦ by
    have hf' := ha
    simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq] at hf'
    exact ((frS (by omega) (by omega)).trans (frV (by omega) (by omega))).trans
      (frame_same hI ho.mem.keep (by omega) (by omega) (offSlots_of_free hf D.okSl ha hi))
  have hitW : K.itRegs = [] → WordAt st.data.dmem (c.base + BitVec.ofNat 64 K.itO) 8 c.X.it.toNat := fun hR ↦ by
    have hit := D.okIt
    simp only [itOk, hR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with hs | ⟨hf, hnh⟩
    · have h' := hslot8 _ hs rfl
      simp only [DVal.eval] at h'
      exact h'
    · refine (((hh.itW.resolve_left hnh).resolve_left (not_mem_slots_of_free hf)).resolve_right
        (· hR)).of_agree fun i hi ↦ ?_
      rw [add_add_ofNat]
      exact hfrF _ hf i hi
  have hkn : ∀ x w, knDrain K D.kr x w = true → reg st.data x = w.eval c sh.data := fun x w hx ↦ by
    simp only [knDrain, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hx
    obtain ⟨⟨q, hq, hq1, hq2⟩, y, hy, hyx⟩ := hx
    subst hyx
    have e3 := hcr q hq
    rw [hq1, hq2] at e3
    exact (h.regs y (List.mem_cons_of_mem _ hy)).trans e3
  have hitR : ∀ r ∈ K.itRegs, reg st.data r = c.X.it := fun r hr ↦ by
    have hall : (K.itRegs.all fun x ↦ knDrain K D.kr x .it) = true := by
      have hit := D.okIt
      unfold itOk at hit
      revert hit hr
      cases K.itRegs with
      | nil => intro hr; exact absurd hr List.not_mem_nil
      | cons y l => intro _ hit; exact hit
    exact hkn r .it (List.all_eq_true.mp hall r hr)
  have hlk : D.lk = true → WordAt st.data.dmem (c.base + BitVec.ofNat 64 D.lockO) 8
      (c.X.p + BitVec.ofNat 64 poolDispatchLock).toNat := fun hl ↦ by
    have hs : (D.lockO, 8, DVal.lock) ∈ K.slots := by simpa [hl] using D.okLo
    have h' := hslot8 _ hs rfl
    simp only [DVal.eval] at h'
    exact h'
  have hkd : ∀ q, K.Stk c q ∨ c.X.Fixed sh.data.dmem q → (sh.data.dmem.get? q).isSome → (st.data.dmem.get? q).isSome :=
    fun q hq hm ↦ h.kept q (nrt q hq) (hv.mapped ho hm)
  have hnp : NoPanic st.data.dmem := (ProverX64V3Clmul.Runtime.PoolAt.noPanic hpa).of_agree fun i hi ↦ hstat (hGS i hi)
  have h01 : Apart c.base K.fsz c.X.it 1 := apart_of_not_inRange (by omega) (by decide) fun i hi hin ↦ by
    obtain rfl : i = 0 := by omega
    rw [ProverX64V3Clmul.Trace.add_ofNat_zero] at hin
    exact hS0 _ hin (shared_it rfl)
  have h02 : Apart c.base K.fsz c.X.p poolBytes := apart_of_not_inRange (by omega) (by decide)
    fun i hi hin ↦ hS0 _ hin (.inl (.inl ⟨hT, hT, .inl (hPm i hi)⟩))
  have h03 : Apart c.base K.fsz (addrOf globalPanicCountLabel) 8 := apart_of_not_inRange (by omega)
    (by decide) fun i hi hin ↦ hS0 _ hin (.inr (.inl (hGS i hi)))
  have h12 : Apart c.X.it 1 c.X.p poolBytes := apart_of_not_inRange (by decide) (by decide)
    fun i hi hin ↦ PP.itApart (by
      rw [← ProverX64V3Clmul.Runtime.eq_of_inRange_one hin]; exact ⟨hT, .inl (hPm i hi)⟩)
  have h13 : Apart c.X.it 1 (addrOf globalPanicCountLabel) 8 := apart_of_not_inRange (by decide)
    (by decide) fun i hi hin ↦ hI.pub.itStatics (by
      rw [← ProverX64V3Clmul.Runtime.eq_of_inRange_one hin]; exact hGS i hi)
  have h23 : Apart c.X.p poolBytes (addrOf globalPanicCountLabel) 8 := apart_of_not_inRange
    (by decide) (by decide) fun i hi hin ↦ PP.not_statics ⟨hT, .inl hin⟩ (hGS i hi)
  have hwf : (unEnv K c c.X.p st.data).WFRo :=
    (Env.wf_of (env := unEnv K c c.X.p st.data)
      ⟨⟨fun i hi ↦ hkd _ (.inl (hf.frame_stack hi)) (hI.stkMapped _ (hf.frame_stack hi)), hf.frame_nw⟩,
        ⟨fun i hi ↦ hkd _ (.inr (.inr (.inl (inRange_of_lt _ hi)))) (hI.pub.inTask.1 i hi), by
          unfold NoWrap; have := c.X.it.isLt; omega⟩,
        ⟨fun i hi ↦ hkd _ (.inr (.inl ⟨hT, hT, .inl (hPm i hi)⟩)) ((ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).1 i hi), hpnw⟩,
        ⟨hnp.1, hI.pub.panicNw⟩, trivial⟩
      (by
        refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
          List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩⟩
        · intro e he'; simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
          rcases he' with rfl | rfl | rfl
          · exact h01
          · exact h02
          · exact h03
        · intro e he'; simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
          rcases he' with rfl | rfl
          · exact h12
          · exact h13
        · intro e he'; simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
          subst he'; exact h23)).toWFRo
  obtain ⟨-, -, -, -, -, hpl, hpay, -⟩ := hpa
  have hpl' := hPO (by decide) (by decide) hpl
  refine Eventually.bind (unlock_step (K := K) (d0 := sh.data) hp D.wU D.okU hwf h.pc h.rsp
    ((h.regs _ List.mem_cons_self).trans ho.pool) hitW hitR hlk (fun r hr ↦ hkn r .lock (D.lockR hr).1)
    (hPW (by decide) (by decide) ho.mem.lock)
    (hPW (by decide) (by decide) (by
      have := ProverX64V3Clmul.Runtime.WordAt.zero_sub hpl' (o := 0) (m := 4) (by decide)
      simpa using this))
    (hPW (by decide) (by decide) (by
      have := ProverX64V3Clmul.Runtime.WordAt.zero_sub hpl' (o := 4) (m := 1) (by decide)
      rwa [add_add_ofNat] at this))
    (hPW (by decide) (by decide) (hPO (by decide) (by decide) hpay)) hnp hkn hslot8 hfrF) fun st6 h6 ↦ .done _ ?_
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h6
  have hoff : ∀ {q}, q ≠ c.X.it → ¬ InRange c.X.p poolBytes q → st6.data.dmem.get? q = st.data.dmem.get? q :=
    fun h1 h2 ↦ e7 _ h1 h2
  have hw0 := h.woken
  -- the array at the end: the head's entry of the running thread, the others as `Woken` says
  have arrNP : ∀ {q}, InRange c.X.wp (workerBytes * c.X.T) q → q ≠ c.X.it ∧ ¬ InRange c.X.p poolBytes q := fun {q} hq ↦
    ⟨fun e ↦ PP.itApart ⟨hT, .inr (.inl (e ▸ hq))⟩, fun hin ↦
      ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers hpnw
        (ProverX64V3Clmul.Runtime.PoolAt.array (hI.pool hT).pool).2 hq hin⟩
  have woken6 : Woken c.X.T c.X.wp σc.thr sh.data.dmem st6.data.dmem := by
    have w1 : Woken c.X.T c.X.wp σc.thr sh.data.dmem st.data.dmem :=
      Woken.congr (fun i hi a ha ↦ hv.arr hI ho (harrIn hi (by unfold workerBytes; omega))) hw0
    intro i h0 hi
    have ew : ∀ a < 12, st6.data.dmem.get? (c.X.wp + BitVec.ofNat 64 (workerBytes * i + a)) =
        st.data.dmem.get? (c.X.wp + BitVec.ofNat 64 (workerBytes * i + a)) := fun a ha ↦ by
      have := arrNP (harrIn hi (a := a) (by unfold workerBytes; omega))
      exact hoff this.1 this.2
    have eo : ∀ j < 4, st6.data.dmem.get? (onceAddr c.X.wp i + BitVec.ofNat 64 j) =
        st.data.dmem.get? (onceAddr c.X.wp i + BitVec.ofNat 64 j) := fun j hj ↦ by
      unfold onceAddr
      rw [add_add_ofNat, Nat.add_assoc]
      exact ew _ (by unfold workerOnce; omega)
    have et : threadOf st6.data.dmem c.X.wp i = threadOf st.data.dmem c.X.wp i := by
      unfold threadOf
      refine congrArg _ (wordOf_congr fun j hj ↦ ?_)
      rw [add_add_ofNat]
      exact ew j (by omega)
    obtain ⟨a1, a2⟩ := w1 i h0 hi
    exact ⟨fun hw ↦ ⟨(a1 hw).1.of_agree eo, et.trans (a1 hw).2⟩, fun hw hw' ↦
      et.trans (a2 hw (hw'.of_agree fun j hj ↦ (eo j hj).symm))⟩
  have ent0 : ∀ i < workerBytes, st6.data.dmem.get? (c.X.wp + BitVec.ofNat 64 i) = sh.data.dmem.get? (c.X.wp + BitVec.ofNat 64 i) :=
    fun i hi ↦ by
      have ha := harrIn (i := 0) (a := i) (by omega) hi
      rw [Nat.mul_zero, Nat.zero_add] at ha
      obtain ⟨n1, n2⟩ := arrNP ha
      refine (hoff n1 n2).trans ((fixS (.inl ⟨hT, hT, .inr (.inl ha)⟩) (fun h' ↦ n2 (cnt h')) fun h' ↦ ?_).trans (hv.arr hI ho ha))
      rcases h' with h' | ⟨j, h0, hj, h'⟩
      · exact (H.late hT _ h').2.1 ha
      · have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hj)
        have h2 := (ProverX64V3Clmul.Runtime.PoolAt.array (hI.pool hT).pool).2
        unfold NoWrap workerBytes at h2
        unfold InRange workerBytes at h'
        unfold workerBytes at hi h1
        bv_omega
  have hk1 : Kept sh.data.dmem m.dmem := fun q hq ↦ hv.mapped ho hq
  have hs1 : SameOutside sh.data.dmem m.dmem (PubSet K c sh.data) := fun q hq ↦ by
    by_cases hst : K.Stk c q
    · rw [hf.stk_iff] at hst
      refine absurd ?_ hq
      by_cases hb : q.toNat < c.base.toNat
      · exact .inr (.inr (.inr ((ProverX64V3Clmul.Runtime.inRange_iff (by omega)).2 (by omega))))
      · exact .inr (.inl ((ProverX64V3Clmul.Runtime.inRange_iff (by omega)).2 (by omega)))
    · exact hv.old hI ho hst (fun h ↦ hq (.inr (.inr (.inl ⟨hT, h⟩)))) fun e ↦ hq (.inl e)
  have hfr1 : ∀ q, ¬ DispW K c sh.data q → InRange c.base K.fsz q → m.dmem.get? q = sh.data.dmem.get? q := fun q hq hin ↦ by
    obtain ⟨a, ha, rfl⟩ := eq_add_of_inRange hin
    have h16 : 16 ≤ a := by
      refine Nat.le_of_not_lt fun h ↦ hq (.inr (.inl (inRange_of_lt _ h)))
    exact (frV h16 ha).trans (ho.mem.keep.frame _ hq hin)
  have rt0 : ∀ q, RtMem σc c.X.T lines m.dmem q → RtMem σc c.X.T lines sh.data.dmem q := fun q hq ↦
    hq.imp_right (.imp_left (isNone_of_kept hk1))
  have hs2 : SameOutside m.dmem st.data.dmem (fun q ↦ InRange c.base 16 q ∨ InRange c.lo (c.S - 8) q ∨
      (2 ≤ c.X.T ∧ InRange c.X.p poolBytes q) ∨ Bf q ∨ RtMem σc c.X.T lines m.dmem q ∨ c.Late σc q) := fun q hq ↦
    h.same q fun hx ↦ by
      rcases hx with hx | hx | hx | hx | hx | hx
      · exact (low q hx).elim (fun h ↦ hq (.inl h)) fun h ↦ hq (.inr (.inl h))
      · exact hq (.inr (.inr (.inl ⟨hT, cnt (.inl hx)⟩)))
      · exact hq (.inr (.inr (.inl ⟨hT, cnt (.inr hx)⟩)))
      · exact hq (.inr (.inr (.inr (.inl hx))))
      · exact hq (.inr (.inr (.inr (.inr (.inl hx)))))
      · exact hq (.inr (.inr (.inr (.inr (.inr ⟨hT, hx⟩)))))
  have hs3 : ∀ q, ¬ DispW K c sh.data q → st6.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hoff (fun e ↦ hq (.inl e)) fun hin ↦ hq (.inr (.inr (.inr (.inl ⟨hT, hT, .inl hin⟩))))
  obtain ⟨j, hj, -⟩ := h.waited
  refine ⟨e1, e2, e3.trans h.df, e4, fun s hs ↦ ?_, ⟨fun q hr hm ↦ e5 q (h.kept q (fun h' ↦ hr (rt0 q h')) (hk1 q hm)),
    fun q hq ↦ ?_⟩, m, st.data, h.val, hs3,
    ⟨hk1, hs1, hfr1, h.step, h.kept, hs2, e5, fun q hq ↦ hoff (fun e ↦ hq (.inl e)) fun hin ↦ hq (.inr (.inr (.inl ⟨hT, hT, .inl hin⟩))),
      fun q hq _ ↦ hs3 q hq, fun _ ↦ ⟨?_, entryClosed + j, Nat.le_add_right _ _, hj.of_agree fun i hi ↦ ?_⟩, e6,
      fun _ ↦ ⟨woken6, ent0⟩⟩⟩
  · have hs' := of_decide_eq_true (List.all_eq_true.mp D.okHs s hs)
    refine (hslot s hs').of_agree fun i hi ↦ ?_
    have := hsl8 s hs'
    rw [add_add_ofNat]
    have hst := hf.frame_stack (o := s.1 + i) (by omega)
    exact hoff (fun e ↦ hI.stackX _ hst (shared_it e)) fun hin ↦ hI.stackX _ hst (.inl (.inl ⟨hT, hT, .inl hin⟩))
  · have hnD : ¬ DispW K c sh.data q := fun h ↦ hq (.inl h)
    have e' := hs2 q fun hx ↦ by
      rcases hx with hx | hx | hx | hx | hx | hx
      · exact hnD (.inr (.inl hx))
      · exact hnD (.inr (.inr (.inr (.inr hx))))
      · exact hnD (.inr (.inr (.inr (.inl ⟨hx.1, hx.1, .inl hx.2⟩))))
      · exact hq (.inr (.inl hx))
      · exact hq (.inr (.inr (.inl (rt0 q hx))))
      · exact hq (.inr (.inr (.inr hx)))
    refine (hs3 q hnD).trans (e'.trans ?_)
    by_cases hin : InRange c.base K.fsz q
    · exact hfr1 q hnD hin
    · refine hs1 q fun hx ↦ hnD ?_
      rcases hx with hx | hx | hx | hx
      · exact .inl hx
      · exact absurd hx hin
      · exact .inr (.inr (.inr (.inl hx)))
      · exact .inr (.inr (.inr (.inr hx)))
  · refine poolAt_woken (thr := σc.thr) (hI.pool hT).pool (fun q hq hm ↦ e5 q (hkd q (.inr (.inl ⟨hT, ?_⟩)) hm))
      (fun i h0 hi q hq ↦ ?_) (fun i hi h1 h2 h3 h4 ↦ ?_) woken6 ent0 (fun q hq ↦ ?_) e9 e10 e11
    · exact hq.elim (fun h ↦ ⟨hT, .inl h⟩) fun h ↦ h.elim (fun h ↦ ⟨hT, .inr (.inl h)⟩) id
    · have hb := (H.live.2.2.2 i h0 hi).1
      obtain ⟨o1, -, o3, o4⟩ := live_off hI hb hq
      refine e5 q (h.kept q ?_ (hv.mapped ho o3))
      rintro (h' | h' | ⟨w, hw, h'⟩)
      · exact o1 h'
      · exact not_isNone_of_isSome (hv.mapped ho o3) h'
      · have hl := (hI.tls w hw).2.1 (line_pos h')
        exact apart_off (live_apart hI.rt.2.1.2.1 _ hb _ hl (threadBlock_ne_line _ _)) (hI.rt.2.1.2.2 _ hb).2.1
          (hI.rt.2.1.2.2 _ hl).2.1 hq h'
    · unfold OpenOff at h1
      exact (e8 i hi h4).trans ((poolV hi h3 (by omega) (by omega) (by omega)).trans (ho.mem.pool i hi (by unfold OpenOff; omega)))
    · exact (hoff (fun e ↦ hI.pub.itStatics (e ▸ hq)) fun hin ↦ PP.not_statics ⟨hT, .inl hin⟩ hq).trans (hstat hq)
  · rw [add_add_ofNat]
    exact e8 _ (by unfold poolEntry poolBytes; omega) (by unfold UnlockOff poolEntry; omega)

/-- **A dispatch's pool path**: from the directive `s` (`POOL`'s test, or the lock after `POOL`'s setup) by the walk from there, to a stop in
`Stp` or the dispatch's end. -/
theorem pool_end {pool s : Nat} {Stp : MachineState → Prop} (D : OpenCode code K rs pool) (hp : Placed code k)
    (hh : AtHeadK K k c σc lines n sh) (H : HeadThere K c σc lines sh.data) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S)
    {Bf : BitVec 64 → Prop} (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines sh.data.dmem q)
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop}
    (hrun : PoolRun Stp D k c n Sd σc lines Bf Val sh.data) {lv : List Leaf}
    (hw : run code D.jt D.cuts s (lockS K.fsz) = some lv) (hok : leavesOk (openGood K rs D.pR D.kr D.op) lockBad lv = true)
    {st : MachineState} (h : AtPool K s rs k c n sh.data st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ σ' lines', AtDoneK K k c σc lines Bf Val sh.data σ' lines' st') st := by
  refine Eventually.bind (D.open hp hh hw hok h) fun o ⟨v, ho, hcr⟩ ↦ ?_
  have hf := hh.inv.fr
  have := hf.f16
  obtain ⟨m, hm⟩ := exists_view c (Host.addrOf (k + K.back)) o.data (fun q hq hin ↦ hh.inv.stackX q (hf.frame_stk (by
    unfold InRange at hq ⊢; bv_omega)) (.inl (.inl ⟨ho.T2, ho.T2, .inl hin⟩)))
    (ProverX64V3Clmul.Runtime.PoolAt.bytes (hh.inv.pool ho.T2).pool).2
  refine Eventually.bind (hrun v o m ho hcr hm) fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨σ', lines', h1⟩
  · exact .done _ (.inl h1)
  · exact (release_step D hp hh H hSd hBf ho hcr hm h1).mono fun _ h ↦ .inr ⟨σ', lines', h⟩

end

#guard_axioms release_step
#guard_axioms pool_end

end ProverX64V3Clmul.DispKit
