module

public import ProverAsm.Layout.FnSite.Cfg
public import ProverX64V3Clmul.Runtime.EntryLater
public import ProverAsm.Runtime.PoolCarry
public import ProverAsm.Runtime.BarNet
public import ProverAsm.Runtime.Fragment
public import ProverX64V3Clmul.Trace.Append.Body.Dispatch

/-!
# A dispatch inlined in a function: from the publication to the opening (x86-64)

The dispatching function is entered at `m0` with `S` bytes of stack, the runtime at `σ0` and the pool ready
(`EntryOk`). The site's frame is `fsz`
bytes from `F`, on the function's stack.

- `Caller`: what the function's entry and its frame give a site: `EntryOk`, the job's vtable, the frame's place.
- `Way`: the runtime at `σ` and the pool between two dispatches at a state of the function's code, the workers' lines
  at `l`.
- `JByte`: a byte that a job's claims may use there; `JByte.frame`: a byte of the frame is one.
- `AtOpen`, `at_open`: the store that opens the dispatch, reached by the publication (`pub_run`).
-/

namespace ProverAsm.Layout.FnSite

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Fragment (sub_toNat not_apart)

@[expose] public section

/-- What a dispatch reads and nobody writes: the statics, the words of the threads' code, the `call` slot of the job's
vtable `vt`,
`GLOBAL_PANIC_COUNT`. -/
def ReadOnly [Kraken.Labels] (cell vt q : BitVec 64) : Prop :=
  DispatchStatics cell q ∨ ThreadRo q ∨ InRange (vt + BitVec.ofNat 64 vtableCall) 8 q ∨ InRange
      (addrOf globalPanicCountLabel) 8 q

/-- **What a function's entry `m0` and its frame give a dispatch site**, for `Sd` bytes of stack a claim. -/
structure Caller [Kraken.Labels] (C : SiteC) (rt : Runtime) (S Sd : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches)
    (rs : List (BitVec 64 × Nat)) (entry : Int64) (m0 : MachineData) (F : BitVec 64) : Prop where
  ok : EntryOk rt S σ0 T pool wp cell sc rs (addrOf C.vt) m0
  vtFree : ∀ q, InRange (addrOf C.vt + BitVec.ofNat 64 vtableCall) 8 q → ¬ BarFix.PoolNet σ0 T pool wp cell sc.tbs
      m0.dmem q
  vtWord : WordAt m0.dmem (addrOf C.vt + BitVec.ofNat 64 vtableCall) 8 entry.toBitVec.toNat ∧ NoWrap (addrOf C.vt)
      (vtableCall + 8)
  panicNw : NoWrap (addrOf globalPanicCountLabel) 8
  low : (rspOf m0).toNat - S + (Sd + drainFrame + 8) ≤ F.toNat
  high : F.toNat + C.fsz ≤ (rspOf m0).toNat + 8
  align : F.toNat % 16 = 0

/-- **The runtime and the pool between two dispatches** of the function entered at `m0`: the runtime at `σ`, the
workers' lines at `l`. -/
structure Way [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (T : Nat) (pool wp cell vt : BitVec 64) (sc : Scratches)
    (rs : List (BitVec 64 × Nat)) (m0 : MachineData) (l : Nat → BitVec 64 × Nat) (σ : RtState) (d : DataMem) :
        Prop where
  rt : RtAt rt σ d
  live : ∀ b ∈ σ0.live, (∀ i < T, b ≠ lineBlock (sc.lines i)) → b ∉ rs → b ∈ σ.live
  since : CallSince T pool wp rs σ0 sc.lines m0.dmem σ l d
  tls : TlsScratch σ T sc.tbs sc.off l d
  idle : 2 ≤ T → PoolIdle pool wp T d
  fixed : 2 ≤ T → ∀ q, ReadOnly cell vt q → d.get? q = m0.dmem.get? q

/-- **A byte that a job's claims may use** at memory `d`: data memory, none of the pool's, the runtime's or the
workers' scratches', and not on the
function's stack below the frame. -/
structure JByte [Kraken.Labels] (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m0 : MachineData) (F : BitVec 64)
    (l : Nat → BitVec 64 × Nat) (σ : RtState) (d : DataMem) (q : BitVec 64) : Prop where
  mapped : (d.get? q).isSome
  pool : ¬ BarFix.PoolNet σ0 T pool wp cell sc.tbs m0.dmem q
  off : OffRt σ T sc.tbs sc.off l q
  stack : ¬ ((rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < F.toNat)

/-- A byte of the frame's words that the publication writes. -/
def FrW (C : SiteC) (F : BitVec 64) (q : BitVec 64) : Prop := ∃ s ∈ C.frW, InRange (F + BitVec.ofNat 64 s.1) s.2 q

/-- **At the store that opens the dispatch**, from the state `s` before the publication. -/
structure AtOpen [Host] (C : SiteC) (k : Nat) (rt : Runtime) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches)
    (rs : List (BitVec 64 × Nat)) (m0 : MachineData) (F : BitVec 64) (l : Nat → BitVec 64 × Nat) (σ : RtState)
        (s : MachineData)
    (o : MachineState) : Prop where
  pub : PubEnd C k pool F s o
  rt : RtAt rt σ o.data.dmem
  tls : TlsScratch σ T sc.tbs sc.off l o.data.dmem
  since : CallSince T pool wp rs σ0 sc.lines m0.dmem σ l o.data.dmem
  fixed : ∀ q, ReadOnly cell (addrOf C.vt) q → o.data.dmem.get? q = m0.dmem.get? q
  workers : WordAt o.data.dmem (pool + BitVec.ofNat 64 poolWorkers) 8 wp.toNat
  len : WordAt o.data.dmem (pool + BitVec.ofNat 64 poolWorkersLen) 8 T
  shut : ∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem (pool + BitVec.ofNat 64 poolEntry) 8 v
  poison : WordAt o.data.dmem (pool + BitVec.ofNat 64 540) 1 0
  mutex : WordAt o.data.dmem (pool + BitVec.ofNat 64 544) 5 0
  payload : WordAt o.data.dmem (pool + BitVec.ofNat 64 552) 8 0
  keep : ∀ q, ¬ InRange pool poolBytes q → ¬ FrW C F q → o.data.dmem.get? q = s.dmem.get? q

end

public section

theorem lateMem_net [Kraken.Labels] {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {tbs : Nat → BitVec 64}
    {d : DataMem} (hT : 2 ≤ T)
    {q : BitVec 64} (hq : LateMem σ T tbs q) : BarFix.PoolNet σ T pool wp cell tbs d q := by
  rcases hq with hq | ⟨w, -, hw, hq⟩
  · exact .inr (.inr (.inr ⟨hT, hq⟩))
  · exact .inr (.inr (.inl ⟨w, hw, .inr hq⟩))

/-- A byte of a word at an offset. -/
theorem in_iff {x q : BitVec 64} {c w : Nat} (h : x.toNat + c + w ≤ 2 ^ 64) (hw : 0 < w) :
    InRange (x + BitVec.ofNat 64 c) w q ↔ x.toNat + c ≤ q.toNat ∧ q.toNat < x.toNat + c + w := by
  have e : (x + BitVec.ofNat 64 c).toNat = x.toNat + c := toNat_add_ofNat _ _ (by omega)
  rw [Sym.inRange_iff (by rw [e]; exact h), e]

section
variable [Kraken.Labels] {C : SiteC} {rt : Runtime} {S Sd : Nat} {σ0 σ : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches}
  {rs : List (BitVec 64 × Nat)} {entry : Int64} {m0 : MachineData} {F : BitVec 64} {l : Nat → BitVec 64 × Nat}
      {d : DataMem} {q : BitVec 64}

namespace Caller

/-- The frame does not wrap around. -/
theorem top (h : Caller C rt S Sd σ0 T pool wp cell sc rs entry m0 F) : F.toNat + C.fsz ≤ 2 ^ 64 := by
  have := h.high
  have := h.ok.rt.1.2.1
  omega

/-- The call's stack, as numbers. -/
theorem stk_iff (h : Caller C rt S Sd σ0 T pool wp cell sc rs entry m0 F) :
    scratchRet m0 S q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8 := by
  have h1 := h.ok.rt.1.1
  have h2 := h.ok.rt.1.2.1
  unfold scratchRet
  rw [Sym.inRange_iff (by rw [sub_toNat h1]; omega), sub_toNat h1]
  omega

theorem frame_iff (h : Caller C rt S Sd σ0 T pool wp cell sc rs entry m0 F) :
    InRange F C.fsz q ↔ F.toNat ≤ q.toNat ∧ q.toNat < F.toNat + C.fsz := Sym.inRange_iff h.top

theorem frame_stk (h : Caller C rt S Sd σ0 T pool wp cell sc rs entry m0 F) (hq : InRange F C.fsz q) :
    scratchRet m0 S q := by
  have h1 := h.low
  have h2 := h.high
  have h3 := h.frame_iff.1 hq
  exact h.stk_iff.2 (by omega)

/-- **What a dispatch reads and nobody writes** is data memory, none of the pool's memory, and off the call's stack.
-/
theorem readOnly (h : Caller C rt S Sd σ0 T pool wp cell sc rs entry m0 F) (hT : 2 ≤ T) (hq : ReadOnly cell
    (addrOf C.vt) q) :
    (m0.dmem.get? q).isSome ∧ ¬ PoolMem pool wp T m0.dmem q ∧ ¬ scratchRet m0 S q := by
  have E := h.ok
  have PP := E.ready.1.2.1 hT
  have pb : DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q →
      PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := by
    rintro ((hq | hq | hq) | hq)
    · exact .inl (.inr (.inl hq))
    · exact .inl (.inr (.inr (.inl hq)))
    · exact .inl (.inr (.inr (.inr (.inl hq))))
    · exact .inl (.inr (.inr (.inr (.inr hq))))
  rcases hq with hq | hq | hq | hq
  · have hb := pb (.inl hq)
    exact ⟨E.poolBytes_mapped hT hb, fun hx ↦ (PP.statics q hx).1 hq, (E.shared.2.2.2.1 q hb).1⟩
  · exact ⟨(E.shared.2.2.2.2.2 hT).1 q (.inr hq), ((E.ready.2.2.2.1 hT).2.2 q hq).1, (E.shared.2.2.2.2.1 hT q hq).1⟩
  · exact ⟨(E.vt q hq).1, fun hx ↦ h.vtFree q hq (.inl hx), (E.vt q hq).2.2.1⟩
  · have hb := pb (.inr hq)
    exact ⟨E.poolBytes_mapped hT hb, fun hx ↦ (PP.statics q hx).2 hq, (E.shared.2.2.2.1 q hb).1⟩

end Caller

namespace Way

/-- **The call's stack and the pool's bytes** along the way: the stack is data memory off the runtime; the pool's
bytes too, and off the stack. -/
theorem bytes {vt : BitVec 64} (W : Way rt σ0 T pool wp cell vt sc rs m0 l σ d)
    (E : EntryOk rt S σ0 T pool wp cell sc rs vt m0) (hT : 2 ≤ T) :
    (∀ q, scratchRet m0 S q → (d.get? q).isSome ∧ OffRt σ T sc.tbs sc.off l q) ∧
      ∀ q, PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q → ¬ scratchRet m0 S q ∧ OffRt σ T sc.tbs sc.off l q ∧
          (d.get? q).isSome := by
  have PF := since_facts hT E W.since W.live
  refine ⟨fun q hq ↦ ProverX64V3Clmul.Trace.Append.Body.stack_since (md := { m0 with dmem := d }) E W.since hq,
      fun q hq ↦ ?_⟩
  have := PF.shared q hq (E.poolBytes_mapped hT hq)
  exact ⟨this.2.1, this.1, this.2.2⟩

/-- **A byte of the frame** is one that a job may use. -/
theorem frame {vt : BitVec 64} (W : Way rt σ0 T pool wp cell vt sc rs m0 l σ d)
    (h : Caller C rt S Sd σ0 T pool wp cell sc rs entry m0 F)
    (hq : InRange F C.fsz q) : JByte S σ0 T pool wp cell sc m0 F l σ d q := by
  have hs := h.frame_stk hq
  obtain ⟨h1, h2⟩ := ProverX64V3Clmul.Trace.Append.Body.stack_since (md := { m0 with dmem := d }) h.ok W.since hs
  refine ⟨h1, fun hb ↦ (h.ok.shared.2.2.2.1 q hb.bytes).1 hs, h2, fun hx ↦ ?_⟩
  have := h.frame_iff.1 hq
  omega

end Way

omit [Kraken.Labels] in
theorem frW_frame (hC : C.Ok) (hq : FrW C F q) : InRange F C.fsz q := by
  obtain ⟨x, hx, hin⟩ := hq
  have hle := (hC.frW x hx).1
  unfold InRange at hin ⊢
  rw [show q - F = q - (F + BitVec.ofNat 64 x.1) + BitVec.ofNat 64 x.1 by generalize BitVec.ofNat 64 x.1 = a; bv_omega,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
  have := Nat.mod_le x.1 (2 ^ 64)
  omega

end

section
variable [Host] {C : SiteC} {k : Nat} {rt : Runtime} {S Sd : Nat} {σ0 σ : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches}
  {rs : List (BitVec 64 × Nat)} {entry : Int64} {m0 : MachineData} {F : BitVec 64} {l : Nat → BitVec 64 × Nat}
      {s : MachineState}

/-- **The publication reaches the opening**, with two threads or more. -/
theorem at_open (hC : C.Ok) (hp : Placed C.code k) (h : Caller C rt S Sd σ0 T pool wp cell sc rs entry m0 F)
    (hT : 2 ≤ T)
    (W : Way rt σ0 T pool wp cell (addrOf C.vt) sc rs m0 l σ s.data.dmem) (hpc : s.pc = Host.addrOf (k + C.start))
    (hrsp : rspOf s.data = F) (hdf : s.data.df = false) (henv : ∀ r ∈ C.envR.toList,
        reg s.data r = F + BitVec.ofNat 64 C.env) :
    Eventually (step1 Host.exe) (AtOpen C k rt σ0 T pool wp cell sc rs m0 F l σ s.data) s := by
  have E := h.ok
  have PP := E.ready.1.2.1 hT
  have hpnw : NoWrap pool 640 := PP.pool.2.2.2.1
  have hanw : NoWrap wp (workerBytes * T) := PP.pool.2.2.2.2.2.2.2.2.2.2.1
  have hidle := W.idle hT
  obtain ⟨hstk, hpb⟩ := W.bytes E hT
  have hpl : ∀ {q}, InRange pool poolBytes q → PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := fun hq ↦ .inl (.inl
      ⟨hT, .inl hq⟩)
  have st := fun {q} (hq : ReadOnly cell (addrOf C.vt) q) ↦ h.readOnly hT hq
  have fx := fun {q} hq ↦ W.fixed hT q hq
  have sP : ∀ {q}, InRange (addrOf poolLabel) poolStaticBytes q → ReadOnly cell (addrOf C.vt) q := fun hq ↦ .inl
      (.inr (.inl hq))
  have sG : ∀ {q}, InRange (addrOf globalPanicCountLabel) 8 q → ReadOnly cell (addrOf C.vt) q := fun hq ↦ .inr (.inr
      (.inr hq))
  have w0 : ∀ {b : BitVec 64} {n v : Nat}, WordAt m0.dmem b n v → (∀ i < n, ReadOnly cell (addrOf C.vt)
      (b + BitVec.ofNat 64 i)) →
      WordAt s.data.dmem b n v := fun hw hx ↦ hw.of_agree fun i hi ↦ fx (hx i hi)
  have apart : ∀ {x y : BitVec 64} {u v : Nat}, 0 < u → 0 < v → (∀ q, InRange x u q → ¬ InRange y v q) →
      Apart x u y v :=
    fun h1 h2 hx ↦ ProverX64V3Clmul.Trace.apart_of_not_inRange h1 h2 fun i hi hin ↦ hx _ hin (inRange_ofLt hi)
  have np : ∀ {q}, ReadOnly cell (addrOf C.vt) q → ¬ InRange pool poolBytes q := fun hq hx ↦ (st hq).2.1 ⟨hT, .inl hx⟩
  have fs := fun {q} hq ↦ h.frame_stk (q := q) hq
  have h0 : 0 < C.fsz := Nat.lt_of_lt_of_le (Nat.succ_pos _) hC.env
  refine (pub_run hC hp hpc hrsp hdf henv (fun i hi ↦ (hstk _ (fs (inRange_ofLt hi))).1) h.top (fun i hi ↦ (hpb _
      (hpl (inRange_ofLt hi))).2.2) hpnw
    (fun i hi ↦ by rw [fx (sP (inRange_ofLt hi))]; exact (st (sP (inRange_ofLt hi))).1) E.shared.2.2.1 h.panicNw
    (apart h0 (by decide) fun q h1 h2 ↦ (hpb q (hpl h2)).1 (fs h1))
    (apart h0 (by decide) fun q h1 h2 ↦ (st (sP h2)).2.2 (fs h1))
    (apart h0 (by decide) fun q h1 h2 ↦ (st (sG h2)).2.2 (fs h1))
    (apart (by decide) (by decide) fun q h1 h2 ↦ np (sP h2) h1) (apart (by decide) (by decide) fun q h1 h2 ↦ np
        (sG h2) h1)
    (w0 PP.pool.1 fun i hi ↦ sP (inRange_ofLt (by unfold poolStaticBytes; omega)))
    (w0 (b := addrOf poolLabel + BitVec.ofNat 64 8) PP.pool.2.1 fun i hi ↦ sP (by
      rw [add_ofNat_add]; exact inRange_ofLt (by unfold poolStaticBytes; omega)))
    (w0 E.ready.1.2.2.2.2.2.2.2.2 fun i hi ↦ sG (inRange_ofLt hi)) hidle.lock).mono fun o R ↦ ?_
  have keep : ∀ q, ¬ InRange pool poolBytes q → ¬ FrW C F q → o.data.dmem.get? q = s.data.dmem.get? q := fun q h1 h2 ↦
    R.off q h1 fun x hx hin ↦ h2 ⟨x, hx, hin⟩
  have hW : SameOutside s.data.dmem o.data.dmem fun q ↦ InRange pool poolBytes q ∨ FrW C F q := fun q hq ↦
    keep q (fun hx ↦ hq (.inl hx)) fun hx ↦ hq (.inr hx)
  have hWf : ∀ {q}, FrW C F q → scratchRet m0 S q := fun hq ↦ fs (frW_frame hC hq)
  have wP : ∀ {c n v : Nat}, c + n ≤ 640 → (∀ i < n, ¬ (128 ≤ c + i ∧ c + i < 136 ∨ 384 ≤ c + i ∧ c + i < 392 ∨
      512 ≤ c + i ∧ c + i < 540)) →
      WordAt s.data.dmem (pool + BitVec.ofNat 64 c) n v → WordAt o.data.dmem (pool + BitVec.ofNat 64 c) n v :=
          fun h1 h2 hw ↦
    hw.of_agree fun i hi ↦ by rw [add_ofNat_add]; exact R.words _ (by omega) (h2 i hi)
  have hmut : ∀ {c n : Nat}, 540 ≤ c → c + n ≤ 576 → WordAt s.data.dmem (pool + BitVec.ofNat 64 c) n 0 →
      WordAt o.data.dmem (pool + BitVec.ofNat 64 c) n 0 := fun h1 h2 hw ↦ wP (by omega) (fun i hi ↦ by omega) hw
  have hoff : ∀ q, (InRange pool poolBytes q ∨ FrW C F q) → OffRt σ T sc.tbs sc.off l q := fun q hq ↦
    hq.elim (fun hq ↦ (hpb q (hpl hq)).2.1) fun hq ↦ (hstk q (hWf hq)).2
  obtain ⟨v, hv0, hclosed⟩ := hidle.closed
  exact {
    pub := R
    rt := RtAt.of_same W.rt R.kept hW (fun q hq ↦ (hoff q hq).1) fun x hx i hi hq ↦ (hoff _ hq).2.1 x hx i hi
        (BarFix.self _)
    tls := ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside W.tls R.kept hW fun i hi q hq hin ↦
        (hoff q hin).2.2 i hi (.inl hq)
    since := W.since.trans (CallSince.write R.kept hanw (fun q hq ↦ by
      rcases hq with hq | hq
      · obtain ⟨i, hi, rfl⟩ := inRange_split hq
        rw [add_ofNat_add]
        exact R.words _ (by unfold poolWorkers; omega) (by unfold poolWorkers; omega)
      · exact keep q (fun hx ↦ not_apart hpnw hanw hx hq PP.workers) fun hx ↦ (hpb q (.inl (.inl ⟨hT, .inr
            (.inl hq)⟩))).1 (hWf hx))
      fun q ⟨i, h0, hi, hx⟩ ↦ by
        -- a worker's `WORKER_ID`: late memory, off the pool, and a byte of the pool's threads, off the stack
        rw [(W.tls i hi).2.2.2.2.1] at hx
        exact keep q (E.ready.2.2.1 hT q (Or.inr ⟨i, h0, hi, hx⟩)).1 fun hy ↦
          (hpb q (.inr (.inl ⟨i, hi, .inr hx⟩))).1 (hWf hy))
    fixed := fun q hq ↦ (keep q (np hq) fun hx ↦ (st hq).2.2 (hWf hx)).trans (fx hq)
    workers := wP (by decide) (by unfold poolWorkers; omega) hidle.workers
    len := wP (by decide) (by unfold poolWorkersLen; omega) hidle.len
    shut := ⟨v, hv0, wP (by decide) (by unfold poolEntry; omega) hclosed⟩
    poison := hmut (by decide) (by decide) (wordAt_zero_iff.mpr fun i hi ↦ by
      have := wordAt_zero_iff.mp hidle.lock (4 + i) (by omega)
      rw [add_ofNat_add] at this ⊢
      rw [show 540 + i = poolDispatchLock + (4 + i) by unfold poolDispatchLock; omega]
      exact this)
    mutex := hmut (by decide) (by decide) hidle.panicLock
    payload := hmut (by decide) (by decide) hidle.payload
    keep := keep }

end

end

#guard_axioms ProverAsm.Layout.FnSite.at_open

end ProverAsm.Layout.FnSite
