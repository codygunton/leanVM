module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import ProverAsm.Runtime.PoolCarry
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.ThereOf
public import ProverX64V3Clmul.Mle.FillTab.Claims
public import ProverX64V3Clmul.Trace.Append.Body.Dispatch

/-!
# A pool's dispatch inlined in a function: from the publication to the opening (x86-64)

- `Pt`: what a dispatch needs before the publication: the function's entry (`EntryOk`), what changed since
(`CallSince`), the runtime, the pool
  between two dispatches, the frame at `F` and the stack below it.
- `Pt.stk_byte`, `Pt.pool_byte`: the stack's bytes and the pool's bytes there.
- `AtOpen`, `at_open`: the store that opens the dispatch, reached by the publication (`pub_run`).
-/

namespace ProverAsm.Runtime.X64.DispSite

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Trace.Append.Body (stack_since)

@[expose] public section

/-- What a dispatch reads and nobody writes: the statics, the words of the threads' code, the entry in the job's
vtable, `GLOBAL_PANIC_COUNT`. -/
def ReadOnly [Kraken.Labels] (cell : BitVec 64) (vt : Label) (q : BitVec 64) : Prop :=
  DispatchStatics cell q ∨ ThreadRo q ∨ InRange (addrOf vt + BitVec.ofNat 64 vtableCall) 8 q ∨ InRange
      (addrOf globalPanicCountLabel) 8 q

/-- A byte of the frame's words that the publication writes. -/
def FrW (C : SiteC) (F : BitVec 64) (q : BitVec 64) : Prop := ∃ s ∈ C.frW, InRange (F + BitVec.ofNat 64 s.1) s.2 q

/-- A byte of the frame's words that the window writes. -/
def PrivW (C : SiteC) (F : BitVec 64) (q : BitVec 64) : Prop := ∃ o ∈ C.cert.wr, InRange (F + BitVec.ofNat 64 o) 8 q

/-- **Before the publication**, at the state `s` of a function entered at `mE` with `S` bytes of stack: the frame is at
`F`, `drain` gets `Sd` bytes,
and the function gives back the blocks `rs` of its entry. -/
structure Pt [Kraken.Labels] (C : SiteC) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches)
    (mE : MachineData) (F : BitVec 64) (Sd : Nat) (l : Nat → BitVec 64 × Nat) (σ : RtState) (s : MachineData)
    (rs : List (BitVec 64 × Nat) := []) : Prop where
  two : 2 ≤ T
  entry : ∃ rt₀, EntryOk rt₀ S σ0 T pool wp cell sc rs (addrOf C.vt) mE
  top : F.toNat + C.N ≤ 2 ^ 64
  low : Sd + drainFrame + 8 ≤ F.toNat
  align : F.toNat % 16 = 0
  stk : ∀ q, F.toNat - (Sd + drainFrame + 8) ≤ q.toNat → q.toNat < F.toNat + C.N → scratchRet mE S q
  since : CallSince T pool wp rs σ0 sc.lines mE.dmem σ l s.dmem
  live : ∀ b ∈ σ0.live, (∀ i < T, b ≠ lineBlock (sc.lines i)) → b ∉ rs → b ∈ σ.live
  rt : RtAt rt σ s.dmem
  tls : TlsScratch σ T sc.tbs sc.off l s.dmem
  idle : PoolIdle pool wp T s.dmem
  ro : ∀ q, ReadOnly cell C.vt q → s.dmem.get? q = mE.dmem.get? q
  vt : ∀ q, InRange (addrOf C.vt + BitVec.ofNat 64 vtableCall) 8 q → ¬ PoolBytes σ0 T pool wp cell sc.tbs mE.dmem q
  gpc : NoWrap (addrOf globalPanicCountLabel) 8
  kn : ∀ x ∈ C.kn, reg s x.1 = BitVec.ofNat 64 x.2

/-- **At the store that opens the dispatch**, from the state `s` before the publication. -/
structure AtOpen [Host] (C : SiteC) (k : Nat) (rt : Runtime) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches)
    (mE : MachineData) (rs : List (BitVec 64 × Nat)) (F : BitVec 64) (l : Nat → BitVec 64 × Nat) (σ : RtState)
        (s : MachineData) (o : MachineState) : Prop where
  pub : PubEnd C k pool F s o
  rt : RtAt rt σ o.data.dmem
  tls : TlsScratch σ T sc.tbs sc.off l o.data.dmem
  since : CallSince T pool wp rs σ0 sc.lines mE.dmem σ l o.data.dmem
  fixed : ∀ q, ReadOnly cell C.vt q → o.data.dmem.get? q = mE.dmem.get? q
  workers : WordAt o.data.dmem (pool + BitVec.ofNat 64 poolWorkers) 8 wp.toNat
  len : WordAt o.data.dmem (pool + BitVec.ofNat 64 poolWorkersLen) 8 T
  shut : ∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem (pool + BitVec.ofNat 64 poolEntry) 8 v
  poison : WordAt o.data.dmem (pool + BitVec.ofNat 64 540) 1 0
  mutex : WordAt o.data.dmem (pool + BitVec.ofNat 64 544) 5 0
  payload : WordAt o.data.dmem (pool + BitVec.ofNat 64 552) 8 0
  keep : ∀ q, ¬ InRange pool poolBytes q → ¬ FrW C F q → o.data.dmem.get? q = s.dmem.get? q

end

public section

/-- A byte of a word at an offset. -/
theorem in_iff {x q : BitVec 64} {c w : Nat} (h : x.toNat + c + w ≤ 2 ^ 64) (hw : 0 < w) :
    InRange (x + BitVec.ofNat 64 c) w q ↔ x.toNat + c ≤ q.toNat ∧ q.toNat < x.toNat + c + w := by
  have e : (x + BitVec.ofNat 64 c).toNat = x.toNat + c := toNat_add_ofNat _ _ (by omega)
  rw [Sym.inRange_iff (by rw [e]; exact h), e]

/-- They are among those that the site writes. -/
theorem PrivW.frW {C : SiteC} (hC : C.Ok) {F q : BitVec 64} (h : PrivW C F q) : FrW C F q := by
  obtain ⟨o, ho, hq⟩ := h
  rw [hC.cert.1] at ho
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ho
  exact ⟨_, hC.cert.2.2.2.1 x hx, hq⟩

/-- Ranges with no byte in common are apart. -/
theorem apart_of {x y : BitVec 64} {u v : Nat} (h1 : 0 < u) (h2 : 0 < v) (h : ∀ q,
    InRange x u q → ¬ InRange y v q) : Apart x u y v :=
  ProverX64V3Clmul.Trace.apart_of_not_inRange h1 h2 fun _ hi hin ↦ h _ hin (inRange_ofLt hi)

section
variable [Kraken.Labels] {C : SiteC} {rt : Runtime} {S Sd : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell F : BitVec
    64} {sc : Scratches}
  {mE s : MachineData} {rs : List (BitVec 64 × Nat)} {l : Nat → BitVec 64 × Nat} {q : BitVec 64}

/-- **The stack's bytes** stay data memory off the runtime, as long as `CallSince` holds. -/
theorem Pt.stk_byte (P : Pt C rt S σ0 T pool wp cell sc mE F Sd l σ s rs) {d : MachineData}
    (L : CallSince T pool wp rs σ0 sc.lines mE.dmem σ l d.dmem) (hq : scratchRet mE S q) :
    (d.dmem.get? q).isSome ∧ OffRt σ T sc.tbs sc.off l q :=
  let ⟨_, E⟩ := P.entry
  stack_since (md := d) E L hq

/-- **The pool's bytes** stay data memory off the runtime and off the stack. -/
theorem Pt.pool_byte (P : Pt C rt S σ0 T pool wp cell sc mE F Sd l σ s rs) {d : MachineData}
    (L : CallSince T pool wp rs σ0 sc.lines mE.dmem σ l d.dmem) (hq : PoolBytes σ0 T pool wp cell sc.tbs mE.dmem q) :
    ¬ scratchRet mE S q ∧ OffRt σ T sc.tbs sc.off l q ∧ (d.dmem.get? q).isSome := by
  obtain ⟨_, E⟩ := P.entry
  have := (since_facts P.two E L P.live).shared q hq (E.poolBytes_mapped P.two hq)
  exact ⟨this.2.1, this.1, this.2.2⟩

/-- A static of the pool's code is one of the pool's bytes. -/
theorem static_byte (hq : DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q) : PoolBytes σ0 T pool wp
    cell sc.tbs mE.dmem q :=
  .inl (.inr (by
    rcases hq with (hq | hq | hq) | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr hq))))

/-- What a dispatch only reads is none of the pool's memory. -/
theorem Pt.ro_pool (P : Pt C rt S σ0 T pool wp cell sc mE F Sd l σ s rs)
    (hq : ReadOnly cell C.vt q) : ¬ PoolMem pool wp T mE.dmem q := by
  obtain ⟨_, E⟩ := P.entry
  have PP := E.ready.1.2.1 P.two
  intro hin
  rcases hq with hq | hq | hq | hq
  · exact (PP.statics q hin).1 hq
  · exact ((E.ready.2.2.2.1 P.two).2.2 q hq).1 hin
  · exact P.vt q hq (.inl (.inl hin))
  · exact (PP.statics q hin).2 hq

/-- What a dispatch only reads is not on the function's stack. -/
theorem Pt.ro_stk (P : Pt C rt S σ0 T pool wp cell sc mE F Sd l σ s rs)
    (hq : ReadOnly cell C.vt q) : ¬ scratchRet mE S q := by
  obtain ⟨_, E⟩ := P.entry
  rcases hq with hq | hq | hq | hq
  · exact (P.pool_byte P.since (static_byte (.inl hq))).1
  · exact (E.shared.2.2.2.2.1 P.two q hq).1
  · exact (E.vt q hq).2.2.1
  · exact (P.pool_byte P.since (static_byte (.inr hq))).1

theorem Pt.pool_in (P : Pt C rt S σ0 T pool wp cell sc mE F Sd l σ s rs) (hq : InRange pool poolBytes q) :
    PoolBytes σ0 T pool wp cell sc.tbs mE.dmem q := .inl (.inl ⟨P.two, .inl hq⟩)

theorem Pt.arr_in (P : Pt C rt S σ0 T pool wp cell sc mE F Sd l σ s rs) (hq : InRange wp (workerBytes * T) q) :
    PoolBytes σ0 T pool wp cell sc.tbs mE.dmem q := .inl (.inl ⟨P.two, .inr (.inl hq)⟩)

/-- A byte of the frame is on the function's stack. -/
theorem Pt.frame (P : Pt C rt S σ0 T pool wp cell sc mE F Sd l σ s rs) (hq : InRange F C.N q) :
    scratchRet mE S q ∧ F.toNat ≤ q.toNat ∧ q.toNat < F.toNat + C.N := by
  have := (Sym.inRange_iff P.top).1 hq
  exact ⟨P.stk q (by omega) this.2, this⟩

omit [Kraken.Labels] in
theorem frW_frame (hC : C.Ok) (hq : FrW C F q) : InRange F C.N q := by
  obtain ⟨x, hx, hin⟩ := hq
  exact BarFix.sub hin (hC.frW x hx).1 hC.size

end

section
variable [Host] {C : SiteC} {k : Nat} {rt : Runtime} {S Sd : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell F : BitVec
    64} {sc : Scratches}
  {mE : MachineData} {rs : List (BitVec 64 × Nat)} {l : Nat → BitVec 64 × Nat} {s : MachineState}

/-- **The publication reaches the opening**, with two threads or more. -/
theorem at_open (hC : C.Ok) (hp : NativeRustcX64.Placed C.code k)
    (P : Pt C rt S σ0 T pool wp cell sc mE F Sd l σ s.data rs)
    (hpc : s.pc = Host.addrOf (k + C.start)) (hrsp : rspOf s.data = F) (hdf : s.data.df = false) :
    Eventually (step1 Host.exe) (AtOpen C k rt σ0 T pool wp cell sc mE rs F l σ s.data) s := by
  have hT := P.two
  obtain ⟨_, E⟩ := P.entry
  have PP := E.ready.1.2.1 hT
  have hpnw : NoWrap pool 640 := PP.pool.2.2.2.1
  have hanw := PP.pool.2.2.2.2.2.2.2.2.2.2.1
  have hidle := P.idle
  have pb := fun {q} hq ↦ P.pool_byte (q := q) P.since hq
  have sP : ∀ {q}, InRange (addrOf poolLabel) poolStaticBytes q → ReadOnly cell C.vt q := fun hq ↦ .inl (.inr (.inl hq))
  have sG : ∀ {q}, InRange (addrOf globalPanicCountLabel) 8 q → ReadOnly cell C.vt q := fun hq ↦ .inr (.inr (.inr hq))
  have w0 : ∀ {b : BitVec 64} {n v : Nat}, WordAt mE.dmem b n v → (∀ i < n,
      ReadOnly cell C.vt (b + BitVec.ofNat 64 i)) → WordAt s.data.dmem b n v :=
    fun hw hx ↦ hw.of_agree fun i hi ↦ P.ro _ (hx i hi)
  have np : ∀ {q}, ReadOnly cell C.vt q → ¬ InRange pool poolBytes q := fun hq hx ↦ P.ro_pool hq ⟨hT, .inl hx⟩
  have hpm : Mapped s.data.dmem pool 640 := fun i hi ↦ (pb (P.pool_in (inRange_ofLt hi))).2.2
  refine (pub_run hC hp hpc hrsp hdf (fun i hi ↦ (P.stk_byte P.since (P.frame (inRange_ofLt hi)).1).1) P.top hpm hpnw
    (fun i hi ↦ (pb (static_byte (.inl (.inr (.inl (inRange_ofLt hi)))))).2.2) E.shared.2.2.1 P.gpc
    (apart_of (by have := hC.pos; omega) (by decide) fun q h1 h2 ↦ (pb (P.pool_in h2)).1 (P.frame h1).1)
    (apart_of (by have := hC.pos; omega) (by decide) fun q h1 h2 ↦ P.ro_stk (sP h2) (P.frame h1).1)
    (apart_of (by have := hC.pos; omega) (by decide) fun q h1 h2 ↦ P.ro_stk (sG h2) (P.frame h1).1)
    (apart_of (by decide) (by decide) fun q h1 h2 ↦ np (sP h2) h1) (apart_of (by decide) (by decide) fun q h1 h2 ↦ np
        (sG h2) h1)
    (w0 PP.pool.1 fun i hi ↦ sP (inRange_ofLt (by unfold poolStaticBytes; omega)))
    (w0 (b := addrOf poolLabel + BitVec.ofNat 64 8) PP.pool.2.1 fun i hi ↦ sP (by
      rw [add_ofNat_add]; exact inRange_ofLt (by unfold poolStaticBytes; omega)))
    (w0 E.ready.1.2.2.2.2.2.2.2.2 fun i hi ↦ sG (inRange_ofLt hi)) hidle.lock).mono fun o R ↦ ?_
  have keep : ∀ q, ¬ InRange pool poolBytes q → ¬ FrW C F q → o.data.dmem.get? q = s.data.dmem.get? q := fun q h1 h2 ↦
    R.off q h1 fun x hx hin ↦ h2 ⟨x, hx, hin⟩
  have hW : SameOutside s.data.dmem o.data.dmem fun q ↦ InRange pool poolBytes q ∨ FrW C F q := fun q hq ↦
    keep q (fun hx ↦ hq (.inl hx)) fun hx ↦ hq (.inr hx)
  have hWo : ∀ q, InRange pool poolBytes q ∨ FrW C F q → OffRt σ T sc.tbs sc.off l q := fun q hq ↦
    hq.elim (fun hq ↦ (pb (P.pool_in hq)).2.1) fun hq ↦ (P.stk_byte P.since (P.frame (frW_frame hC hq)).1).2
  have hWf : ∀ {q}, FrW C F q → scratchRet mE S q := fun hq ↦ (P.frame (frW_frame hC hq)).1
  have wP : ∀ {c n v : Nat}, c + n ≤ 640 → (∀ i < n, ¬ (128 ≤ c + i ∧ c + i < 136 ∨ 384 ≤ c + i ∧ c + i < 392 ∨ 512 ≤ c
      + i ∧ c + i < 540)) →
      WordAt s.data.dmem (pool + BitVec.ofNat 64 c) n v → WordAt o.data.dmem
          (pool + BitVec.ofNat 64 c) n v := fun h1 h2 hw ↦
    hw.of_agree fun i hi ↦ by rw [add_ofNat_add]; exact R.words _ (by omega) (h2 i hi)
  have hmut : ∀ {c n : Nat}, 540 ≤ c → c + n ≤ 576 → WordAt s.data.dmem (pool + BitVec.ofNat 64 c) n 0 →
      WordAt o.data.dmem (pool + BitVec.ofNat 64 c) n 0 := fun h1 h2 hw ↦ wP (by omega) (fun i hi ↦ by omega) hw
  obtain ⟨v, hv0, hclosed⟩ := hidle.closed
  exact {
    pub := R
    rt := RtAt.of_same P.rt R.kept hW (fun q hq ↦ (hWo q hq).1) fun x hx i hi hq ↦ (hWo _ hq).2.1 x hx i hi
        (BarFix.self _)
    tls := ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside P.tls R.kept hW fun i hi q hq hin ↦
        (hWo q hin).2.2 i hi (.inl hq)
    since := P.since.trans (CallSince.write R.kept hanw (fun q hq ↦ by
      rcases hq with hq | hq
      · obtain ⟨i, hi, rfl⟩ := inRange_eq hq
        rw [add_ofNat_add]
        exact R.words _ (by unfold poolWorkers; omega) (by unfold poolWorkers; omega)
      · exact keep q (fun hx ↦ not_both_of_apart PP.workers hpnw hanw hx hq) fun hx ↦ (pb (P.arr_in hq)).1 (hWf hx))
      fun q ⟨i, h0, hi, hx⟩ ↦ by
        -- a worker's `WORKER_ID`: late memory, off the pool, and a byte of the pool's threads, off the stack
        rw [(P.tls i hi).2.2.2.2.1] at hx
        exact keep q (E.ready.2.2.1 hT q (Or.inr ⟨i, h0, hi, hx⟩)).1 fun hy ↦
          (pb (.inr (.inl ⟨i, hi, .inr hx⟩))).1 (hWf hy))
    fixed := fun q hq ↦ (keep q (np hq) fun hx ↦ P.ro_stk hq (hWf hx)).trans (P.ro q hq)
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

#guard_axioms ProverAsm.Runtime.X64.DispSite.at_open

end ProverAsm.Runtime.X64.DispSite
