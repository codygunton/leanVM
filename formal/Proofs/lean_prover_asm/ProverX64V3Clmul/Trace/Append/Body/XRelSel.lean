module

public import ProverX64V3Clmul.Trace.Append.Body.XRelease
public import ProverX64V3Clmul.Trace.Append.Body.XPost
public import ProverX64V3Clmul.Trace.Append.Body.XDrainKeep

/-!
# The `XOR` release's tests, from the contract's values (x86-64)

`xrel_run` (`XRelease`) leaves every side exit open. Its tests read five things at `out`: the result mutex word (`p + 544`, the
`lock cmpxchgl` from `0`), its poison byte (`p + 548`), the payload (`p + 552`), `GLOBAL_PANIC_COUNT` (three times) and the old
dispatch lock word (`p + 536`, the `xchgl`'s, `2` a waiter). Their values at `out` are facts here, not assumptions:

- `AtXDrainEntry.vals`: at `drain`'s call, the lock word `1` (`XWoken.lock`), the mutex word, its poison byte and the payload `0`
  (the entry's `PoolAt`, through the head (`XHead.poolMem`) and the window, the wake and the call (`XDrainEntry.keep`)),
  `GLOBAL_PANIC_COUNT` `0` (the entry's `NoPanic`, as `XGuard` reads it at the lock, then `XDrainEntry.keep`).
- `xpost_vals`: at `out`, the same (`xpost_same`: `DrainEnd`, these bytes are the `Pool`'s off its counter and counts, and
  `GLOBAL_PANIC_COUNT`). Nothing is taken from `StopsOk`.
- `xrel_sel`: with these values every side exit's test fails: `.LBB507_90` (the mutex word is `0`), `.LBB507_91`, `.LBB507_665`,
  `.LBB507_667` (`GLOBAL_PANIC_COUNT` is `0`), `.LBB507_92` (the poison byte is `0`), `.LBB507_94` (the old lock word is `1`, not
  `2`), `.LBB507_65` (the payload is `0`). The release ends at `.LBB507_95` with its writes (`XRelW`). `xrel_sel` is in `XRelease`,
  next to the walk `wXRel` it reuses.
- `xrel_post`: `xrel_sel` from `out`, given `DrainEnd` and the view's values.
-/


namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.RowSetAppend

public section

/-! ## The values at `drain`'s call, and at `out` -/

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}

/-- **The tested bytes at `drain`'s entry** (`AtXDrainEntry`): the dispatch lock `1` (taken by the lock, kept through the guard,
the window and the wake, `XWoken.lock`); the result mutex, its poison byte and the payload `0` (the entry's `PoolAt`, kept to the
lock (`XHead.poolMem`), not written by the window, the wake or the call, `XDrainEntry.keep`); `GLOBAL_PANIC_COUNT` `0` (the entry's
`NoPanic`, kept to the lock as `XGuard` reads it, then `XDrainEntry.keep`). -/
theorem AtXDrainEntry.vals (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} (hs : AtXDrainEntry K0 rt S Sw C m st) :
    XVals C.p st.data.dmem := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, mW, md0, -, -, -, hT, r, x, w, hk, hsm, -⟩ := hs
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have hpre := h.pool hT
  have poolLow : ∀ q, PoolMem C.p C.wp C.T m.dmem q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl hq))).1 (hP.low_scr hl)
  have inPool : ∀ {o n : Nat}, o + n ≤ 640 → ∀ i < n,
      InRange C.p ProverAsm.Runtime.poolBytes (C.p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun ho i hi ↦
    BarFix.sub (NativeRustcX64.Sym.Cfg.inRange_base_add hi) ho (by decide)
  have keep := XDrainEntry.keep h hT r x w hsm
  -- A byte of the `Pool` from `544` to `560`: the entry's.
  have fromEntry : ∀ {o n : Nat}, 544 ≤ o → o + n ≤ 560 → ∀ i < n,
      st.data.dmem.get? (C.p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
        m.dmem.get? (C.p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun {o n} h1 h2 i hi ↦ by
    have hq := inPool (o := o) (n := n) (by omega) i hi
    refine (keep.2 _ hq).trans ((x.same _ fun hw ↦ ?_).trans (r.poolMem h hT _ ⟨hT, .inl hq⟩))
    rcases hw with hl | hg | hw
    · unfold InRange poolDispatchLock at hl
      bv_omega
    · exact poolLow _ ⟨hT, .inl hq⟩ (slot_range_low hF (by omega) hg)
    · unfold WinW InRange at hw
      simp only [poolCounter, poolEntry, poolExited, poolJob] at hw
      bv_omega
  obtain ⟨-, -, -, -, -, hmu, hpay, -, -, -, -, -, hnp⟩ := hpre.pool
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (w.lock : WordAt md0.dmem (C.p + BitVec.ofNat 64 536) 4 1).of_agree fun i hi ↦
      hsm _ fun hc ↦ poolLow _ ⟨hT, .inl (inPool (o := 536) (n := 4) (by omega) i hi)⟩ (low_of_frame hF (xslot8_frame hc))
  · exact (hmu : WordAt m.dmem (C.p + BitVec.ofNat 64 544) 5 0).of_agree (fromEntry (o := 544) (n := 5) (by omega) (by omega))
  · exact (hpay : WordAt m.dmem (C.p + BitVec.ofNat 64 552) 8 0).of_agree (fromEntry (o := 552) (n := 8) (by omega) (by omega))
  · -- `GLOBAL_PANIC_COUNT`'s bytes: the entry's at the lock (as `XGuard` reads them), off the pool's memory and the frame.
    have hy := (append_call_pre hP).thyp .xor
    have ht := (append_call_pre hP).rtab .xor
    have he := (append_call_pre hP).pub .xor
    refine (hnp : WordAt m.dmem (addrOf globalPanicCountLabel) 8 0).of_agree fun i hi ↦ ?_
    have hq : InRange (addrOf globalPanicCountLabel) 8 (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
      NativeRustcX64.Sym.Cfg.inRange_base_add hi
    have hK := he.pubK _ (.inl (.inr (.inr hq)))
    have hkm := r.rs.keep _ ⟨hK, fun hit ↦ by
      have e := eq_of_inRange_one hit
      exact h.pub.itStatics (e ▸ .inr (.inr hq))⟩
    exact (keep.1 _ (fun hp ↦ (hpre.statics _ hp).2 hq) (hy.keepLow _ (hy.zKeep _ (ht.zKr _ hK)))).trans hkm.1

end

section
variable [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job} {cell : BitVec 64}
  {σ : RtState} {lines : Nat → BitVec 64 × Nat} {wp : BitVec 64} {o : MachineState} {m : MachineData}
  {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}
  {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop} {Jb : BitVec 64 → Prop}

/-- **The tested bytes at `out`**: as at `drain`'s call (`xpost_same`, the contract's `DrainEnd`): they are bytes of the `Pool`
off its counter and counts, and `GLOBAL_PANIC_COUNT`. -/
theorem xpost_vals (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    (hc : Confined eff W R cell)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) Jb R W)
    {d : DataMem} {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    (hE : DrainEnd S T job 0 eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := d } σ' lines')
    (hv : XVals (reg m .rdi) m.dmem) : XVals (reg m .rdi) d := by
  have pool : ∀ {o n : Nat}, 536 ≤ o → o + n ≤ 560 → ∀ i < n,
      d.get? (reg m .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
        m.dmem.get? (reg m .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun {o n} h1 h2 i hi ↦ by
    refine (xpost_same hA hc hJ hE (.inl ⟨?_, ?_, ?_⟩)).1
    · exact BarFix.sub (NativeRustcX64.Sym.Cfg.inRange_base_add hi) (show o + n ≤ ProverAsm.Runtime.poolBytes by
        unfold ProverAsm.Runtime.poolBytes; omega) (by decide)
    · unfold InRange poolCounter
      bv_omega
    · unfold Counts InRange poolEntry poolExited
      bv_omega
  exact ⟨hv.lock.of_agree (pool (by omega) (by omega)), hv.mutex.of_agree (pool (by omega) (by omega)),
    hv.payload.of_agree (pool (by omega) (by omega)),
    hv.gpc.of_agree fun i hi ↦ (xpost_same hA hc hJ hE (.inr (NativeRustcX64.Sym.Cfg.inRange_base_add hi))).1⟩

/-- **The release from `out`, with the contract's values**: `XOut` at `out` of the `Pool` `reg m .rdi`, with `DrainEnd` from the
view `m` of `drain`'s call, whose tested bytes are `XVals` (`AtXDrainEntry.vals`): the release ends at `.LBB507_95` with its writes. -/
theorem xrel_post {k : Nat} (hp : Placed code k) {F : BitVec 64}
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    (hc : Confined eff W R cell)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) Jb R W)
    {st : MachineState} {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    (hE : DrainEnd S T job 0 eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := st.data.dmem } σ' lines')
    (hv : XVals (reg m .rdi) m.dmem) (h : XOut k (reg m .rdi) F st) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Kraken.label! ".LRowSetAppend_95" ∧ XRelW (reg m .rdi) F st.data.dmem st'.data) st :=
  xrel_sel hp h (xpost_vals hA hc hJ hE hv)

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtXDrainEntry.vals
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xpost_vals
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xrel_post
