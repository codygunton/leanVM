module

public import ProverX64V3Clmul.Pool.FinishCall.Open
public import ProverX64V3Clmul.Pool.FinishCall.Path
public import ProverX64V3Clmul.Pool.FinishCall.Window
public import ProverAsm.Runtime.OpenSite

/-!
# The state of `drain`'s call at a dispatch of `finish`, from its opening (x86-64)

`DispatchAt` speaks of the state in which the site would call `drain` if no other thread had run. The shared kit
computes it from the state at the opening (`Open.Ctx.view`).

`callAt`: the view has the facts `CallAt`, from the state at the opening (`OpenSt`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun (code)

@[expose] public section

section
variable [Kraken.Labels]

/-- The site at the opening `o`, for the check: RSP `R`, the pool `p`, `drain`'s stack `Sd` and its own frame. -/
def siteCtx (W : WindowCode) (Sd : Nat) (R p wp : BitVec 64) (T : Nat) (σ : RtState) (o : MachineData) : Open.Ctx where
  p := p
  wp := wp
  F := R
  T := T
  N := Sd + drainFrame
  ini := fun r ↦ o.regs.get64 r
  sl := fun _ ↦ 0
  g0 := BitVec.ofNat 64 (wordOf o.dmem p 8)
  thr := σ.thr
  C := W.cert
  m := o

end

end

public section

/-! ## The view's facts -/

section
variable [Kraken.Labels] {W : WindowCode} {Sd : Nat} {R p wp : BitVec 64} {T : Nat} {σ : RtState} {o : MachineData}

omit [Kraken.Labels] in
/-- The view's certificate has a value for each callee-saved register, and no slot to give one for. -/
theorem WindowCode.fixed (W : WindowCode) : W.fin.fixed W.cert = true := by
  unfold Open.Vals.fixed
  rw [W.wr0, List.all_nil, Bool.true_and]
  exact W.pure

/-- The bytes that the opening and the call write: the generation, `entry` and the return slot. -/
theorem not_seen {ret : Int64} {q : BitVec 64} (h8 : ¬ InRange (R - 8#64) 8 q) (hp0 : ¬ InRange p 8 q)
    (hp1 : ¬ InRange (p + BitVec.ofNat 64 256) 8 q) :
    ((siteCtx W Sd R p wp T σ o).viewMem W.fin ret o.dmem).get? q = o.dmem.get? q := by
  refine Open.viewMem_off fun hs ↦ ?_
  rcases hs with ⟨a, ha, -⟩ | hs | hs | hs
  · have ha : a ∈ W.cert.wr := ha
    rw [W.wr0] at ha
    exact absurd ha List.not_mem_nil
  · exact hp1 hs
  · exact hp0 hs
  · exact h8 hs

/-- **The call's state from the opening's**: what the view changes is the return slot, the generation and `entry`. -/
theorem callAt {lo n : Nat} {vt tr : Label} {rt : Runtime} {S Sw : Nat} {it cell : BitVec 64} {d : DataMem}
    (hlo : lo + 8 ≤ 2448) (hy : PHyp vt tr rt S Sw Sd R it cell T 0 σ d) (hpp : PPool vt S R it cell p wp T σ d)
    (hT : 2 ≤ T) (ho : OpenSt lo vt R p n d o) (ret : Int64) :
    CallAt lo vt S R p n ret d ((siteCtx W Sd R p wp T σ o).view W.fin ret o) := by
  set K := siteCtx W Sd R p wp T σ o with hKdef
  have hF := hy.frame
  have hnw := (PoolAt.bytes hpp.pre.pool).2
  have hvr := Open.viewRegs_get (K := K) (fin := W.fin) o.regs
  have hreg : ∀ (r : Reg64) (v : Sym), r ∈ Open.callee → W.fin.regs.lookup r = some v →
      reg (K.view W.fin ret o) r = v.eval (K.E 0 1#64) := fun r v hr hv ↦ by
    refine (hvr.2.2 r hr).trans ?_
    unfold Open.Ctx.regV
    rw [hv]
    rfl
  have hlow : ∀ i < poolBytes, ¬ stk R S (p + BitVec.ofNat 64 i) := fun i hi ↦
    hpp.lowPool _ ⟨hT, .inl (inRange_add (by decide) hi)⟩
  have hret8 : ∀ q, InRange (R - 8#64) 8 q → stk R S q := fun q hq ↦
    wakeSt_stk hF hy.sw (ret_wakeSt hF hy.sw hq)
  have hlo8 : ∀ q, InRange (R + BitVec.ofNat 64 lo) 8 q → stk R S q := fun q hq ↦
    hF.win_stk (lo := lo) hlo (by decide) hq
  -- The `Pool`'s bytes at the call, but for the generation and `entry`, are the opening's.
  have hP : ∀ i < poolBytes, ¬ i < 8 → ¬ (256 ≤ i ∧ i < 264) →
      (K.viewMem W.fin ret o.dmem).get? (p + BitVec.ofNat 64 i) = o.dmem.get? (p + BitVec.ofNat 64 i) :=
    fun i hi h1 h2 ↦ not_seen (fun h ↦ hlow i hi (hret8 _ h))
      (fun h ↦ h1 (by
        have := pool_word (k := 0) hnw hi (by decide) (by rwa [BitVec.add_zero])
        omega))
      fun h ↦ h2 (pool_word hnw hi (by decide) h)
  have hPw : ∀ {a b v : Nat}, 8 ≤ a → a + b ≤ poolBytes → (a + b ≤ 256 ∨ 264 ≤ a) →
      WordAt o.dmem (p + BitVec.ofNat 64 a) b v →
      WordAt (K.viewMem W.fin ret o.dmem) (p + BitVec.ofNat 64 a) b v := fun h1 h2 h3 hw ↦
    hw.of_agree fun j hj ↦ by
      rw [add_ofNat_add_ofNat]
      exact hP _ (by omega) (by omega) (by omega)
  have hent : Open.Bytes (K.viewMem W.fin ret o.dmem) (p + BitVec.ofNat 64 256) 8 0#64 := fun i hi ↦ by
    have e : p + BitVec.ofNat 64 256 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (256 + i) := add_ofNat_add_ofNat ..
    have hb : 256 + i < poolBytes := by unfold poolBytes; omega
    show (Open.put (Open.put (Open.put _ (p + BitVec.ofNat 64 256) 0#64 8) p _ 8) (R - 8#64) _ 8).get? _ = _
    rw [Open.put_off fun h ↦ hlow (256 + i) hb (by rw [← e]; exact hret8 _ h), Open.put_off fun h ↦ ?_]
    · exact Open.put_bytes i hi
    · have := pool_word (k := 0) hnw hb (by decide) (by rwa [BitVec.add_zero, ← e])
      omega
  have hkO : Kept o.dmem (K.viewMem W.fin ret o.dmem) := fun q hq ↦ Open.view_kept hq
  have hk : Kept d (K.viewMem W.fin ret o.dmem) := fun q hq ↦ hkO q (ho.kept q hq)
  -- A byte off the stack and the `Pool` is `d`'s.
  have hoff : ∀ q, ¬ stk R S q → ¬ InRange p poolBytes q → (K.viewMem W.fin ret o.dmem).get? q = d.get? q :=
    fun q h1 h2 ↦ (not_seen (fun h ↦ h1 (hret8 q h))
      (fun h ↦ h2 (by unfold InRange poolBytes at *; omega))
      fun h ↦ h2 (BarFix.sub h (show 256 + 8 ≤ poolBytes by decide) (show poolBytes ≤ 2 ^ 32 by decide))).trans
      (ho.same q fun h ↦ h.elim (fun h ↦ h1 (hlo8 q h)) h2)
  have hkeep : ∀ i < poolBytes, ¬ PubOff i →
      (K.viewMem W.fin ret o.dmem).get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) :=
    fun i hi hP' ↦ (hP i hi (fun h ↦ hP' (.inl h)) fun h ↦ hP' (.inr (.inr (.inl h)))).trans
      (ho.poolKeep i hi fun h ↦ hP' (by unfold OpenOff at h; unfold PubOff; omega))
  have hfb : ∀ a < 2448, stk R S (R + BitVec.ofNat 64 a) := fun a ha ↦ hF.win_stk (lo := a) (n := 1) (by omega)
    (by decide) (by
      have := inRange_add (a := R + BitVec.ofNat 64 a) (n := 1) (i := 0) (by decide) (by decide)
      rwa [BitVec.add_zero] at this)
  -- A frame byte is the opening's.
  have hfr : ∀ a < 2448, (K.viewMem W.fin ret o.dmem).get? (R + BitVec.ofNat 64 a) =
      o.dmem.get? (R + BitVec.ofNat 64 a) := fun a ha ↦ by
    have hs : stk R S (R + BitVec.ofNat 64 a) := hfb a ha
    have hnp : ¬ InRange p poolBytes (R + BitVec.ofNat 64 a) := fun h ↦ hpp.lowPool _ ⟨hT, .inl h⟩ hs
    refine not_seen (fun h ↦ not_wakeSt_off hF hy.sw ha (ret_wakeSt hF hy.sw h))
      (fun h ↦ hnp (by unfold InRange poolBytes at *; omega))
      fun h ↦ hnp (BarFix.sub h (show 256 + 8 ≤ poolBytes by decide) (show poolBytes ≤ 2 ^ 32 by decide))
  refine {
    rsp := hvr.2.1
    rdi := hvr.1
    ret := Open.view_ret
    rbp := hreg .rbp (.var 1) (by simp [Open.callee]) W.rbp
    r13 := (hreg .r13 (.var 33) (by simp [Open.callee]) W.r13).trans ho.r13
    df := ho.df
    kept := hk
    same := fun q hq ↦ hoff q (fun h ↦ hq (.inl h)) fun h ↦ hq (.inr h)
    poolKeep := hkeep
    frame := fun a ha hne ↦ (hfr a ha).trans (ho.same _ ?_)
    join := JoinAt.of_lock hpp.pre.pool hk hkeep (fun i hi ↦ ?_) hy.panicNw
      (hent.wordAt (by decide)) (hPw (by decide) (by decide) (by decide) ho.exited)
      (hPw (by decide) (by decide) (by decide) ho.lock)
    job := ⟨hPw (by decide) (by decide) (by decide) ho.job.1, hPw (by decide) (by decide) (by decide) ho.job.2.1,
      hPw (by decide) (by decide) (by decide) ho.job.2.2.1, hPw (by decide) (by decide) (by decide) ho.job.2.2.2⟩
    lockAddr := ho.lockAddr.of_agree fun i hi ↦ ?_ }
  · rintro (h | h)
    · have h1 := hF.off_toNat ha
      have h2 := hF.off_toNat (o := lo) (by omega)
      have h3 := hF.hi
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h2]; omega), h1, h2] at h
      omega
    · exact hpp.lowPool _ ⟨hT, .inl h⟩ (hfb a ha)
  · have hq : InRange (addrOf globalPanicCountLabel) 8 (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
      inRange_add (by decide) hi
    exact hoff _ (hy.statLow _ (.inr (.inr hq))) fun h ↦ (hpp.pre.statics _ ⟨hT, .inl h⟩).2 hq
  · rw [add_ofNat_add_ofNat]
    exact hfr _ (by omega)

end

end

end ProverX64V3Clmul.Pool.FinishCall
