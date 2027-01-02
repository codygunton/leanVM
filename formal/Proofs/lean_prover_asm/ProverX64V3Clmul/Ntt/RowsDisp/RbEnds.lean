module

public import ProverX64V3Clmul.Ntt.RowsDisp.Ends
public import ProverX64V3Clmul.Ntt.RowsDisp.RbSite
import ProverAsm.Heavy

/-!
# The dispatches of `rows`: `Rebuild::run`'s job from its first directive to its end

`RbJob.pool` and `RbJob.inline` are `pool_end` and `lone_end` for the closure of `Rebuild::run`. The result is that each
word of the rows built is in the output (`RbArgs.All`).
-/

namespace ProverX64V3Clmul.Ntt.RowsDisp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.Transform (Released)
open ProverX64V3Clmul.Ntt.Rebuild (RbArgs)

set_option Elab.async false

@[expose] public section

/-- **Each word of the rows built is in the output.** -/
def _root_.ProverX64V3Clmul.Ntt.Rebuild.RbArgs.All (x : RbArgs) (d : DataMem) : Prop :=
  ∀ r < x.outRows, ∀ l < x.n, BytesAt d (off (x.rowAt r) (8 * l)) (x.val r l).toBytes

end

public section

section
variable [Host] {k S kb ka kf kr kl N0 : Nat} {X : PubSite} {c : Call} {x : RbArgs} {σ : RtState}
  {ls : Nat → BitVec 64 × Nat}

omit [Host] in
/-- What the claims write is in the output. -/
theorem rb_writes (c' : Claim) (q : BitVec 64) (hq : x.W c' q) : x.Out q := by
  obtain ⟨r, h1, _, _, h4⟩ := hq
  exact ProverX64V3Clmul.Ntt.Rebuild.row_in h1 h4

/-- The batch of a row is one of the tasks. -/
theorem RbJob.batch (J : RbJob X c x kb ka kf kr kl N0) (r : Nat) : r % 2 ^ x.ls / 8 < c.n := by
  have h3 := J.shape.sub8
  have e : 2 ^ x.ls = 8 * 2 ^ (x.ls - 3) := by
    rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add, Nat.add_sub_cancel' h3]
  have h := Nat.mod_lt r (Nat.two_pow_pos x.ls)
  rw [← J.cnt]
  omega

/-- The claims' results give each row. -/
theorem RbJob.all (J : RbJob X c x kb ka kf kr kl N0) (d : DataMem) (cs : List Claim) (hcs : Tiles c.T 0 c.n cs)
    (hq : ∀ c' ∈ cs, ∃ bs, x.Q c' bs d) : x.All d := fun r hr l hl => by
  obtain ⟨c', hc, h3, h4⟩ := tiles_cover hcs _ (Nat.zero_le _) (J.batch r)
  obtain ⟨bs, hQ⟩ := hq c' hc
  exact hQ.2 r hr h3 h4 l hl

/-- The claim of all tasks gives each row. -/
theorem RbJob.alone (J : RbJob X c x kb ka kf kr kl N0) (d : DataMem) (bs : List (BitVec 64 × Nat))
    (hq : x.Q ⟨0, c.n, 0⟩ bs d) : x.All d := fun r hr l hl => hq.2 r hr (Nat.zero_le _) (J.batch r) l hl

omit [Host] in
/-- The rows stay where nobody writes the output. -/
theorem rb_stable (d d' : DataMem) (h : x.All d) (hq : ∀ q, x.Out q → d'.get? q = d.get? q) : x.All d' :=
  fun r hr l hl u hu => (hq _ (ProverX64V3Clmul.Ntt.Rebuild.row_in hr (ProverX64V3Clmul.Ntt.Rebuild.word_in hl (by
    rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at hu)))).trans (h r hr l hl u hu)

/-- **`Rebuild::run`'s job on the pool**, from a site's first directive. -/
theorem RbJob.pool (J : RbJob X c x kb ka kf kr kl N0) {st : MachineState} (R : Armed X c x.Out σ ls st.data)
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code k) (hX : X.Ok) (hp : Pre X c)
    (hi : TaskOk c) (hO : OutOk c x.Out)
    (hr : OutRo c X x.Out) (hT : 2 ≤ c.T) (hS : S + 1368 ≤ c.S) (hrt : c.rt.budget + 448 ≤ S)
    (hN0 : c.rt.budget + N0 + 368 ≤ S) (hF : 504 ≤ S) (hpc : st.pc = Host.addrOf (k + X.start))
    (hd : DrainSpecMachine c.rt S c.cell c.sc.off) {P : MachineState → Prop}
    (join : ∀ s2, Joined X c k x.Out x.Q st.data s2 →
      Eventually (step1 Host.exe) (fun s => Released c.pool s2.data.dmem s.data.dmem ∧ P s) s2) :
    Eventually (step1 Host.exe) (fun s => ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) s ∨ (P s ∧ Ended X c x.Out x.All 1 s.data.dmem ∧
      ∀ i, 8 ≤ i → i < 616 → (∀ w ∈ X.wr, i < w.1 ∨ w.1 + w.2 ≤ i) →
        s.data.dmem.get? (c.fr i) = st.data.dmem.get? (c.fr i))) st := by
  have hSd : S + drainFrame + 608 ≤ c.S := by
    unfold drainFrame
    omega
  exact pool_end (S := S) R hk hX hp hi hO hr hT hSd (by omega) hpc hd
    (claimStop_ok (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls_exits (kf := kf))) ProverX64V3Clmul.Runtime.ReservePcsSeg.growCause (Rs := fun _ => x.R) (W := x.W) (Q := x.Q)
    (n := ProverX64V3Clmul.Ntt.Rebuild.segs) (B := fun short D => @ProverX64V3Clmul.Ntt.Rebuild.RbBd (Host.because short) kb ka kf D x)
    (fun c' q _ hq => rb_writes c' q hq) (fun _ _ _ hq => hq.1) J.all rb_stable
    (fun hS0 o m E slot hsl short stk mem D hD EA hBF P =>
      @ProverX64V3Clmul.Ntt.Rebuild.localJob (Host.because short) _ _ _ _ _ _ _ _ ((E.rbAt hS0 hX hp hSd J hO hr (fun q hq => R.reads hX hp hq) hrt hN0 hF hsl
        hD (fun _ => .inr) EA hBF P).because short (by rw [hD]; exact fun _ => .inl))) join

/-- **`Rebuild::run`'s job in this thread**, from the closure's entry `s`, `d1` the state before the inline path. -/
theorem RbJob.inline (J : RbJob X c x kb ka kf kr kl N0) {d1 : MachineData} {s : MachineState}
    (R : Armed X c x.Out σ ls d1) (hX : X.Ok) (hp : Pre X c) (hi : TaskOk c) (hO : OutOk c x.Out)
    (hr : OutRo c X x.Out) (hS : S + 1368 ≤ c.S) (hrt : c.rt.budget + 448 ≤ S) (hN0 : c.rt.budget + N0 + 368 ≤ S)
    (hF : 504 ≤ S)
    (hlib : LoneLib c.rt (c.sc.tbs 0)) (hn0 : 1 ≤ c.n) (hpc : s.pc = Kraken.label! X.tramp)
    (hrsp : rspOf s.data = c.fbase) (hdi : reg s.data .rdi = c.fr X.env) (hsi : reg s.data .rsi = 0)
    (hdx : reg s.data .rdx = reg d1 X.nR) (hdf : s.data.df = d1.df) (hkp : Kept d1.dmem s.data.dmem)
    (hsm : SameOutside d1.dmem s.data.dmem (InRange c.fbase 8)) :
    Eventually (step1 Host.exe) (fun st => ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st ∨ ((st.pc = retOf s.data ∧ rspOf st.data = c.fbase + 8#64 ∧
      st.data.df = false ∧ ∀ r, calleeSaved r = true → reg st.data r = reg s.data r) ∧
      Ended X c x.Out x.All 1 st.data.dmem ∧
      ∀ i, 8 ≤ i → i < 616 → st.data.dmem.get? (c.fr i) = d1.dmem.get? (c.fr i))) s := by
  refine lone_end (S := S) (W := x.W) (Q := x.Q) (G := x.All) R hX hp hi hO (by omega) hn0 hrsp hdi hsi hdx hdf hkp hsm
    (fun c' q _ hq => rb_writes c' q hq)
    (fun _ _ _ hq => hq.1)
    J.alone fun L hb hpre => ?_
  obtain ⟨e, pce⟩ := s
  have hpc : pce = (X.job c).entry := hpc
  subst hpc
  refine ProverX64V3Clmul.Ntt.Rebuild.lone_claim (S := S) hlib (J.lone
    (S := S) L hp hO hr hS hrsp hb hrt hN0 hF) hn0 hpre hp.T_pos
    L.scratch fun w hw _ q hq => ⟨fun hx => ?_, fun hx => ?_⟩
  · exact hO.scr q (rb_writes _ q hx) (cell_region hw hq)
  · exact hp.entry.scr q (cell_region hw hq) (hp.callee_stk (by omega) hrsp hx).1

end

end

#guard_axioms RbJob.pool
#guard_axioms RbJob.inline

end ProverX64V3Clmul.Ntt.RowsDisp
