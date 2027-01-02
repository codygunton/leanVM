module

public import ProverX64V3Clmul.Ntt.RowsDisp.Ends
public import ProverX64V3Clmul.Ntt.RowsDisp.Lone
import ProverAsm.Heavy

/-!
# The dispatches of `rows`: `built_rows`' job from its first directive to its end

`BrJob.pool` and `BrJob.inline` are `pool_end` and `lone_end` for `built_rows`' closure, at any site. The result is that
each part's rows are in the output (`BrArgs.All`).
-/

namespace ProverX64V3Clmul.Ntt.RowsDisp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.Transform (Released)
open ProverX64V3Clmul.Ntt.BuiltRows (BrArgs)

set_option Elab.async false

@[expose] public section

/-- **Each part's rows are in the output.** -/
def _root_.ProverX64V3Clmul.Ntt.BuiltRows.BrArgs.All (x : BrArgs) (d : DataMem) : Prop := ∀ i < x.cnt, x.Good i d

end

public section

section
variable [Host] {k S kb ka kf kr N0 : Nat} {X : PubSite} {c : Call} {x : BrArgs} {σ : RtState}
  {ls : Nat → BitVec 64 × Nat}

/-- What the claims write is in the output. -/
theorem BrJob.writes (J : BrJob X c x kb ka kf kr N0) (c' : Claim) (q : BitVec 64) (hc : ClaimOf c.T c.n c')
    (hq : x.W c' q) : x.Out q := by
  obtain ⟨i, _, h2, h3⟩ := hq
  exact ⟨i, by rw [J.cnt]; exact Nat.lt_of_lt_of_le h2 hc.2.1, h3⟩

/-- The claims' results give each part's rows. -/
theorem BrJob.all (J : BrJob X c x kb ka kf kr N0) (d : DataMem) (cs : List Claim) (hcs : Tiles c.T 0 c.n cs)
    (hq : ∀ c' ∈ cs, ∃ bs, x.Q c' bs d) : x.All d := fun i hlt => by
  obtain ⟨c', hc, h3, h4⟩ := tiles_cover hcs i (Nat.zero_le _) (by rw [← J.cnt]; exact hlt)
  obtain ⟨bs, hQ⟩ := hq c' hc
  exact hQ.2 i h3 h4

omit [Host] in
/-- The rows stay where nobody writes the output. -/
theorem all_stable (d d' : DataMem) (h : x.All d) (hq : ∀ q, x.Out q → d'.get? q = d.get? q) : x.All d' :=
  fun i hlt => ProverX64V3Clmul.Ntt.BuiltRows.Good.congr (h i hlt) fun q hx => hq q ⟨i, hlt, hx⟩

/-- **`built_rows`' job on the pool**, from a site's first directive. -/
theorem BrJob.pool (J : BrJob X c x kb ka kf kr N0) {st : MachineState} (R : Armed X c x.Out σ ls st.data)
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code k) (hX : X.Ok) (hp : Pre X c)
    (hi : TaskOk c) (hO : OutOk c x.Out)
    (hr : OutRo c X x.Out) (hT : 2 ≤ c.T) (hS : S + 1368 ≤ c.S) (hrt : c.rt.budget + 288 ≤ S)
    (hN0 : c.rt.budget + N0 + 208 ≤ S) (hpc : st.pc = Host.addrOf (k + X.start))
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
    (n := ProverX64V3Clmul.Ntt.BuiltRows.segs) (B := fun short D => @ProverX64V3Clmul.Ntt.BuiltRows.BrBd (Host.because short) kb ka kf D x)
    J.writes (fun _ _ _ hq => hq.1) J.all all_stable (fun hS0 o m E slot hsl short stk mem D hD EA hBF P =>
      @ProverX64V3Clmul.Ntt.BuiltRows.localJob (Host.because short) _ _ _ _ _ _ _ ((E.brAt hS0 hX hp hSd J hO hr (fun q hq => R.reads hX hp hq) hrt hN0 hsl
        hD (fun _ => .inr) EA hBF P).because short (by rw [hD]; exact fun _ => .inl))) join

/-- **`built_rows`' job in this thread**, from the closure's entry `s`, `d1` the state before the inline path. -/
theorem BrJob.inline (J : BrJob X c x kb ka kf kr N0) {d1 : MachineData} {s : MachineState}
    (R : Armed X c x.Out σ ls d1) (hX : X.Ok) (hp : Pre X c) (hi : TaskOk c) (hO : OutOk c x.Out)
    (hr : OutRo c X x.Out) (hS : S + 1368 ≤ c.S) (hrt : c.rt.budget + 288 ≤ S) (hN0 : c.rt.budget + N0 + 208 ≤ S)
    (hlib : LoneLib c.rt (c.sc.tbs 0)) (hn0 : 1 ≤ c.n) (hpc : s.pc = Kraken.label! X.tramp)
    (hrsp : rspOf s.data = c.fbase) (hdi : reg s.data .rdi = c.fr X.env) (hsi : reg s.data .rsi = 0)
    (hdx : reg s.data .rdx = reg d1 X.nR) (hdf : s.data.df = d1.df) (hkp : Kept d1.dmem s.data.dmem)
    (hsm : SameOutside d1.dmem s.data.dmem (InRange c.fbase 8)) :
    Eventually (step1 Host.exe) (fun st => ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st ∨ ((st.pc = retOf s.data ∧ rspOf st.data = c.fbase + 8#64 ∧
      st.data.df = false ∧ ∀ r, calleeSaved r = true → reg st.data r = reg s.data r) ∧
      Ended X c x.Out x.All 1 st.data.dmem ∧
      ∀ i, 8 ≤ i → i < 616 → st.data.dmem.get? (c.fr i) = d1.dmem.get? (c.fr i))) s := by
  refine lone_end (S := S) (W := x.W) (Q := x.Q) (G := x.All) R hX hp hi hO
    (by omega) hn0 hrsp hdi hsi hdx hdf hkp hsm J.writes (fun _ _ _ hq => hq.1)
    (fun d bs hq i hlt => hq.2 i (Nat.zero_le _) (by
      show i < c.n
      rw [← J.cnt]
      exact hlt)) fun L hb hpre => ?_
  obtain ⟨e, pce⟩ := s
  have hpc : pce = (X.job c).entry := hpc
  subst hpc
  refine ProverX64V3Clmul.Ntt.BuiltRows.lone_claim (S := S) hlib (J.lone
    (S := S) L hp hO hr hS hrsp hb hrt hN0) hn0 hpre hp.T_pos
    L.scratch fun w hw _ q hq => ⟨fun hx => ?_, fun hx => ?_⟩
  · exact hO.scr q (J.writes ⟨0, c.n, 0⟩ q ⟨hn0, Nat.le_refl _, hp.T_pos⟩ hx) (cell_region hw hq)
  · exact hp.entry.scr q (cell_region hw hq) (hp.callee_stk (by omega) hrsp hx).1

end

end

#guard_axioms BrJob.pool
#guard_axioms BrJob.inline

end ProverX64V3Clmul.Ntt.RowsDisp
