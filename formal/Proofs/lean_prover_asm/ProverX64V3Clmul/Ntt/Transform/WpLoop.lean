module

public import ProverX64V3Clmul.Ntt.Transform.WpJoin
public import ProverX64V3Clmul.Ntt.Transform.WpRows
public meta import ProverX64V3Clmul.Ntt.Transform.WpJoin
public meta import ProverX64V3Clmul.Ntt.Transform.GaCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`: from the end of a pass to the next one, or past the passes (452 to 461 or 820)

The code adds the pass's layers to its first one, clears `IN_TASK`, and tests the sum against `deep_start`. Below it, it
is at the next pass's head (`c461k`), whose source is the window's replicas (the tag `0`). Else it is past the passes
(`c820p`, directive `820`): RBP `log_d`, R12 `start`, R14 the source's tag `0`.

`Call.w452` is this run, for a pass from the layer `s`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-- **Past the gathered passes** (`.L…_137`, directive `820`): RBP `log_d`, R12 `start`, R14 the source's tag. -/
def c820p : Cut2 := gBase (.lit 0) 820 [(.rbp, .var 21), (.r12, .var 2), (.r14, .lit 0)] [⟨7, 0, 1, .lit 0⟩]

sym_walk w452 := run AdditiveNttF64Transform.code jt [461, 820] c452.i c452.S

/-- The edge into the next pass's head: the first layer, the source's tag `0`. -/
def σ452 : List (Nat × Sym) := [(80, .bin .add .W64 (.var 80) (.var 83)), (82, .lit 0)]

end

public section

theorem w452_0 : edgeOk2 [] c452 c820p 8 w452.S0 dirtyG = true := by
  decide +kernel

theorem w452_1 : edgeOk2 σ452 c452 c461k 8 w452.S1 dirtyG = true := by
  decide +kernel

theorem w452_cov : (c452.dirty ++ dirtyG).all (covered [] [] c452 c820p) = true ∧
    (c452.dirty ++ dirtyG).all (covered σ452 [] c452 c461k) = true := by
  decide +kernel

/-- `σ452`'s ghosts. -/
theorem σ452_vals [Kraken.Labels] (E : Env) : gOf σ452 E 80 = BinOp.apply .add .W64 (E.vars 80) (E.vars 83) ∧
    gOf σ452 E 82 = 0#64 ∧ ∀ j, j ≠ 80 → j ≠ 82 → gOf σ452 E j = E.vars j := by
  refine ⟨rfl, rfl, fun j h1 h2 => gOf_none ?_ E⟩
  have e1 : (j == 80) = false := beq_eq_false_iff_ne.mpr h1
  have e2 : (j == 82) = false := beq_eq_false_iff_ne.mpr h2
  simp only [σ452, List.lookup, e1, e2]

section
variable [Host] {k : Nat} {c : Call} {it : BitVec 64} {s t : Nat} {M : DataMem → Prop} {R : BitVec 64 → Prop}

/-- **From the end of a pass to the next one, or past the passes.** -/
theorem Call.w452 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hl : c.LayerOk s)
    (hM : c.Stable it M) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c452 (fun g d => c.WAt it s t g d ∧ (g 83).toNat = c.gAt s) g st
      (rtRel R)) (hd : M st.data.dmem) :
    Eventually (step1 Host.exe) (fun s1 =>
      (s + c.gAt s < planDeepStart c.T c.a.N c.a.numNtts c.a.start ∧
          c.LandsM k R M c461k (c.WAt it (s + c.gAt s) 0) s1) ∨
        (s + c.gAt s = planDeepStart c.T c.a.N c.a.numNtts c.a.start ∧ c.LandsM k R M c820p (c.WAt it s t) s1)) st := by
  obtain ⟨hT, h83⟩ := hA.p
  obtain ⟨hsg, hds, hsN, hG, hN63, -⟩ := hl.lt hp
  have eS : BinOp.apply .add .W64 (g 80) (g 83) = BitVec.ofNat 64 (s + c.gAt s) := by
    rw [hT.layer, ofNat_of_toNat h83, po_sum, ← BitVec.ofNat_add]
  have hult : SBool.eval (c452.envAt k g st.data) (.not (.cmp .ult .W64 (.bin .add .W64 (.var 83) (.var 80))
      (.var 26))) = !decide (s + c.gAt s < planDeepStart c.T c.a.N c.a.numNtts c.a.start) := by
    show (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 83) (g 80)) (g 26)) = _
    rw [cmp_ult, po_sum, BitVec.add_comm, ← po_sum, eS, hT.plan.deepStart,
      toNat_lit (show s + c.gAt s < 2 ^ 64 by omega)]
  refine At2.walk (cuts := [461, 820]) (jt := jt) hk hA Transform.w452 ⟨trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ => ?_, fun s1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- past the passes
    have h0 : ¬ s + c.gAt s < planDeepStart c.T c.a.N c.a.numNtts c.a.start := of_decide_eq_false (by
      rw [← Bool.not_eq_true', ← hult]
      exact hc.1)
    have hr := Call.wEdge (A := c452) (B := c820p) (σ := []) (P' := c.WAt it s t) rfl rfl rfl rfl hM hA hT hd hm hpc
      w452_0 w452_cov.1 rfl id
    exact .done _ (.inr ⟨by omega, ⟨_, hr.1⟩, hr.2⟩)
  · have h0 : s + c.gAt s < planDeepStart c.T c.a.N c.a.numNtts c.a.start := of_decide_eq_true (by
      rw [← Bool.not_eq_false', ← hult]
      exact hc.1)
    obtain ⟨h80, h82, hlo⟩ := σ452_vals (c452.envAt k g st.data)
    obtain ⟨h17, -⟩ := fixed_vals hA
    have hD : c.WAt it (s + c.gAt s) 0 (gOf σ452 (c452.envAt k g st.data)) s1.data :=
      ⟨hm.df.trans hT.df, hT.plan.congr fun j hj => hlo j (by omega) (by omega), h80.trans eS,
        (hlo 81 (by decide) (by decide)).trans hT.addr, h82, by
          rw [hlo 17 (by decide) (by decide), hlo 19 (by decide) (by decide)]
          exact hT.stk, by
          rw [hlo 30 (by decide) (by decide), hlo 81 (by decide) (by decide)]
          exact hT.tls⟩
    have hal : (gOf σ452 (c452.envAt k g st.data) 17).toNat % 16 = 8 := by
      rw [hlo 17 (by decide) (by decide), show (c452.envAt k g st.data).vars 17 = g 17 from rfl, h17]
      exact fbase_mod hp.align
    have hw : writesWithin w452.S1 dirtyG = true := by
      have := w452_1
      simp only [edgeOk2, Bool.and_eq_true] at this
      exact this.1.1.2
    have hB : At2 k c.m0 fsz c.Out (fun _ _ => False) c461k (c.WAt it (s + c.gAt s) 0)
        (gOf σ452 (c452.envAt k g st.data)) s1 (rtRel R) :=
      hA.next (B := c461k) hm hpc w452_1 (fresh2_none (by decide)) (ga_alias (B := c461k) rfl rfl hD.stk)
        (fun q hq => c461_bounds (k := k) (d := s1.data) hal q hq)
        (fun a ha => covered_cov (ex := []) (H' := fun _ => False) (fun _ _ => rfl) w452_cov.2 (fun _ h => h) a ha) hD
    exact .done _ (.inl ⟨h0, ⟨_, hB⟩, hM _ _ hd (hm.kept_ro hA.wf) (Call.wd_writes rfl hA hT.addr hm hw)⟩)

end

end

#guard_axioms Call.w452

end ProverX64V3Clmul.Ntt.Transform
