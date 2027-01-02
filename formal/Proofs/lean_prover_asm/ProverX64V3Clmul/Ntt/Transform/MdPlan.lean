module

public import ProverX64V3Clmul.Ntt.Transform.MdEdge
import ProverX64V3Clmul.Ntt.Transform.MdVals
import ProverAsm.Contract.Commit.BlockLog
import all ProverX64V3Clmul.Ntt.Transform.MdWalks
import ProverAsm.Commit.X64.Twiddle
import ProverAsm.Heavy

/-!
# `transform`: from 842 to the deep pass's dispatch (1021), or to `hand_over` (1160)

- `Call.s842`: from 842 to 1160 if no layer is left for the deep pass (`Call.NoDeep`), else to 892 with `par_log`
  (`Call.Deep0`). The stop 1538 is refuted.
- `Call.s892`: from 892 to the call of `__tls_get_addr@PLT` at 1021, with the numbers of the deep pass (`Call.Deep`):
  `log_task` is the sink's block (`blockLog`), and the window's length by a task's words is exact. The stop 1559 is
  refuted.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-- **No deep pass** (at 1160): every layer is done, the defer flag is `0`. -/
structure Call.NoDeep (c : Call) (g : Nat → BitVec 64) : Prop where
  full : c.a.N ≤ c.ds
  defer : (g 84).toNat % 256 = 0
  vtable : g 87 = c.a.sink.vtable

/-- **A deep pass that hands rows to the sink** (at 892): the sink, the defer flag `1`, its layers, `par_log`. -/
structure Call.Deep0 (c : Call) (g : Nat → BitVec 64) : Prop where
  lt : c.ds < c.a.N
  data : g 83 = c.a.sink.data
  defer : (g 84).toNat % 256 = 1
  sub : (g 85).toNat = c.a.N - c.ds
  parLog : (g 86).toNat = planParLog c.T c.a.N
  vtable : g 87 = c.a.sink.vtable

/-- **The numbers of the deep pass** (at 1021). A task is a block of `2^blockLog` rows. -/
structure Call.Deep (c : Call) (g : Nat → BitVec 64) : Prop extends c.Deep0 g where
  tasks : (g 88).toNat = c.a.windowRows / 2 ^ c.a.blockLog c.T
  logTask : (g 89).toNat = c.a.blockLog c.T
  chunk : (g 90).toNat = c.a.numNtts * 2 ^ c.a.blockLog c.T
  outer : (g 91).toNat = c.a.N - c.a.blockLog c.T
  first : (g 92).toNat = c.a.firstRow / 2 ^ c.a.blockLog c.T
  window : g 93 = c.a.w
  len : (g 94).toNat = c.a.windowRows * c.a.numNtts
  flag : (g 95).toNat % 256 = 1

end

public section

section
variable [Host] {k : Nat} {c : Call} {it : BitVec 64}

/-- `Call.s842` within its footprint, `mdU` (BETWEEN-STRIP-TABLE). -/
theorem Call.s842A (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hsh : c.OffShared it)
    (hin : c.InlShared it) (hs : c.PubShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) {s : MachineState}
    (h : c.AtM k it c842 (fun _ => True) s) :
    Eventually (step1Acc (c.mdU it) (c.mdU it) Host.exe)
        (fun s => c.AtM k it c1160m c.NoDeep s ∨ c.AtM k it c892 c.Deep0 s) s := by
  obtain ⟨g, σ, ls, hA0, hL, hR⟩ := h
  have hA := Call.at842v hA0
  have hT := hA.p.1
  obtain ⟨hds0, hdsN⟩ := hp.ds_pos
  obtain ⟨_, _, -, -, -, -, hsN, hN63, -⟩ := hp.args
  obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr9, -⟩ := hp.pre
  let E := c842v.envAt k g s.data
  have h21 : (E.vars 21).toNat = c.a.N := hT.logD
  have h26 : (E.vars 26).toNat = c.ds := hT.deepStart
  have h9 : E.vars 9 = c.a.sink.data := (hA.fixed.regs .r9).trans hr9
  have l6 : E.load 6 0 8 = c.a.sink.vtable := mid_arg hp hit harg hc hcp rfl hA hT.stk hL
  have low0 : SBool.eval E (.or (.cmp .ult .W64 (.var 21) (.var 26)) (.cmp .eq .W64 (.var 21) (.var 26))) = false →
      c.ds < c.a.N := fun h => by
    rw [le_eval, decide_eq_false_iff_not] at h
    have h : ¬ (E.vars 21).toNat ≤ (E.vars 26).toNat := h
    omega
  have go : ∀ {S : SState} {st : MachineState} {p : Sym}, Match E S st.data → st.pc = Host.addrOf (k + c892.i) →
      MidOk (σ892 p) c842v c892 S → c.ds < c.a.N → (p.eval E).toNat = planParLog c.T c.a.N →
      Eventually (step1Acc (c.mdU it) (c.mdU it) Host.exe)
          (fun s => c.AtM k it c1160m c.NoDeep s ∨ c.AtM k it c892 c.Deep0 s) st := by
    intro S st p hm hpc hok hlt hpar
    have hf : (deferS.eval E).toNat % 256 = 1 := by
      rw [defer_byte, h21, h26, ite_eq_left ⟨hds0, hlt⟩]
    have hsub : (BinOp.apply .sub .W64 (E.vars 21) (E.vars 26)).toNat = c.a.N - c.ds := by
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub]
      omega
    refine .done _ (.inr (Call.midEdge hp hit hin hs hc hcp rfl rfl rfl rfl hA hL hR hm hpc hok ?_
      ⟨hlt, (sink_eval (E := E) (h26.symm ▸ hds0)
        (show (E.vars 26).toNat < (E.vars 21).toNat by omega)).trans h9, hf, hsub, hpar, l6⟩))
    simp only [midGhosts, List.mem_cons, List.not_mem_nil, or_false]
    rintro j (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl
  -- `TOPOLOGY`'s thread count, rounded up to a power of two: nonzero
  obtain ⟨perf, eff, t0, t8, hTpe, hT1⟩ := mid_topo hp hsh hin (A := c842v) rfl hA hL
  have hTT := hp.T_lt
  have hnz : npoS.eval E ≠ 0#64 := by
    obtain ⟨hp0, hp64⟩ := npo_lt (T := perf + eff) (by omega) (by omega)
    rw [npo_envK, ProverAsm.Commit.X64.Keep.npo_eval (env := envK E) t0 t8 (by omega) (by omega)]
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64] at this
    have h0 : (perf + eff).nextPowerOfTwo = 0 := this
    omega
  refine At2.walkIn (cuts := mCuts) (jt := jt) hk hA
      (Call.mdIn rfl rfl hA hA.p.1.stk hA.p.1.addr) w842 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st ⟨hm, hc0, hpc⟩ => ?_, fun st ⟨hm, hc0, hpc⟩ => ?_, fun st ⟨_, hc0, _⟩ => ?_,
      fun st ⟨hm, hc0, hpc⟩ => ?_, trivial⟩
  · -- 1160: `log_d ≤ deep_start`
    obtain ⟨h0, -⟩ := hc0
    dsimp only at h0
    rw [le_eval, decide_eq_true_eq] at h0
    have h0 : (E.vars 21).toNat ≤ (E.vars 26).toNat := h0
    have hf : (deferS.eval E).toNat % 256 = 0 := by
      rw [defer_byte, ite_eq_right (by omega)]
    exact .done _ (.inl (Call.midEdge hp hit hin hs hc hcp rfl rfl rfl rfl hA hL hR hm hpc w842_0 (by decide +kernel)
      ⟨by omega, hf, l6⟩))
  · -- 892, `log_d < 12`
    obtain ⟨h0, h1, -⟩ := hc0
    have hlt := low0 h1
    simp only [SBool.eval, Sym.eval, cmp_ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h0
    have h0 : (E.vars 21).toNat < 12 := h0
    exact go hm hpc w842_1 hlt (by rw [planParLog_of_lt (by omega)]; rfl)
  · -- 1538
    exfalso
    obtain ⟨h0, -⟩ := hc0
    have h0' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (npoS.eval E) (npoS.eval E)) (BitVec.ofNat 64 0) = true :=
      h0
    rw [ProverAsm.Commit.X64.Absorb.and_self_apply, cmp_eq, decide_eq_true_eq] at h0'
    exact hnz h0'
  · -- 892, from `2^12` rows
    obtain ⟨-, h1, h2, -⟩ := hc0
    have hlt := low0 h2
    simp only [SBool.eval, Sym.eval, cmp_ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h1
    have h1 : ¬ (E.vars 21).toNat < 12 := h1
    have hle := planParLog_le c.T c.a.N
    exact go hm hpc w842_3 hlt (by
      rw [par_eval t0 t8 (by omega) (by omega) (ofNat_of_toNat h21) (by omega) (by omega) hnz, ← hTpe,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])

/-! ## 892 to 1021 -/

/-- **From 842**: to 1160 with every layer done, or to the deep pass's setup at 892. No stop is on the way. -/
theorem Call.s842 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hsh : c.OffShared it)
    (hin : c.InlShared it) (hs : c.PubShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) {s : MachineState}
    (h : c.AtM k it c842 (fun _ => True) s) :
    Eventually (step1 Host.exe) (fun s => c.AtM k it c1160m c.NoDeep s ∨ c.AtM k it c892 c.Deep0 s) s :=
  (Call.s842A hp hk hit harg hsh hin hs hc hcp h).step1

/-! ## 892 to 1021 -/

/-- A ghost of the divisions set at 892. -/
theorem Call.upd892 {g : Nat → BitVec 64} {s : MachineState} {j : Nat} {x : BitVec 64}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c892 (fun g d => c.MidAt it g d ∧ c.Deep0 g) g s (rtRel c.RtGone))
    (hj : j ∈ [56, 57, 58, 59]) (hS : stFree (some j) c892.S = true) :
    At2 k c.m0 fsz c.Out (fun _ _ => False) c892 (fun g d => c.MidAt it g d ∧ c.Deep0 g) (setG g j x) s
      (rtRel c.RtGone) := by
  have hj' : 56 ≤ j ∧ j ≤ 59 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  have ne : ∀ i, i < 56 ∨ 59 < i → setG g j x i = g i := fun i hi => setG_ne (by omega)
  obtain ⟨hT, h1, h2, h3, h4, h5, h6⟩ := hA.p
  refine At2.update hA (by omega) (fun p hp => ?_) hS (fun _ => Iff.rfl) ⟨hT.congr hT.df fun i hi => ne i ?_, h1, ?_,
    ?_, ?_, ?_, ?_⟩
  · have := (by decide +kernel : ∀ p ∈ c892.rs, p.1 < 56 ∨ 59 < p.1) p hp
    omega
  · exact (by decide : ∀ i ∈ [17, 19, 21, 26, 27, 29, 30, 81], i < 56 ∨ 59 < i) i hi
  · rw [ne 83 (by decide)]; exact h2
  · rw [ne 84 (by decide)]; exact h3
  · rw [ne 85 (by decide)]; exact h4
  · rw [ne 86 (by decide)]; exact h5
  · rw [ne 87 (by decide)]; exact h6

/-- `Call.s892` within its footprint, `mdU` (BETWEEN-STRIP-TABLE). -/
theorem Call.s892A (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    (hin : c.InlShared it) (hs : c.PubShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) {s : MachineState}
    (h : c.AtM k it c892 c.Deep0 s) :
    Eventually (step1Acc (c.mdU it) (c.mdU it) Host.exe) (c.AtM k it c1021 c.Deep) s := by
  obtain ⟨g, σ, ls, hA, hL, hR⟩ := h
  obtain ⟨hds0, -⟩ := hp.ds_pos
  obtain ⟨_, _, -, -, hwin, -, hsN, hN63, -⟩ := hp.args
  have hn0 := hp.num_pos
  have hlt := hA.p.2.lt
  have hle := planParLog_le c.T c.a.N
  obtain ⟨hltN, hmod, -⟩ := ProverAsm.Contract.Commit.BlockLog.blockLog_of_pre hp.pre
  have hlog : c.a.blockLog c.T =
      max (c.a.N - c.ds) (min (planFit (2 ^ 17) c.a.numNtts) (c.a.N - planParLog c.T c.a.N)) := by
    unfold TransformArgs.blockLog chosenLog
    exact ite_eq_left ⟨hds0, hlt⟩
  generalize hlg : c.a.blockLog c.T = lt at hltN hmod hlog
  have hM : c.a.windowRows * c.a.numNtts < 2 ^ 64 := hwin.2.1.1
  have hrow0 : 0 < c.a.windowRows := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, h8, -⟩ := hp.pre
    rcases h8 with h8 | h8
    · rw [h8]; exact Nat.two_pow_pos _
    · rw [h8.1]; exact Nat.two_pow_pos _
  have h2 : 0 < 2 ^ lt := Nat.two_pow_pos _
  obtain ⟨t, ht⟩ : ∃ t, c.a.windowRows = 2 ^ lt * t := Nat.dvd_of_mod_eq_zero hmod
  have ht0 : 0 < t := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at ht; omega
  have htq : c.a.windowRows / 2 ^ lt = t := by rw [ht, Nat.mul_div_cancel_left _ h2]
  have hMW : c.a.windowRows * c.a.numNtts = c.a.numNtts * 2 ^ lt * t := by
    rw [ht]
    ring
  have hW0 : 0 < c.a.numNtts * 2 ^ lt := Nat.mul_pos hn0 h2
  have hWM : c.a.numNtts * 2 ^ lt ≤ c.a.windowRows * c.a.numNtts := by
    rw [hMW]
    exact Nat.le_mul_of_pos_right _ ht0
  have hW : c.a.numNtts * 2 ^ lt < 2 ^ 64 := Nat.lt_of_le_of_lt hWM hM
  have hq : c.a.windowRows * c.a.numNtts / (c.a.numNtts * 2 ^ lt) = t := by
    rw [hMW, Nat.mul_div_cancel_left _ hW0]
  have hrm : c.a.windowRows * c.a.numNtts % (c.a.numNtts * 2 ^ lt) = 0 := by rw [hMW, Nat.mul_mod_right]
  have htM : t ≤ c.a.windowRows * c.a.numNtts := by
    rw [← hq]
    exact Nat.div_le_self _ _
  -- the divisions' ghosts
  obtain ⟨f56, f57, f58, f59⟩ := c892_free
  have hA1 := Call.upd892 (x := BitVec.ofNat 64 0) (Call.upd892 (x := BitVec.ofNat 64 t)
    (Call.upd892 (x := BitVec.ofNat 64 0) (Call.upd892 (x := BitVec.ofNat 64 t) hA (j := 56) (by decide) f56)
      (j := 57) (by decide) f57) (j := 58) (by decide) f58) (j := 59) (by decide) f59
  generalize hg1 : setG (setG (setG (setG g 56 (BitVec.ofNat 64 t)) 57 (BitVec.ofNat 64 0)) 58 (BitVec.ofNat 64 t)) 59
    (BitVec.ofNat 64 0) = g1 at hA1
  have e56 : g1 56 = BitVec.ofNat 64 t := by
    rw [← hg1, setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_eq]
  have e57 : g1 57 = BitVec.ofNat 64 0 := by rw [← hg1, setG_ne (by decide), setG_ne (by decide), setG_eq]
  have e58 : g1 58 = BitVec.ofNat 64 t := by rw [← hg1, setG_ne (by decide), setG_eq]
  have e59 : g1 59 = BitVec.ofNat 64 0 := by rw [← hg1, setG_eq]
  obtain ⟨hT, hD⟩ := hA1.p
  let E := c892.envAt k g1 s.data
  have v21 : E.vars 21 = BitVec.ofNat 64 c.a.N := ofNat_of_toNat hT.logD
  have v27 : E.vars 27 = BitVec.ofNat 64 (planFit (2 ^ 17) c.a.numNtts) := ofNat_of_toNat hT.maxG
  have v29 : E.vars 29 = BitVec.ofNat 64 c.a.numNtts := ofNat_of_toNat hT.num
  have v85 : E.vars 85 = BitVec.ofNat 64 (c.a.N - c.ds) := ofNat_of_toNat hD.sub
  have v86 : E.vars 86 = BitVec.ofNat 64 (planParLog c.T c.a.N) := ofNat_of_toNat hD.parLog
  have hgl : planFit (2 ^ 17) c.a.numNtts < 2 ^ 64 := by
    rw [← hT.maxG]
    exact (g1 27).isLt
  have hlt63 : lt ≤ 63 := by omega
  have eL : ltS.eval E = BitVec.ofNat 64 lt := by
    rw [ltS_eval v21 v27 v85 v86 hN63 hle hgl, ← hlog]
  have eC : mdChunkS.eval E = BitVec.ofNat 64 (c.a.numNtts * 2 ^ lt) := chunk_eval eL hlt63 v29 hW
  have l0 : E.load 1 0 8 = BitVec.ofNat 64 c.a.w.toNat :=
    mid_header hp hit hin hs hc rfl hA1 hL (by decide)
      (by rw [show off c.a.win 0 = c.a.win from BitVec.add_zero _]; exact hwin.1)
  have l8 : E.load 1 8 8 = BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts) :=
    mid_header hp hit hin hs hc rfl hA1 hL (by decide) hwin.2.1
  have l24 : E.load 1 24 8 = BitVec.ofNat 64 c.a.firstRow :=
    mid_header hp hit hin hs hc rfl hA1 hL (by decide) hwin.2.2.2.1
  have go : ∀ {S : SState} {st : MachineState} {n : Sym}, Match E S st.data → st.pc = Host.addrOf (k + c1021.i) →
      MidOk (σ1021 n) c892 c1021 S → n.eval E = BitVec.ofNat 64 t →
      Eventually (step1Acc (c.mdU it) (c.mdU it) Host.exe) (c.AtM k it c1021 c.Deep) st := by
    intro S st n hm hpc hok hn
    have a91 : BinOp.apply .sub .W64 (E.vars 21) (ltS.eval E) = BitVec.ofNat 64 (c.a.N - lt) := by
      rw [v21, eL]
      exact ProverAsm.Commit.X64.Keep.sub_nat hltN (by omega)
    have a92 : BinOp.apply .shr .W64 (E.load 1 24 8) (ltShS.eval E) = BitVec.ofNat 64 (c.a.firstRow / 2 ^ lt) := by
      rw [l24, ltSh_eval eL hlt63]
      exact shr_nat (by omega) hwin.2.2.2.1.1
    have a95 : (UnOp.apply .trunc .W8 (E.vars 84)).toNat % 256 = 1 := by
      have h84 : (E.vars 84).toNat % 256 = 1 := hD.defer
      show ((low .W8 (E.vars 84)).setWidth 64).toNat % 256 = 1
      rw [BitVec.toNat_setWidth, low8_toNat, h84]
    refine .done _ (Call.midEdge hp hit hin hs hc hcp rfl rfl rfl rfl hA1 hL hR hm hpc hok ?_ ?_)
    · simp only [midGhosts, List.mem_cons, List.not_mem_nil, or_false]
      rintro j (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl
    · refine { lt := hD.lt, data := hD.data, defer := hD.defer, sub := hD.sub, parLog := hD.parLog,
               vtable := hD.vtable, tasks := ?_, logTask := ?_, chunk := ?_, outer := ?_, first := ?_, window := ?_,
               len := ?_, flag := a95 }
      · rw [hlg, htq]
        exact toNat_of hn (by omega)
      · rw [hlg]
        exact toNat_of eL (by omega)
      · rw [hlg]
        exact toNat_of eC hW
      · rw [hlg]
        exact toNat_of a91 (by omega)
      · rw [hlg]
        exact toNat_of a92 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hwin.2.2.2.1.1)
      · refine l0.trans ?_
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · exact toNat_of l8 hM
  obtain ⟨rax0, rdx0, rcx0⟩ := w892_div
  refine At2.walkIn (cuts := mCuts) (jt := jt) hk hA1
      (Call.mdIn rfl rfl hA1 hA1.p.1.stk hA1.p.1.addr) w892 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st ⟨_, hc0, _⟩ => ?_, fun st ⟨hm, hc0, hpc⟩ => ?_, fun st ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- 1559: a task has a word
    exfalso
    obtain ⟨h0, -⟩ := hc0
    have h0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (mdChunkS.eval E) (mdChunkS.eval E))
      (BitVec.ofNat 64 0) = true := h0
    rw [ProverAsm.Commit.X64.Absorb.and_self_apply, cmp_eq, decide_eq_true_eq, eC] at h0
    have := congrArg BitVec.toNat h0
    rw [toNat_lit hW, toNat_lit (by decide)] at this
    omega
  · -- `divl %ecx` (1009): both operands below `2^32`
    obtain ⟨h0, -⟩ := hc0
    have h0 : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (E.load 1 8 8) (mdChunkS.eval E))
        (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := h0
    rw [l8, eC, ProverAsm.Commit.X64.Absorb.shr_or_eq_zero hM hW, decide_eq_true_eq] at h0
    obtain ⟨d, pc⟩ := st
    change pc = Host.addrOf (k + 1009) at hpc
    subst hpc
    have hrax : d.regs.get64 .rax = BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts) := (hm.regs .rax _ rax0).trans l8
    have hrcx : d.regs.get64 .rcx = BitVec.ofNat 64 (c.a.numNtts * 2 ^ lt) := (hm.regs .rcx _ rcx0).trans eC
    have hrdx : d.regs.get64 .rdx = 0 := hm.regs .rdx _ rdx0
    obtain ⟨hq1, hr1⟩ := ProverAsm.Commit.X64.Keep.udiv32_nat h0.1 h0.2
    refine eventually_trans _ _ _ _ (step_divAcc (Rd := c.mdU it) (Wr := c.mdU it) (Or.inl rfl)
      (r := .rcx) (i := 56) (j := 57)
      (placed_infix hk code_div892.2) hm (by rw [hrdx]; rfl)
      (by rw [hrcx]; exact ProverAsm.Commit.X64.Absorb.low32_ne h0.2 hW0)
      (by rw [hrax, hrcx, hq1, hq]; exact e56) (by rw [hrax, hrcx, hr1, hrm]; exact e57)) fun _ ⟨hps, hms⟩ => ?_
    have in1 := Call.mdIn rfl rfl hA1 hA1.p.1.stk hA1.p.1.addr
    refine walk_thenAcc hk w1010 hA1.wf ⟨trivial, trivial⟩ (in1.rd _ _) (in1.wr _ _) (by rw [hps]) hms
      ⟨fun _ ⟨hm', _, hpc'⟩ => go hm' hpc' w1010_0 (ceil_eval ?_ e57), trivial⟩
    show UnOp.apply .trunc .W32 (g1 56) = _
    rw [e56, ProverAsm.Commit.X64.Absorb.trunc32_apply (by omega)]
  · -- `divq %rcx` (974)
    obtain ⟨d, pc⟩ := st
    change pc = Host.addrOf (k + 974) at hpc
    subst hpc
    have hrax : d.regs.get64 .rax = BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts) := (hm.regs .rax _ rax0).trans l8
    have hrcx : d.regs.get64 .rcx = BitVec.ofNat 64 (c.a.numNtts * 2 ^ lt) := (hm.regs .rcx _ rcx0).trans eC
    have hrdx : d.regs.get64 .rdx = 0 := hm.regs .rdx _ rdx0
    obtain ⟨hq1, hr1⟩ := ProverAsm.Commit.X64.Absorb.div64_apply _ _ hM hW
    refine eventually_trans _ _ _ _ (step_divAcc (Rd := c.mdU it) (Wr := c.mdU it) (Or.inr rfl)
      (r := .rcx) (i := 58) (j := 59)
      (placed_infix hk code_div892.1) hm (by rw [hrdx]; rfl)
      (by rw [hrcx]; exact ProverAsm.Commit.X64.Absorb.ofNat_ne hW hW0)
      (by rw [hrax, hrcx, hq1, hq]; exact e58) (by rw [hrax, hrcx, hr1, hrm]; exact e59)) fun _ ⟨hps, hms⟩ => ?_
    have in1 := Call.mdIn rfl rfl hA1 hA1.p.1.stk hA1.p.1.addr
    exact walk_thenAcc hk w975 hA1.wf ⟨trivial, trivial⟩ (in1.rd _ _) (in1.wr _ _) (by rw [hps]) hms
      ⟨fun _ ⟨hm', _, hpc'⟩ => go hm' hpc' w975_0 (ceil_eval e58 e59), trivial⟩

/-- **From 892 to the deep pass's dispatch**: its call of `__tls_get_addr@PLT` at 1021, before it runs. No stop is on
the way. -/
theorem Call.s892 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    (hin : c.InlShared it) (hs : c.PubShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) {s : MachineState}
    (h : c.AtM k it c892 c.Deep0 s) : Eventually (step1 Host.exe) (c.AtM k it c1021 c.Deep) s :=
  (Call.s892A hp hk hit hin hs hc hcp h).step1

end

end

#guard_axioms Call.s842
#guard_axioms Call.s892

end ProverX64V3Clmul.Ntt.Transform
