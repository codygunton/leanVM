module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Draw
public import ProverX64V3Clmul.KeccakGkr.OpenFn.RunArr
public import ProverAsm.Bus.X64.Table.Prove.Put
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.RunArr
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.Draw
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
import ProverAsm.Heavy

/-!
# `open`'s prologue and its first draw (x86-64)

- `prologue`: from the entry through the pushes and the frame's reservation to directive `14`; the arguments are in their registers and in the frame (`argWs`);
- `ORun.arg_word`, `ORun.arg_reg`: the three words of the arguments on the stack, which the code reads again after its calls;
- `gamma_run`: `γ`, the first draw, at directive `38`: the challenge that waited, or `duplex`'s.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize DuplexSpec duplexSym)
open ProverAsm.Statement.Transcript (sampled)
open ProverAsm.Contract.Prove.Cut (Saved)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get)
open ProverX64V3Clmul.KeccakGkr.OpenOpen
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten)
open ProverX64V3Clmul.KeccakGkr.ProveLayer (keepR keepR_get)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- The entry: the `48` bytes that the pushes write. -/
def pgA : SState := init [48] [(.rsp, .ptr 0 48)]

/-- The arguments' registers. -/
abbrev argRegs : List Reg64 := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- At `8`. -/
def okPA (lf : Leaf) : Bool :=
  decide (lf.stop = .at 8) && writesIn [0] lf.S && decide (lf.S.reg .rsp = some (.ptr 0 (-824))) && keepR argRegs lf.S && wroteAt 0 0 8 (.reg .rbx) lf.S.mem && wroteAt 0 8 8 (.reg .r12) lf.S.mem &&
    wroteAt 0 16 8 (.reg .r13) lf.S.mem && wroteAt 0 24 8 (.reg .r14) lf.S.mem && wroteAt 0 32 8 (.reg .r15) lf.S.mem && wroteAt 0 40 8 (.reg .rbp) lf.S.mem

/-- The state of a walk in the body: the regions' sizes, those only read, the registers, the words, the aliases, the facts. -/
abbrev gS0 (ss ro : List Nat) (known : List (Reg64 × Sym)) (ws : List Write) (al : List (Sym × Nat × Int) := []) (bd : List (Sym × Nat) := []) : SState :=
  withB bd (withV [] (vS ss ro ((.rsp, .ptr 0 16) :: known) ws [] al))

/-- At `14`. -/
def toPB : To where
  stop := .at 14
  regs := [(.rbx, .reg .rsi), (.rsi, .reg .rsi), (.r12, .reg .rdx), (.r14, .reg .rcx)]
  words := [(0, 128, .reg .r9), (0, 480, .reg .r8), (0, 808, .reg .rdi)]
  fr := [(0, 840)]

/-- At `14`, in values. -/
structure At14 [Host] (k : Nat) (c : OCall) (st : MachineState) : Prop where
  at_ : AtL k c c.lines c.mv.taken c.sp c.pf c.h.proof c.σ 14 st
  rbx : reg st.data .rbx = c.ps
  rsi : reg st.data .rsi = c.ps
  r12 : reg st.data .r12 = BitVec.ofNat 64 c.nv
  r14 : reg st.data .r14 = BitVec.ofNat 64 12
  ws : FWs c st.data.dmem [(128, BitVec.ofNat 64 c.col.size), (480, c.colP), (808, c.out)]
  /-- The moved arguments' blocks have the bytes of the entry. -/
  held : BlSame c.mv.taken c.m0.dmem st.data.dmem

/-- The alias of the arguments' words, each a region of its own, from region `r` on. -/
def argAl (r : Nat) : List (Sym × Nat × Int) := [(.ptr 0 896, r, 0), (.ptr 0 904, r + 1, 0), (.ptr 0 912, r + 2, 0)]

/-- At `38`, from the challenge that waited. -/
def toGA : To where
  stop := .at 38
  regs := [(.rax, .lit 24), (.rdx, .lit 0), (.rcx, .var 3), (.rbx, .ptr 1 0), (.r12, .reg .r12), (.r14, .lit 12)]
  words := [(0, 752, .var 0), (0, 760, .var 1), (0, 768, .var 2)]
  fr := [(752, 776)]

/-- At `duplex`. -/
def toGB : To where
  stop := .call duplexSym 32
  rsp := 8
  regs := [(.rdi, .ptr 0 752), (.rsi, .ptr 1 0), (.rbx, .ptr 1 0), (.r12, .reg .r12), (.r14, .lit 12)]

/-- At `38`, after `duplex`. -/
def toGC : To where
  stop := .at 38
  regs := [(.rax, .lit 24), (.rdx, .lit 0), (.rcx, .var 0), (.rbx, .reg .rbx), (.r12, .reg .r12), (.r14, .lit 12)]

/-- **`γ` is drawn** (directive `38`, before the division of `24` by the depth). -/
structure At38 [Host] (k : Nat) (c : OCall) (st : MachineState) : Prop where
  at_ : AtL k c c.lines c.mv.taken (sampled c.sp).2 c.pf c.h.proof c.σ 38 st
  rax : reg st.data .rax = 24
  rdx : reg st.data .rdx = 0
  rcx : reg st.data .rcx = c.ca
  rbx : reg st.data .rbx = c.ps
  r12 : reg st.data .r12 = BitVec.ofNat 64 c.nv
  r14 : reg st.data .r14 = 12
  ws : FWs c st.data.dmem [(128, BitVec.ofNat 64 c.col.size), (480, c.colP), (808, c.out)]
  gamma : EAt st.data.dmem (c.of 736) (sampled c.sp).1
  /-- The moved arguments' blocks have the bytes of the entry. -/
  held : BlSame c.mv.taken c.m0.dmem st.data.dmem

/-- The three words of the arguments as regions. -/
def OCall.argRs (c : OCall) : List (BitVec 64 × Nat) := [(c.argP, 8), (c.argP + 8#64, 8), (c.argP + 16#64, 8)]

end

public section

sym_walk kPA := run code jumpTargets [8] 0 pgA
theorem okPA_run : ∃ lv, run code jumpTargets [8] 0 pgA = some lv ∧ lv.all okPA = true := ⟨_, kPA, by heavy_decide⟩

sym_walk kPB := run code jumpTargets [14] 8 (gS0 [] [] [] [])
theorem okPB_run : ∃ lv, run code jumpTargets [14] 8 (gS0 [] [] [] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toPB].any (·.ok lf)) = true := ⟨_, kPB, by heavy_decide⟩

/-- The frame's alias of the arguments' words. -/
theorem argAl_ok [Kraken.Labels] (c : OCall) (o : Nat) : c.l + BitVec.ofInt 64 ((896 + o : Nat) : Int) = c.argP + BitVec.ofNat 64 o + BitVec.ofInt 64 0 := by
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.ofInt_natCast]
  unfold OCall.l OCall.of OCall.argP
  bv_omega

theorem argAl_ok0 [Kraken.Labels] (c : OCall) : c.l + BitVec.ofInt 64 896 = c.argP + BitVec.ofInt 64 0 := by
  have := argAl_ok c 0
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero c.argP] at this

section
variable [Host] {k : Nat} {c : OCall}

/-- **The registers of the arguments.** -/
theorem OEntry.args (he : OEntry c) : reg c.m0 .rdx = BitVec.ofNat 64 c.nv ∧ reg c.m0 .rcx = BitVec.ofNat 64 12 ∧ reg c.m0 .r9 = BitVec.ofNat 64 c.col.size := by
  obtain ⟨-, -, -, -, h1, h2, h3, -⟩ := he.pre
  have key : ∀ {x : BitVec 64} {n : Nat}, x.toNat = n → x = BitVec.ofNat 64 n := fun h ↦ by rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact ⟨key h1, key h2, key h3⟩

/-- **The prologue.** -/
theorem prologue (hp : Placed code k) (he : OEntry c) {st : MachineState} (h0 : st.data = c.m0) (hpc : st.pc = Host.addrOf (k + 0)) : Eventually (step1 Host.exe) (At14 k c) st := by
  obtain ⟨d, pc⟩ := st
  obtain rfl : d = c.m0 := h0
  obtain ⟨r1, r2, r3, r4, r5⟩ := he.rsp_toNat
  have hst : ∀ q, InRange c.base 48 q → scratch c.m0 c.N q := fun q hq ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq
    exact (ProverX64V3Clmul.KeccakGkr.scratch_iff r1).mpr (by omega)
  have h1 : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (Env.ofMachine c.m0 [(c.base, 48)]).regions[r]? = some (b, n) → r = 0 ∧ b = c.base ∧ n = 48 := fun {r b n} h ↦ by
    cases r with
    | zero => cases h; exact ⟨rfl, rfl, rfl⟩
    | succ r => cases h
  have hwf : (Env.ofMachine c.m0 [(c.base, 48)]).WFRo := by
    refine Env.WF.toWFRo ⟨fun r b n hb ↦ ?_, fun r b n hb i hi ↦ ?_, fun r r' b b' n n' hne hb hb' ↦ ?_⟩
    · obtain ⟨-, rfl, rfl⟩ := h1 hb
      omega
    · obtain ⟨-, rfl, rfl⟩ := h1 hb
      exact he.stack_mapped (scratch_ret (hst _ (inRange_of_lt _ hi)))
    · exact absurd ((h1 hb).1.trans (h1 hb').1.symm) hne
  have hrsp : rspOf c.m0 = c.base + 48#64 := (BitVec.sub_add_cancel _ _).symm
  have hm0 : Match (Env.ofMachine c.m0 [(c.base, 48)]) pgA c.m0 := match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp, trivial⟩ trivial trivial trivial
  obtain ⟨lv, hw, hall⟩ := okPA_run
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm0 fun lf hlf st1 ⟨hm1, _, hpc1⟩ ↦ ?_
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okPA, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1.1.1.1.1.1.1.1]; trivial
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okPA, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, w1⟩, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩ := hl
  rw [h1] at hpc1
  have hk := hm1.kept_ro hwf
  have R1 : ORun c c.lines c.mv.taken c.sp c.pf c.h.proof c.σ st1.data := (ORun.entry he).write he hk (Wk := InRange c.base 48) (fun q hq ↦ get?_of_unwritten hm1 hwf h2 fun r hr b sz hb hin ↦ by
    rw [List.mem_singleton] at hr; subst hr; cases hb; exact hq hin) fun q hq ↦ .inl (hst q hq)
  have hw1 : BlSame c.mv.taken c.m0.dmem st1.data.dmem := fun b hb q hq ↦ get?_of_unwritten hm1 hwf h2 fun r hr b' sz hb' hin ↦ by
    rw [List.mem_singleton] at hr; subst hr; cases hb'; exact ((ORun.entry he).block_off he hb hq).1 (scratch_ret (hst q hin))
  have word : ∀ {o : Nat} {r : Reg64}, o + 8 ≤ 48 → wroteAt 0 o 8 (.reg r) lf.S.mem = true → WordAt st1.data.dmem (c.base + BitVec.ofNat 64 o) 8 (reg c.m0 r).toNat := fun ho hw ↦
    ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm1.bytesAt_write rfl ho (wroteAt_get hw))
  have hr1 : rspOf st1.data = c.l + BitVec.ofNat 64 16 := by
    refine (hm1.regs .rsp _ h3).trans ?_
    show c.base + BitVec.ofInt 64 (-824) = _
    unfold OCall.l OCall.of
    rw [show BitVec.ofInt 64 (-824) = BitVec.ofNat 64 18446744073709550792 by decide]
    bv_omega
  have hdf1 : st1.data.df = false := hm1.df.trans he.df
  have hsv : ∀ {o : Nat} {r : Reg64} {a : BitVec 64}, o + 8 ≤ 48 → wroteAt 0 o 8 (.reg r) lf.S.mem = true → a = c.base + BitVec.ofNat 64 o → WordAt st1.data.dmem a 8 (reg c.m0 r).toNat := fun ho hw e ↦ by
    subst e; exact word ho hw
  have H1 : AtL k c c.lines c.mv.taken c.sp c.pf c.h.proof c.σ 8 st1 := ⟨⟨hr1, hdf1, fun p hp' ↦ by
    simp only [OCall.slots, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv (by decide) w1 (by show _ - _ = _ - _ + _; bv_omega)
    · exact hsv (by decide) w2 (by show _ - _ = _ - _ + _; bv_omega)
    · exact hsv (by decide) w3 (by show _ - _ = _ - _ + _; bv_omega)
    · exact hsv (by decide) w4 (by show _ - _ = _ - _ + _; bv_omega)
    · exact hsv (by decide) w5 (by show _ - _ = _ - _ + _; bv_omega)
    · exact hsv (by decide) w6 (by show _ - _ = _ - _ + _; bv_omega), R1⟩, hpc1⟩
  have kr1 := keepR_get h5 hm1 (m := c.m0) fun _ ↦ rfl
  obtain ⟨a1, a2, a3⟩ := he.args
  refine H1.goW hp he [] (fun _ ↦ 0) (known := []) (vr := []) (bd := []) (dead := []) (al := []) okPB_run trivial rfl trivial (ap_ro (by simp)) trivial trivial trivial trivial trivial trivial ⟨(fun q h ↦ absurd h (heap0 rfl)), trivial⟩
    ⟨fun st2 H2 W ↦ .done _ ⟨H2, ?_, ?_, ?_, ?_, ?_, hw1.trans (W.blocks he R1 (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl)⟩, trivial⟩
  · exact (W.regs (.rbx, .reg .rsi) (by simp [toPB])).trans (kr1 .rsi (by simp))
  · exact (W.regs (.rsi, .reg .rsi) (by simp [toPB])).trans (kr1 .rsi (by simp))
  · exact (W.regs (.r12, .reg .rdx) (by simp [toPB])).trans ((kr1 .rdx (by simp)).trans a1)
  · exact (W.regs (.r14, .reg .rcx) (by simp [toPB])).trans ((kr1 .rcx (by simp)).trans a2)
  · exact W.fws [(128, .reg .r9, _), (480, .reg .r8, _), (808, .reg .rdi, _)] (by simp [toPB]) ⟨(kr1 .r9 (by simp)).trans a3, kr1 .r8 (by simp), kr1 .rdi (by simp), trivial⟩

end

sym_walk kTg := run code jumpTargets [16] 14 (vS [288] [] [(.rsp, .ptr 0 16), (.rsi, .ptr 1 0)] [⟨1, 0, 8, .var 0⟩])
theorem okTg : ∃ lv, run code jumpTargets [16] 14 (vS [288] [] [(.rsp, .ptr 0 16), (.rsi, .ptr 1 0)] [⟨1, 0, 8, .var 0⟩]) = some lv ∧ lv.all (okTag .rsi 16) = true := ⟨_, kTg, by heavy_decide⟩

sym_walk kGA := run code jumpTargets [38] 16 (gS0 [288, 8, 8, 8] [1, 2, 3, 4] [(.rbx, .ptr 1 0), (.r14, .lit 12), (.rax, .lit 1)] [⟨1, 8, 8, .var 0⟩, ⟨1, 16, 8, .var 1⟩, ⟨1, 24, 8, .var 2⟩, ⟨2, 0, 8, .var 3⟩] (argAl 2) [frAl])
theorem okGA : ∃ lv, run code jumpTargets [38] 16 (gS0 [288, 8, 8, 8] [1, 2, 3, 4] [(.rbx, .ptr 1 0), (.r14, .lit 12), (.rax, .lit 1)] [⟨1, 8, 8, .var 0⟩, ⟨1, 16, 8, .var 1⟩, ⟨1, 24, 8, .var 2⟩, ⟨2, 0, 8, .var 3⟩] (argAl 2) [frAl]) = some lv ∧
    lv.all (fun lf ↦ deadLf [] lf || [toGA].any (·.ok lf)) = true := ⟨_, kGA, by heavy_decide⟩

sym_walk kGB := run code jumpTargets [38] 16 (vS [288] [1] [(.rsp, .ptr 0 16), (.rbx, .ptr 1 0), (.r14, .lit 12), (.rax, .lit 0)] [])
theorem okGB : ∃ lv, run code jumpTargets [38] 16 (vS [288] [1] [(.rsp, .ptr 0 16), (.rbx, .ptr 1 0), (.r14, .lit 12), (.rax, .lit 0)] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toGB].any (·.ok lf)) = true :=
  ⟨_, kGB, by heavy_decide⟩

sym_walk kGC := run code jumpTargets [38] 32 (gS0 [8, 8, 8] [1, 2, 3] [(.r14, .lit 12)] [⟨1, 0, 8, .var 0⟩] (argAl 1))
theorem okGC : ∃ lv, run code jumpTargets [38] 32 (gS0 [8, 8, 8] [1, 2, 3] [(.r14, .lit 12)] [⟨1, 0, 8, .var 0⟩] (argAl 1)) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toGC].any (·.ok lf)) = true :=
  ⟨_, kGC, by heavy_decide⟩

section
variable [Kraken.Labels] {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData}

/-- An argument on the stack keeps its value: the addresses of the claim, of `eq` and of the `AtInstance`. -/
theorem ORun.arg_words (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) :
    WordAt d.dmem c.argP 8 c.ca.toNat ∧ WordAt d.dmem (c.argP + 8#64) 8 c.ea.toNat ∧ WordAt d.dmem (c.argP + 16#64) 8 c.ia.toNat := by
  obtain ⟨-, w1, w2, w3, -⟩ := he.pre
  have key : ∀ (o : Nat) (a : BitVec 64) (v : Nat), o + 8 ≤ 24 → a = c.argP + BitVec.ofNat 64 o → WordAt c.m0.dmem a 8 v → WordAt d.dmem a 8 v := fun o a v ho e hw ↦ hw.of_agree fun i hi ↦ by
    rw [e, Prove.add_add_ofNat]
    exact h.args_get he (inRange_of_lt _ (by omega))
  refine ⟨key 0 _ _ (by decide) (by simp) ?_, key 8 _ _ (by decide) rfl ?_, key 16 _ _ (by decide) rfl ?_⟩
  · exact w1
  · rw [OCall.argP, BitVec.add_assoc]; exact w2
  · rw [OCall.argP, BitVec.add_assoc]; exact w3

/-- The three words of the arguments as regions of a walk. -/
theorem ORun.arg_regs (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) : ∀ r ∈ c.argRs, Reg1 c.dc d r := by
  obtain ⟨-, hl⟩ := he.l_ok
  obtain ⟨-, r2, -, -, r5⟩ := he.rsp_toNat
  have h1 := he.rsp_toNat.1
  have h16 := he.rsp16
  have key : ∀ o, o = 0 ∨ o = 8 ∨ o = 16 → Reg1 c.dc d (c.argP + BitVec.ofNat 64 o, 8) := fun o ho ↦ by
    have hm : ∀ i < 8, InRange c.argP 24 (c.argP + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega)
    have hal : (c.argP + BitVec.ofNat 64 o).toNat % 8 = 0 ∧ ((c.argP + BitVec.ofNat 64 o).toNat < 24 ∨ (rspOf c.m0).toNat < (c.argP + BitVec.ofNat 64 o).toNat) := by
      unfold OCall.argP
      generalize rspOf c.m0 = x at *
      rcases ho with rfl | rfl | rfl <;> constructor <;> bv_omega
    refine ⟨by show 0 < 8; decide, fun i hi ↦ by rw [h.args_get he (hm i hi)]; exact he.args_mapped (hm i hi), ?_, fun q hq hin ↦ ?_⟩
    · show (c.argP + BitVec.ofNat 64 o).toNat + 8 ≤ 2 ^ 64
      have := (c.argP + BitVec.ofNat 64 o).isLt
      omega
    · have hin' : InRange c.l 840 q := hin
      have hq' : InRange (c.argP + BitVec.ofNat 64 o) 8 q := hq
      have := (c.argP + BitVec.ofNat 64 o).isLt
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hin' hq'
      omega
  intro r hr
  simp only [OCall.argRs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · have := key 0 (.inl rfl); rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · exact key 8 (.inr (.inl rfl))
  · exact key 16 (.inr (.inr rfl))

omit [Kraken.Labels] in
/-- **An element from its bytes.** -/
theorem eAt_of_bytes {dm : DataMem} {a : BitVec 64} {x : E} (h : BytesAt dm a x.toBytes) : EAt dm a x := by
  have key : ∀ (o : Nat) (v : BitVec 64), o + 8 ≤ 24 → (∀ t < 8, Sym.byteOf v t = x.toBytes.getD (o + t) 0) → WordAt dm (a + BitVec.ofNat 64 o) 8 v.toNat := fun o v ho hv ↦
    ProverX64V3Clmul.Trace.wordAt_of_bytesAt fun t ht ↦ by
      have ht' : t < 8 := by simpa using ht
      have hl : o + t < x.toBytes.length := by show _ < 24; omega
      rw [Prove.add_add_ofNat, h (o + t) hl, List.getElem_map, List.getElem_range, hv t (by simpa using ht), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
      rfl
  have h0 := key 0 _ (by decide) fun t ht ↦ by rw [Nat.zero_add]; exact (ProverAsm.Bus.X64.Table.Prove.limb_bytes x ht).1
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  exact ⟨h0, key 8 _ (by decide) fun t ht ↦ (ProverAsm.Bus.X64.Table.Prove.limb_bytes x ht).2.1, key 16 _ (by decide) fun t ht ↦ (ProverAsm.Bus.X64.Table.Prove.limb_bytes x ht).2.2⟩

end

section
variable [Host] {k : Nat} {c : OCall}

/-- **`γ` is drawn**: the challenge that waited, or `duplex`'s. -/
theorem gamma_run (hdup : DuplexSpec) (hp : Placed code k) (he : OEntry c) {st : MachineState} (H : At14 k c st) : Eventually (step1 Host.exe) (At38 k c) st := by
  refine H.at_.tag hp he (by simp [noRax]) H.rsi okTg fun st1 H1 hax hr L1 hre1 ↦ ?_
  have hF1 : FWs c st1.data.dmem _ := H.ws.keep L1 (offW_of rfl)
  have b1 : reg st1.data .rbx = c.ps := (hr .rbx (by simp [noRax])).trans H.rbx
  have b12 : reg st1.data .r12 = _ := (hr .r12 (by simp [noRax])).trans H.r12
  have b14 : reg st1.data .r14 = _ := (hr .r14 (by simp [noRax])).trans H.r14
  have hAR := H1.run.arg_regs he
  have d1 : BlSame c.mv.taken c.m0.dmem st1.data.dmem := H.at_.run.held he (fun _ h ↦ h) H.held L1 fun b hb q hq ↦ ⟨id, fun h ↦ (H.at_.run.blOff b hb q hq).2.1 (Nat.lt_of_lt_of_le h (by decide : 8 ≤ psSize))⟩
  cases hg : c.sp.ground with
  | some x =>
    have hs := sampled_some hg
    obtain ⟨g0, g1, g2⟩ := eAt_of_bytes (H.at_.run.ps_ground hg)
    have keep : ∀ (o v : Nat), 8 ≤ o → o + 8 ≤ 288 → WordAt st.data.dmem (c.ps + BitVec.ofNat 64 o) 8 v → WordAt st1.data.dmem (c.ps + BitVec.ofNat 64 o) 8 v := fun o v h8 h288 hw ↦ hw.of_agree fun i hi ↦ by
      have hn := he.psNoWrap
      have hin : InRange c.ps psSize (c.ps + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (show _ < 288 by omega)
      have hoff := H.at_.run.fix_off he (.inr (.inl (.inl hin)))
      refine (L1.keep _ ⟨⟨?_, fun ho ↦ hoff (.inl ho), fun hs ↦ (he.psOff _ (.inl hin)).1 (he.stk_ret hs)⟩, id, fun h' ↦ ?_⟩).1
      · refine Classical.byContradiction fun hn ↦ hoff (.inr ?_)
        cases hq' : st.data.dmem.get? (c.ps + BitVec.ofNat 64 o + BitVec.ofNat 64 i) <;> simp_all
      · unfold InRange at h'
        unfold NoWrap at hn
        have : psSize = 288 := rfl
        bv_omega
    have e8 : c.ps + 8#64 + 8#64 = c.ps + BitVec.ofNat 64 16 := by rw [BitVec.add_assoc]; rfl
    have e16 : c.ps + 8#64 + 16#64 = c.ps + BitVec.ofNat 64 24 := by rw [BitVec.add_assoc]; rfl
    rw [e8] at g1
    rw [e16] at g2
    have hax' : reg st1.data .rax = 1 := by rw [hax, tagOf, hg]; rfl
    refine H1.goW hp he ((c.ps, 288) :: c.argRs) (vals [(ProverAsm.Mle.F192.ofE x).c0, (ProverAsm.Mle.F192.ofE x).c1, (ProverAsm.Mle.F192.ofE x).c2, c.ca]) okGA ⟨rfl, rfl, rfl, rfl, trivial⟩ rfl
      ⟨H1.run.ps_reg he, hAR _ (by simp [OCall.argRs]), hAR _ (by simp [OCall.argRs]), hAR _ (by simp [OCall.argRs]), trivial⟩ (ap_ro (by simp [OCall.argRs]; decide))
      ⟨b1.trans (BitVec.add_zero _).symm, b14, hax', trivial⟩ ⟨keep 8 _ (by decide) (by decide) g0, keep 16 _ (by decide) (by decide) g1, keep 24 _ (by decide) (by decide) g2, ?_, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ trivial
      ⟨frAl_ok he, trivial⟩ trivial ⟨(fun q h ↦ absurd h (heap0 rfl)), trivial⟩ ⟨fun st2 H2 W ↦ .done _ ?_, trivial⟩
    · show WordAt _ (c.argP + BitVec.ofNat 64 0) 8 _
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact (H1.run.arg_words he).1
    · exact argAl_ok0 c
    · exact argAl_ok c 8
    · exact argAl_ok c 16
    · have hw := W.fws [(752, .var 0, _), (760, .var 1, _), (768, .var 2, _)] (by simp [toGA]) ⟨rfl, rfl, rfl, trivial⟩
      refine ⟨hs ▸ H2, W.regs (.rax, .lit 24) (by simp [toGA]), W.regs (.rdx, .lit 0) (by simp [toGA]), W.regs (.rcx, .var 3) (by simp [toGA]), (W.regs (.rbx, .ptr 1 0) (by simp [toGA])).trans (BitVec.add_zero _), (W.regs (.r12, .reg .r12) (by simp [toGA])).trans b12,
        W.regs (.r14, .lit 12) (by simp [toGA]), W.fwKeep hF1, ?_, d1.trans (W.blocks he H1.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl)⟩
      rw [hs, of_eq]
      have e : ∀ o : Nat, c.l + BitVec.ofNat 64 (736 + 16) + BitVec.ofNat 64 o = c.l + BitVec.ofNat 64 (752 + o) := fun o ↦ Prove.add_add_ofNat _ _ _
      exact ⟨hw.get 0 rfl, (e 8).symm ▸ hw.get 1 rfl, (e 16).symm ▸ hw.get 2 rfl⟩
  | none =>
    have hax' : reg st1.data .rax = 0 := by rw [hax, tagOf, hg]; rfl
    have hT := taken_none hg
    rw [hT] at H1
    refine H1.go hp he [(c.ps, 288)] [1] (fun _ ↦ 0) (Host.addrOf (k + 32)).toBitVec (known := [(.rbx, .ptr 1 0), (.r14, .lit 12), (.rax, .lit 0)]) okGB ⟨rfl, trivial⟩ ⟨H1.run.ps_reg he, trivial⟩ (ap_ro (by simp))
      ⟨b1.trans (BitVec.add_zero _).symm, b14, hax', trivial⟩ trivial trivial trivial trivial ⟨rfl, trivial⟩ ⟨(fun q h ↦ absurd h (heap0 rfl)), trivial⟩ ⟨fun st2 W _ ↦ ?_, trivial⟩
    have H2 := W.call he H1 (fun q h ↦ absurd h (heap0 rfl)) rfl rfl
    have hF2 := W.fwKeep hF1
    refine H2.run.duplex hdup he H2.rsp H2.df H2.pc (o := 752) ((W.regs (.rdi, .ptr 0 752) (by simp [toGB])).trans rfl) ((W.regs (.rsi, .ptr 1 0) (by simp [toGB])).trans (BitVec.add_zero _)) (by decide) (by decide) hg
      fun st3 hpc3 hsv R3 L3 hx ↦ ?_
    have hpsr : ∀ q, InRegions (c.h.proof.block 1) q ∨ InRange c.ps psSize q → ¬scratchRet c.m0 c.N q := fun q hq ↦ (he.psOff q (hq.symm.imp_right block_blocks)).1
    have H3 := H2.back he hpc3 L3 hpsr R3
    have hF3 := hF2.keep L3 (offW_of rfl)
    have d3 : BlSame c.mv.taken c.m0.dmem st3.data.dmem := H2.run.held he (fun _ h ↦ h) (d1.trans (W.blocks he H1.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl)) L3 fun b hb q hq ↦ ⟨fun h ↦ (H2.run.blOff b hb q hq).2.2 (block_blocks h), (H2.run.blOff b hb q hq).2.1⟩
    have kr : ∀ r, calleeSaved r = true → ∀ v, reg st2.data r = v → reg st3.data r = v := fun r h v e ↦ (hsv r h).trans e
    have hA3 := H3.run.arg_regs he
    have d14 : reg st3.data .r14 = BitVec.ofNat 64 12 := kr .r14 rfl _ (W.regs (.r14, .lit 12) (by simp [toGB]))
    refine H3.goW hp he c.argRs (vals [c.ca]) okGC ⟨rfl, rfl, rfl, trivial⟩ rfl ⟨hA3 _ (by simp [OCall.argRs]), hA3 _ (by simp [OCall.argRs]), hA3 _ (by simp [OCall.argRs]), trivial⟩ (ap_ro (by simp [OCall.argRs]; decide))
      ⟨d14, trivial⟩ ⟨?_, trivial⟩ ⟨argAl_ok0 c, argAl_ok c 8, argAl_ok c 16, trivial⟩ trivial trivial trivial ⟨(fun q h ↦ absurd h (heap0 rfl)), trivial⟩ ⟨fun st4 H4 W4 ↦ .done _ ?_, trivial⟩
    · show WordAt _ (c.argP + BitVec.ofNat 64 0) 8 _
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact (H3.run.arg_words he).1
    · refine ⟨H4, W4.regs (.rax, .lit 24) (by simp [toGC]), W4.regs (.rdx, .lit 0) (by simp [toGC]), W4.regs (.rcx, .var 0) (by simp [toGC]), (W4.regs (.rbx, .reg .rbx) (by simp [toGC])).trans (kr .rbx rfl _ ((W.regs (.rbx, .ptr 1 0) (by simp [toGB])).trans (BitVec.add_zero _))),
        (W4.regs (.r12, .reg .r12) (by simp [toGC])).trans (kr .r12 rfl _ ((W.regs (.r12, .reg .r12) (by simp [toGB])).trans b12)), W4.regs (.r14, .lit 12) (by simp [toGC]), W4.fwKeep hF3, ?_, d3.trans (W4.blocks he H3.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl)⟩
      have hg3 := eAt_of_bytes hx
      rw [of_eq]
      have e : ∀ o : Nat, c.l + BitVec.ofNat 64 (736 + 16) + BitVec.ofNat 64 o = c.l + BitVec.ofNat 64 (752 + o) := fun o ↦ Prove.add_add_ofNat _ _ _
      have hF : FWs c st3.data.dmem [(752, _), (760, _), (768, _)] := FWs.cons hg3.1 (FWs.cons (by rw [← e 8]; exact hg3.2.1) (FWs.cons (by rw [← e 16]; exact hg3.2.2) FWs.nil))
      have hw := W4.fwKeep hF
      exact ⟨hw.get 0 rfl, (e 8).symm ▸ hw.get 1 rfl, (e 16).symm ▸ hw.get 2 rfl⟩

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.prologue
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.gamma_run
