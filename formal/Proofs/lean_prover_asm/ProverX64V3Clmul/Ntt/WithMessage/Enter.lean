module

public import ProverX64V3Clmul.Ntt.WithMessage.Args
public import ProverX64V3Clmul.Ntt.WithMessage.Open
public import ProverAsm.Whir.X64.RecDrain.Facts
public import ProverX64V3Clmul.Runtime.LibraryContracts
import all ProverX64V3Clmul.Ntt.WithMessage.Walks
import ProverAsm.Heavy

/-!
# `DeepPass::with_message`: from the entry to the dispatch's head

- `Body`: what the frame keeps from the prologue to the return: the job's words, the saved registers and the return
  address.
- `enter`: from the entry to the call of `__tls_get_addr`. `Mid.call`: the record across the call.
- `At56`: the state at the head (56). `to_head`: the entry reaches it. `At56.headK`: it is the kit's head.
-/

namespace ProverX64V3Clmul.Ntt.WithMessage

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Ntt.DeepPassWithMessage (code)
open ProverX64V3Clmul.Runtime (wroteAt keepsOff)

set_option Elab.async false

@[expose] public section

/-- The saved registers, each with its word's offset in the frame. -/
def savedRegs : List (Reg64 × Nat) := [(.rbx, 248), (.r12, 256), (.r13, 264), (.r14, 272), (.r15, 280), (.rbp, 288)]

/-- **What the frame keeps** from the prologue to the return. -/
structure Body (c : WCall) (d : DataMem) : Prop where
  words : FrameWords c d
  saved : ∀ y ∈ savedRegs, WordAt d (c.fr y.2) 8 (reg c.m0 y.1).toNat
  ret : ∀ i < 8, d.get? (c.fr (296 + i)) = c.m0.dmem.get? (c.fr (296 + i))

/-- The words that the code before the call writes in the frame, each with its offset. -/
def enterW : List (Nat × Sym) :=
  [(128, .ptr 0 80), (136, .ptr 0 112), (144, .ptr 0 104), (152, .reg .rcx), (160, .reg .r8), (168, .reg .rsi),
    (176, .ptr 0 56), (184, .ptr 0 64), (192, .ptr 0 72), (200, .ptr 0 88), (208, .ptr 0 224), (216, .ptr 0 96),
    (56, .load 1 0 8), (64, .load 1 8 8), (72, .load 1 24 8), (80, .load 1 48 8), (88, .load 1 56 8), (96, .load 1 40 8),
    (104, .reg .r8), (224, .load 1 64 8), (232, .load 1 72 8)] ++ savedRegs.map fun y => (y.2, .reg y.1)

/-- The byte that says that there is no output buffer, as the code makes it. -/
def noOutS : Sym := .un .trunc .W8 (.bin .merge .W8 (.load 1 40 8) (.lit 2))

/-- **The walk's leaf** at the call of `__tls_get_addr`. -/
def enterGood (lf : Leaf) : Bool :=
  decide (lf.stop = .call "__tls_get_addr@PLT" 56) && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
    decide (lf.S.reg .rdi = some (.label inTaskTlsIndexLabel)) && decide (lf.S.reg .r14 = some (.load 1 56 8)) &&
    ProverX64V3Clmul.Trace.writesIn [0] lf.S && enterW.all (fun y => wroteAt 0 y.1 8 y.2 lf.S.mem) &&
    wroteAt 0 120 1 noOutS lf.S.mem && keepsOff 0 304 [(0, 296)] lf.S.mem

/-- The entry's environment. -/
def enterEnv [Host] (k : Nat) (c : WCall) : Env :=
  { Env.ofMachine c.m0 [(c.base, 304), (c.a.self, 80)] (fun _ => 0) (Host.addrOf (k + 56)).toBitVec with roRegions := [1] }

/-- **After the walk** to the call of `__tls_get_addr`. -/
structure AtTls [Kraken.Labels] (c : WCall) (d : MachineData) : Prop where
  rsp : rspOf d = c.base + 8#64
  rdi : reg d .rdi = addrOf inTaskTlsIndexLabel
  r14 : reg d .r14 = BitVec.ofNat 64 (c.a.N - c.k)
  df : d.df = false
  body : Body c d.dmem
  mid : Mid c c.σ d.dmem
  clear : d.dmem.get? c.it = some 0

/-- **At the head of the dispatch** (56), the runtime at `σ'`. -/
structure At56 [Host] (c : WCall) (k : Nat) (σ' : RtState) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 56)
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  rax : reg st.data .rax = c.sc.tbs 0
  r14 : reg st.data .r14 = BitVec.ofNat 64 (c.a.N - c.k)
  mid : Mid c σ' st.data.dmem
  clear : st.data.dmem.get? c.it = some 0
  body : Body c st.data.dmem

end

public section

theorem noOut_byte (x : BitVec 64) : Sym.byteOf (UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 2))) 0 = 2 := by
  have h : ∀ y : BitVec 64, y.setWidth 8 = 2#8 → Sym.byteOf y 0 = 2 := fun y hy => by
    have := congrArg BitVec.toNat hy
    rw [BitVec.toNat_setWidth] at this
    apply UInt8.toNat_inj.mp
    simpa [Sym.byteOf] using this
  apply h
  simp only [UnOp.apply, BinOp.apply, BitVec.replaceLow, ext, low]
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth]
  have h1 : ((x.drop Width.W8.bits).append (BitVec.setWidth Width.W8.bits 2#64)).getLsbD i = (2#8).getLsbD i := by
    rw [show ∀ {a b : Nat} (p : BitVec a) (q : BitVec b), p.append q = p ++ q from fun _ _ => rfl, BitVec.getLsbD_append,
      ite_eq_left (show i < Width.W8.bits from hi)]
    rfl
  rw [h1, decide_eq_true (show i < 64 by omega), decide_eq_true (show i < Width.W8.bits from hi)]
  simp [BitVec.getLsbD_eq_getElem hi]

theorem word_of {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) : WordAt d a 8 v :=
  ProverAsm.Runtime.wordAt_of_digits (h.1.trans_eq (by decide)) fun i hi => by
    rw [ProverAsm.Bus.X64.bytes_of_usizeAt h i hi]
    simp only [Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1, Nat.pow_mul]

/-- The number of tasks, as the code computes it. -/
theorem tasks_sym : ∀ j < 49, BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BinOp.apply .and .W32 (BitVec.ofNat 64 j) (BitVec.ofNat 64 63)) =
      BitVec.ofNat 64 (2 ^ j) ∧
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (BitVec.ofNat 64 j) (BitVec.ofNat 64 63)) (BitVec.ofNat 64 0) = decide (2 ^ j < 2) := by
  decide +kernel

theorem Body.keep {c : WCall} {d d' : DataMem} (h : Body c d)
    (hs : ∀ i, 56 ≤ i → i < 304 → d'.get? (c.fr i) = d.get? (c.fr i)) : Body c d' := by
  have w : ∀ {o v : Nat}, 56 ≤ o ∧ o + 8 ≤ 304 → WordAt d (c.fr o) 8 v → WordAt d' (c.fr o) 8 v := fun {o v} ho hw =>
    hw.of_agree fun i hi => by
      have e : c.fr o + BitVec.ofNat 64 i = c.fr (o + i) := by
        unfold WCall.fr
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [e]
      exact hs _ (by omega) (by omega)
  have u : ∀ {o v : Nat}, 56 ≤ o ∧ o + 8 ≤ 304 → UsizeAt d (c.fr o) v → UsizeAt d' (c.fr o) v := fun {o v} ho hw =>
    ProverAsm.Bus.X64.UsizeAt.of_eq hw fun i hi => by
      have e : c.fr o + BitVec.ofNat 64 i = c.fr (o + i) := by
        unfold WCall.fr
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [e]
      exact hs _ (by omega) (by omega)
  refine ⟨⟨fun y hy => ?_, fun y hy => ?_, (hs 120 (by decide) (by decide)).trans h.words.out⟩, fun y hy => w ?_ (h.saved y hy),
    fun i hi => (hs _ (by omega) (by omega)).trans (h.ret i hi)⟩
  · have hv := h.words.env y hy
    have e : ∀ o, off (c.fr 128) o = c.fr (128 + o) := fun o => by
      unfold WCall.fr off
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e] at hv ⊢
    refine u ?_ hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  · refine u (o := y.1) ?_ (h.words.nums y hy)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  · exact (show ∀ y ∈ savedRegs, 56 ≤ y.2 ∧ y.2 + 8 ≤ 304 by decide) y hy

section
variable [Host] {c : WCall} {StpS : MachineState → Prop} {Bad : BitVec 64 → Prop} {k Sc : Nat} {σ' : RtState}

/-- The pass's record, as numbers. -/
theorem WCall.Pre.record_word (p : c.Pre StpS Bad Host.exe) {o v : Nat}
    (h : (o, v) ∈ [(0, c.a.N), (8, c.a.numNtts), (16, c.a.start), (24, c.a.start), (40, c.k), (48, c.a.numNtts * 2 ^ c.k),
      (56, c.a.N - c.k), (64, c.a.sink.data.toNat), (72, c.a.sink.vtable.toNat)]) :
    (enterEnv k c).load 1 o 8 = BitVec.ofNat 64 v ∧ v < 2 ^ 64 := by
  have hu := p.record (o, v) h
  exact ⟨ProverX64V3Clmul.Trace.eval_load (env := enterEnv k c) (r := 1) (off := o)
    (word_of hu), hu.1⟩

/-- The record's bytes are data memory. -/
theorem WCall.Pre.self_mapped (p : c.Pre StpS Bad Host.exe) : Mapped c.m0.dmem c.a.self 80 := by
  intro i hi
  have e : ∀ o, o ≤ i → c.a.self + BitVec.ofNat 64 i = off c.a.self o + BitVec.ofNat 64 (i - o) := fun o ho => by
    unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' ho]
  have w : ∀ o v, (o, v) ∈ [(0, c.a.N), (8, c.a.numNtts), (16, c.a.start), (24, c.a.start), (40, c.k),
      (48, c.a.numNtts * 2 ^ c.k), (56, c.a.N - c.k), (64, c.a.sink.data.toNat), (72, c.a.sink.vtable.toNat)] →
      o ≤ i → i < o + 8 → (c.m0.dmem.get? (c.a.self + BitVec.ofNat 64 i)).isSome := fun o v h h1 h2 => by
    rw [e o h1, show c.m0.dmem.get? _ = _ from ProverAsm.Bus.X64.bytes_of_usizeAt (p.record (o, v) h) (i - o) (by omega)]
    rfl
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨
    (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) ∨ (64 ≤ i ∧ i < 72) ∨ (72 ≤ i ∧ i < 80)) with
    h | h | h | h | h | h | h | h | h | h
  · exact w 0 _ (.head _) (by omega) (by omega)
  · exact w 8 _ (.tail _ (.head _)) (by omega) (by omega)
  · exact w 16 _ (.tail _ (.tail _ (.head _))) (by omega) (by omega)
  · exact w 24 _ (.tail _ (.tail _ (.tail _ (.head _)))) (by omega) (by omega)
  · rw [e 32 (by omega)]
    exact p.recordPad _ (by omega)
  · exact w 40 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by omega) (by omega)
  · exact w 48 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by omega) (by omega)
  · exact w 56 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (by omega) (by omega)
  · exact w 64 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (by omega) (by omega)
  · exact w 72 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (by omega) (by omega)

/-- The entry's memory is well formed. -/
theorem enter_wf (p : c.Pre StpS Bad Host.exe) (hS : 296 ≤ c.S) : (enterEnv k c).WFRo := by
  have hb := base_toNat p hS
  obtain ⟨g1, g2, g3⟩ := p.geo
  have hself : (c.a.self, 80) ∈ c.args := List.mem_append_left _ List.mem_cons_self
  obtain ⟨⟨o1, o1'⟩, -, -⟩ := p.regions.1.1 _ hself
  have frS : ∀ {q}, InRange c.base 304 q → scratchRet c.m0 c.S q := fun {q} hq => by
    rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq
    exact p.stk_iff.2 (by omega)
  have a01 : Apart c.base 304 c.a.self 80 := ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide)
    fun i hi hx => (p.arg_off ⟨_, hself, ProverX64V3Clmul.Runtime.inRange_add (by omega) hi⟩).1 (frS hx)
  refine Env.wf_of_ro ⟨⟨fun i hi => p.stk_some (frS (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)), by
    unfold NoWrap
    show c.base.toNat + 304 ≤ 2 ^ 64
    omega⟩, ⟨p.self_mapped, o1⟩, trivial⟩ ?_
  intro r r' b b' n n' hr hne h1 h2
  have hr1 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
  have hr2 : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
  have hr : r ∉ [1] := hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  obtain rfl : r = 0 := by omega
  obtain rfl : r' = 1 := by omega
  cases h1; cases h2
  exact a01

/-- The entry is the walk's start. -/
theorem enter_match (p : c.Pre StpS Bad Host.exe) (hS : 296 ≤ c.S) : Match (enterEnv k c) enterS c.m0 := by
  have hb := base_toNat p hS
  obtain ⟨g1, g2, g3⟩ := p.geo
  have top : c.base + BitVec.ofNat 64 296 = rspOf c.m0 := BitVec.sub_add_cancel _ _
  refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, p.noOut, trivial⟩ trivial ⟨?_, trivial⟩ trivial
  · show rspOf c.m0 = c.base + BitVec.ofInt 64 296
    exact top.symm
  · show reg c.m0 .rdi = c.a.self + BitVec.ofInt 64 0
    rw [p.self]
    exact (ProverX64V3Clmul.Trace.add_ofInt_zero _).symm
  · show (BinOp.apply .and .W64 (c.base + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
    have hz : c.base + BitVec.ofInt 64 0 = c.base := ProverX64V3Clmul.Trace.add_ofInt_zero _
    rw [hz]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega

/-- What the walk's leaf says of the machine. -/
theorem enter_after (p : c.Pre StpS Bad Host.exe) (hS : 296 ≤ c.S) {S' : SState} {d : MachineData}
    (hm : Match (enterEnv k c) S' d) (g2' : S'.reg .rsp = some (.ptr 0 8))
    (g3' : S'.reg .rdi = some (.label inTaskTlsIndexLabel)) (g4' : S'.reg .r14 = some (.load 1 56 8))
    (hwi : ProverX64V3Clmul.Trace.writesIn [0] S' = true)
    (hws : enterW.all (fun y => wroteAt 0 y.1 8 y.2 S'.mem) = true) (hno : wroteAt 0 120 1 noOutS S'.mem = true)
    (hkp : keepsOff 0 304 [(0, 296)] S'.mem = true) : AtTls c d := by
  have hb := base_toNat p hS
  obtain ⟨g1, g2, g3⟩ := p.geo
  have hr0 : (enterEnv k c).regions[0]? = some (c.base, 304) := rfl
  have hwf := enter_wf (k := k) p hS
  have frS : ∀ {q}, InRange c.base 304 q → scratchRet c.m0 c.S q := fun {q} hq => by
    rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq
    exact p.stk_iff.2 (by omega)
  have hout : ∀ q, ¬ InRange c.base 304 q → d.dmem.get? q = c.m0.dmem.get? q := fun q hq =>
    ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi fun r hr b sz hb hin => by
      obtain rfl := List.mem_singleton.mp hr
      rw [hr0] at hb
      cases hb
      exact hq hin
  have hword : ∀ y ∈ enterW, WordAt d.dmem (c.fr y.1) 8 (y.2.eval (enterEnv k c)).toNat := fun y hy =>
    ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm.bytesAt_write hr0
      ((show ∀ y ∈ enterW, y.1 + 8 ≤ 304 by decide) y hy) (ProverX64V3Clmul.Runtime.wroteAt_get (List.all_eq_true.mp hws y hy)))
  have hptr : ∀ o : Nat, (Sym.ptr 0 o).eval (enterEnv k c) = c.fr o := fun o => by
    show c.base + BitVec.ofInt 64 o = c.base + BitVec.ofNat 64 o
    rw [BitVec.ofInt_natCast]
  have uz : ∀ {o v : Nat}, v < 2 ^ 64 → WordAt d.dmem (c.fr o) 8 (BitVec.ofNat 64 v).toNat → UsizeAt d.dmem (c.fr o) v :=
    fun {o v} hv hw => by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at hw
      exact ProverAsm.Bus.X64.usizeAt_of_wordAt hw hv
  have ux : ∀ {o : Nat} {x : BitVec 64}, WordAt d.dmem (c.fr o) 8 x.toNat → UsizeAt d.dmem (c.fr o) x.toNat :=
    fun hw => ProverAsm.Bus.X64.usizeAt_of_wordAt hw (BitVec.isLt _)
  have rw' := fun {o v : Nat} h => p.record_word (k := k) (o := o) (v := v) h
  have hr8 : reg c.m0 .r8 = BitVec.ofNat 64 c.a.rows.length := by
    rw [← p.msgLen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlen : c.a.rows.length < 2 ^ 64 := by rw [← p.msgLen]; exact BitVec.isLt _
  have e128 : ∀ o, off (c.fr 128) o = c.fr (128 + o) := fun o => by
    unfold WCall.fr off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload : ∀ {o o' v : Nat}, (o, Sym.load 1 o' 8) ∈ enterW → (o', v) ∈ [(0, c.a.N), (8, c.a.numNtts), (16, c.a.start), (24, c.a.start),
      (40, c.k), (48, c.a.numNtts * 2 ^ c.k), (56, c.a.N - c.k), (64, c.a.sink.data.toNat), (72, c.a.sink.vtable.toNat)] →
      UsizeAt d.dmem (c.fr o) v := fun {o o' v} h1 h2 => by
    have hw := hword _ h1
    obtain ⟨r1, r2⟩ := rw' h2
    rw [show (Sym.load 1 o' 8).eval (enterEnv k c) = _ from r1] at hw
    exact uz r2 hw
  have hp' : ∀ {o o' : Nat}, (o, Sym.ptr 0 o') ∈ enterW → UsizeAt d.dmem (c.fr o) (c.fr o').toNat := fun {o o'} h1 => by
    have hw := hword _ h1
    rw [show (o, Sym.ptr 0 (o' : Int)).2.eval (enterEnv k c) = _ from hptr o'] at hw
    exact ux hw
  have hreg : ∀ {o : Nat} {r : Reg64}, (o, Sym.reg r) ∈ enterW → WordAt d.dmem (c.fr o) 8 (reg c.m0 r).toNat := fun {o r} h1 => by
    have h := hword (o, Sym.reg r) h1
    exact h
  have same : SameOutside c.m0.dmem d.dmem fun q => scratchRet c.m0 c.S q ∨ q = c.it := fun q hq =>
    hout q fun hx => hq (.inl (frS hx))
  have hsp : rspOf d = c.base + 8#64 := (hm.regs .rsp _ g2').trans (hptr 8)
  have h56 : (56, c.a.N - c.k) ∈ [(0, c.a.N), (8, c.a.numNtts), (16, c.a.start), (24, c.a.start), (40, c.k),
      (48, c.a.numNtts * 2 ^ c.k), (56, c.a.N - c.k), (64, c.a.sink.data.toNat), (72, c.a.sink.vtable.toNat)] :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have h14 : reg d .r14 = BitVec.ofNat 64 (c.a.N - c.k) := (hm.regs .r14 _ g4').trans (rw' h56).1
  refine ⟨hsp, hm.regs .rdi _ g3', h14,
    hm.df.trans p.df, ⟨⟨fun y hy => ?_, fun y hy => ?_, ?_⟩, fun y hy => ?_, fun i hi => ?_⟩, ?_, ?_⟩
  · rw [e128]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hp' (List.mem_of_getElem? (i := 0) rfl)
    · exact hp' (List.mem_of_getElem? (i := 1) rfl)
    · exact hp' (List.mem_of_getElem? (i := 2) rfl)
    · have := hreg (o := 152) (r := .rcx) (List.mem_of_getElem? (i := 3) rfl)
      rw [p.msgPtr] at this
      exact ux this
    · have := hreg (o := 160) (r := .r8) (List.mem_of_getElem? (i := 4) rfl)
      rw [hr8] at this
      exact uz hlen this
    · exact ux (hreg (o := 168) (r := .rsi) (List.mem_of_getElem? (i := 5) rfl))
    · exact hp' (List.mem_of_getElem? (i := 6) rfl)
    · exact hp' (List.mem_of_getElem? (i := 7) rfl)
    · exact hp' (List.mem_of_getElem? (i := 8) rfl)
    · exact hp' (List.mem_of_getElem? (i := 9) rfl)
    · exact hp' (List.mem_of_getElem? (i := 10) rfl)
    · exact hp' (List.mem_of_getElem? (i := 11) rfl)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hload (o' := 0) (List.mem_of_getElem? (i := 12) rfl) (.head _)
    · exact hload (o' := 8) (List.mem_of_getElem? (i := 13) rfl) (.tail _ (.head _))
    · exact hload (o' := 24) (List.mem_of_getElem? (i := 14) rfl) (.tail _ (.tail _ (.tail _ (.head _))))
    · exact hload (o' := 48) (List.mem_of_getElem? (i := 15) rfl) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    · exact hload (o' := 56) (List.mem_of_getElem? (i := 16) rfl) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    · exact hload (o' := 40) (List.mem_of_getElem? (i := 17) rfl) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    · have := hreg (o := 104) (r := .r8) (List.mem_of_getElem? (i := 18) rfl)
      rw [hr8] at this
      exact uz hlen this
    · exact hload (o' := 64) (List.mem_of_getElem? (i := 19) rfl) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    · exact hload (o' := 72) (List.mem_of_getElem? (i := 20) rfl) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  · have h := hm.bytesAt_write hr0 (show 120 + 1 ≤ 304 by decide) (ProverX64V3Clmul.Runtime.wroteAt_get hno) 0 (by simp)
    rw [show c.base + BitVec.ofNat 64 120 + BitVec.ofNat 64 0 = c.fr 120 from BitVec.add_zero _] at h
    refine h.trans ?_
    rw [List.getElem_map, List.getElem_range]
    exact congrArg some (noOut_byte _)
  · obtain ⟨y', hy', rfl⟩ : ∃ y' ∈ savedRegs, y' = y := ⟨y, hy, rfl⟩
    exact hreg (List.mem_append_right _ (List.mem_map.mpr ⟨y', hy', rfl⟩))
  · have h := hm.mem 0 c.base 304 hr0 (296 + i) (by omega)
    unfold memByte at h
    rw [ProverX64V3Clmul.Runtime.keepsOff_none hkp (by omega) fun ab hab => by
      obtain rfl := List.mem_singleton.mp hab
      exact fun hx => by omega] at h
    exact h
  · exact p.mid0.write p (fun q hq => hm.kept_ro hwf q hq) same
  · exact (hout _ fun hx => p.inTaskOff.2.2.1 (frS hx)).trans p.inTask

/-- **From the entry to the call of `__tls_get_addr`.** -/
theorem enter (p : c.Pre StpS Bad Host.exe) (hk : NativeRustcX64.Placed code k) (hS : 296 ≤ c.S) :
    Eventually (step1 Host.exe) (fun st => st.pc = Kraken.label! "__tls_get_addr@PLT" ∧
      retOf st.data = Host.addrOf (k + 56) ∧ AtTls c st.data) ⟨c.m0, Host.addrOf k⟩ := by
  obtain ⟨lv, hw, hok⟩ : ∃ lv, run code jtW [] 0 enterS = some lv ∧
      (lv.all enterGood) = true := ⟨_, wEnter, by decide +kernel⟩
  refine walk_cases hk hw (enter_wf (k := k) p hS) (fun lf hlf => ?_) rfl (enter_match p hS) fun lf hlf st h' => ?_
  · have h := List.all_eq_true.mp hok lf hlf
    simp only [enterGood, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1.1.1.1.1.1]
    rfl
  obtain ⟨hm, -, hpc⟩ := h'
  have hg := List.all_eq_true.mp hok lf hlf
  simp only [enterGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨g1', g2'⟩, g3'⟩, g4'⟩, hwi⟩, hws⟩, hno⟩, hkp⟩ := hg
  rw [g1'] at hpc
  exact .done _ ⟨hpc.1, hpc.2, enter_after p hS hm g2' g3' g4' hwi hws hno hkp⟩

/-! ## The call of the library -/

/-- **The record across a call of the runtime** at the frame's bottom, that gives the runtime nothing: the frame above
the call's slot is as before. -/
theorem Mid.call (p : c.Pre StpS Bad Host.exe) (hS : 296 ≤ c.S) {σ1 : RtState} {m m2 : MachineData} (h : Mid c σ1 m.dmem)
    (hSc : Sc + 288 ≤ c.S) (hsp : rspOf m = c.base + 8#64) (hpost : RtPost c.rt Sc σ1 σ' (fun _ => False) m m2)
    (hlive : σ'.live = σ1.live) (hhk : HoleKept m m2) :
    Mid c σ' m2.dmem ∧ (∀ i, 8 ≤ i → i < 304 → m2.dmem.get? (c.fr i) = m.dmem.get? (c.fr i)) ∧
      ∀ q, ¬ scratchRet c.m0 c.S q → ¬ c.Took q → m2.dmem.get? q = m.dmem.get? q := by
  obtain ⟨g1, g2, g3⟩ := p.geo
  have hb := base_toNat p hS
  have e8 : (rspOf m).toNat = (rspOf c.m0).toNat - 288 := by
    rw [hsp, BitVec.toNat_add, hb, show (8#64).toNat = 8 from rfl]
    omega
  have elo : (rspOf m - BitVec.ofNat 64 Sc).toNat = (rspOf m).toNat - Sc := ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  have hst : ∀ q, scratch m Sc q → (rspOf m).toNat - Sc ≤ q.toNat ∧ q.toNat < (rspOf m).toNat := fun q hq => by
    have hq : InRange (rspOf m - BitVec.ofNat 64 Sc) Sc q := hq
    rw [NativeRustcX64.Sym.inRange_iff (by rw [elo]; omega), elo] at hq
    omega
  have stk : ∀ q, scratch m Sc q → scratchRet c.m0 c.S q := fun q hq => p.stk_iff.2 (by have := hst q hq; omega)
  have none_took : ∀ q, (m.dmem.get? q).isNone → c.Took q := fun q hq => Classical.byContradiction fun hn => by
    refine ProverAsm.Runtime.not_none_of_some (h.kept q hn ?_) hq
    cases hm : c.m0.dmem.get? q with
    | none => exact absurd (.inr (by rw [hm]; rfl)) hn
    | some v => rfl
  have off : ∀ q, ¬ scratch m Sc q → ¬ c.Took q → m2.dmem.get? q = m.dmem.get? q := fun q h1 h2 => hpost.frame q fun hx => by
    rcases hx with hx | hx | hx | hx
    · exact h2 (h.own q hx)
    · exact h1 hx
    · exact hx
    · exact h2 (none_took q hx)
  refine ⟨⟨hpost.rtAt, fun q hq => ?_, hlive.trans h.live, ⟨hpost.threads.1.trans h.thr.1, hpost.threads.2.trans h.thr.2⟩,
    fun q hg hm => hpost.keep.getRt (fun ho => hg (h.own q ho)) (h.kept q hg hm), fun q h1 h2 => hhk q h1 (h.hole q h1 h2),
    fun q hq => (off q (fun hx => hq (.inl (stk q hx))) fun hx => hq (.inr (.inl hx))).trans (h.same q hq)⟩,
    fun i h8 hi => ?_, fun q h1 h2 => off q (fun hx => h1 (stk q hx)) h2⟩
  · rcases hpost.owns q hq with hx | hx | hx
    · exact h.own q hx
    · exact none_took q hx
    · exact hx.elim
  · have e : (c.fr i).toNat = c.base.toNat + i := by
      unfold WCall.fr
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine off _ (fun hx => ?_) (p.stk_took (p.stk_iff.2 (by omega)))
    have := hst _ hx
    omega

/-- **From the entry to the head of the dispatch.** -/
theorem to_head (p : c.Pre StpS Bad Host.exe) (hk : NativeRustcX64.Placed code k) (hS : 296 ≤ c.S) (hSc : Sc + 288 ≤ c.S)
    (htls : TlsGetAddrSpec c.rt Sc (c.sc.tbs 0)) (hplt : PltJmp "__tls_get_addr") :
    Eventually (step1 Host.exe) (fun st => ∃ σ', At56 c k σ' st) ⟨c.m0, Host.addrOf k⟩ := by
  obtain ⟨g1, g2, g3⟩ := p.geo
  have hb := base_toNat p hS
  refine (enter p hk hS).bind fun s1 ⟨e1, e2, e3, e4, e5, e6, B, M, itD⟩ => ?_
  obtain ⟨d1, pc1⟩ := s1
  obtain rfl : pc1 = _ := e1
  have e8 : (rspOf d1).toNat = (rspOf c.m0).toNat - 288 := by
    rw [e3, BitVec.toNat_add, hb, show (8#64).toNat = 8 from rfl]
    omega
  have elo : (rspOf d1 - BitVec.ofNat 64 Sc).toNat = (rspOf d1).toNat - Sc := ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  have stk : ∀ q, scratchRet d1 Sc q → scratchRet c.m0 c.S q := fun q hq => by
    have hq : InRange (rspOf d1 - BitVec.ofNat 64 Sc) (Sc + 8) q := hq
    rw [NativeRustcX64.Sym.inRange_iff (by rw [elo]; omega), elo] at hq
    exact p.stk_iff.2 (by omega)
  have some' : ∀ q, scratchRet c.m0 c.S q → (d1.dmem.get? q).isSome := fun q hq => M.kept q (p.stk_took hq) (p.stk_some hq)
  have hpre : RtPre c.rt Sc c.σ d1 := by
    refine ⟨⟨by omega, by omega, fun i hi => some' _ (stk _ (ProverX64V3Clmul.Runtime.inRange_add (by omega) hi))⟩, M.rt.1,
      M.rt.2.1, fun q hq ho => p.stk_own (stk q hq) ho, M.rt.2.2, fun l hl i hi hq => ?_⟩
    exact p.runtime.2.2.2.2.2 l hl i hi (stk _ hq)
  have hidx : ∀ i < 16, d1.dmem.get? (addrOf inTaskTlsIndexLabel + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (addrOf inTaskTlsIndexLabel + BitVec.ofNat 64 i) := fun i hi => by
    have hq : InRegions c.ros (addrOf inTaskTlsIndexLabel + BitVec.ofNat 64 i) :=
      ⟨_, List.mem_append_right _ List.mem_cons_self, ProverX64V3Clmul.Runtime.inRange_add (Nat.lt_of_le_of_lt (Nat.le_refl 16) (by decide)) hi⟩
    obtain ⟨o1, o2, -, -⟩ := p.ro_off hq
    refine M.far o1 o2 (p.inTaskIndex.1 i hi) fun e => p.it_ro (by rw [← e]; exact hq)
  obtain ⟨im, inw, iw⟩ := p.inTaskIndex
  have hw0 : WordAt d1.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 := iw.of_agree fun i hi => by
    have := hidx (8 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  refine (ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt c.σ d1 ⟨hpre, by
    rw [e4]
    exact fun i hi => by rw [hidx i hi]; exact im i hi, by rw [e4]; exact inw, .of (by omega) e6⟩).mono
    fun s2 ⟨p1, p2, ⟨σ2, hpost, hlive, hrax, hhk⟩, hdf2⟩ => ⟨σ2, ?_⟩
  obtain ⟨M2, fr, far⟩ := M.call p hS hSc e3 hpost hlive hhk
  refine ⟨p1.trans e2, by rw [p2, e3, BitVec.add_assoc]; rfl, hdf2, ?_, (hpost.1.1 .r14 rfl).trans e5, M2, ?_,
    B.keep fun i h1 h2 => fr i (by omega) h2⟩
  · have hw0' := hw0.2
    rw [hrax, e4]
    show c.sc.tbs 0 + BitVec.ofNat 64 (wordOf d1.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8) = c.sc.tbs 0
    rw [hw0']
    exact BitVec.add_zero _
  · refine (far _ p.inTaskOff.2.2.1 fun hx => hx.elim p.inTaskOff.1 (ProverAsm.Runtime.not_none_of_some ?_)).trans itD
    exact Option.isSome_iff_exists.mpr ⟨_, p.inTask⟩

/-- **The head is the kit's.** -/
theorem At56.headK (p : c.Pre StpS Bad Host.exe) (hS : 296 ≤ c.S) {st : MachineState} (h : At56 c k σ' st) :
    AtHeadK site k c.ctx σ' c.sc.lines c.tasks st := by
  obtain ⟨t1, t2⟩ := tasks_sym (c.a.N - c.k) (by have := p.rate.2.2; omega)
  have hlt : c.tasks < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by have := p.rate.2.2; omega)
  refine ⟨h.pc, h.rsp, ?_, ?_, hlt, h.mid.headInv p hS h.clear, h.df, fun r hr => absurd hr List.not_mem_nil,
    .inr (.inr (.inr (List.cons_ne_nil _ _))), .inl rfl, fun b hb => ?_⟩
  · show reg st.data .rax + addrOf inTaskDtpoffLabel = c.it
    rw [h.rax]
    rfl
  · show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BinOp.apply .and .W32 (reg st.data .r14) (BitVec.ofNat 64 63)) = _
    rw [h.r14]
    exact t1
  · obtain rfl : oneS = b := Option.some.inj hb
    show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st.data .r14) (BitVec.ofNat 64 63)) (BitVec.ofNat 64 0) = _
    rw [h.r14]
    exact t2

end

end

#guard_axioms to_head
#guard_axioms At56.headK

end ProverX64V3Clmul.Ntt.WithMessage
