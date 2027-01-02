module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Pay
public import ProverAsm.Model.KeccakGkr.Layer.Model
public import ProverAsm.Runtime.X64.CallRule
public meta import ProverAsm.Model.KeccakGkr.Layer.Model
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Base
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.SlotInit
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Setup
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Pay
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `skip_sums`' buffer and the mixed points' indices (x86-64)

`2784` to `2863`: the `81` ternary points' buffer allocated, `mixed_points` computed from its two tables, copied.

`lea_step`: the symbolic executor does not take the operand `HIGH-896(%rip)` (a label minus a number, the one such
operand of the prover's code); the instruction does what the one with the label plus `-896` does.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.DispKit hiding wBytes
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Skip
open ProverX64V3Clmul.Trace (writesIn eval_load)

set_option Elab.async false

@[expose] public section

/-- `mixed_points`' two tables. -/
abbrev lowLbl : Label := ".Lanon.1c3fde9392cb6b7d548c96c127253740.145"
abbrev higLbl : Label := ".Lanon.1c3fde9392cb6b7d548c96c127253740.146"

/-- `HIGH` (nine pairs) and `LOW_MIXED` (four). -/
def highW : List Nat := [0, 0, 1, 0, 0, 1, 1, 1, 2, 0, 2, 1, 0, 2, 1, 2, 2, 2]
def lowW : List Nat := [2, 0, 2, 1, 0, 2, 1, 2]

/-- The ternary index of mixed point `i`. -/
def mixP (i : Nat) : Nat := ProverAsm.Model.KeccakGkr.Layer.mixedPoints.getD i 0

/-- The cuts. -/
abbrev ixCuts : List Nat := [2784, 2787, 2790, 2791, 2852, 2863, 2911]

/-- RAX before the loop: `HIGH` less `896`. -/
abbrev ixRax : Sym := .bin .add .W64 (.label lowLbl) (.lit 18446744073709550720)

/-- The words of a table in region `r`. -/
def withWords (r : Nat) (ws : List Nat) (S : SState) : SState :=
  (List.range ws.length).foldl (fun S i ↦ S.withKnownBytes r (8 * i) 8 (.lit (ws.getD i 0))) S

def ixB : SState := gS "memcpy" [74480, 144, 64] [1, 2] [fr16, (.rax, ixRax)] [(lowLbl, 1), (higLbl, 2)] []
def ixC : SState := withWords 2 lowW (withWords 1 highW ixB)

/-- The words of `mixed_points`' tables are the caller's. -/
structure IndexConsts [Host] (X : BitVec 64 → Prop) (d : DataMem) : Prop where
  highX : ∀ q, InRange (addrOf lowLbl) 144 q → X q
  lowX : ∀ q, InRange (addrOf higLbl) 64 q → X q
  highNw : NoWrap (addrOf lowLbl) 144
  lowNw : NoWrap (addrOf higLbl) 64
  high : ∀ i < highW.length, WordAt d (addrOf lowLbl + BitVec.ofNat 64 (8 * i)) 8 (highW.getD i 0)
  low : ∀ i < lowW.length, WordAt d (addrOf higLbl + BitVec.ofNat 64 (8 * i)) 8 (lowW.getD i 0)

def okIA (lf : Leaf) : Bool :=
  decide (lf.stop = .call "calloc" 2787) && writesIn [0] lf.S && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
    keepR [.rbp, .r13] lf.S && decide (lf.S.reg .rdi = some (.lit 1944)) && decide (lf.S.reg .rsi = some (.lit 1)) &&
    keepsBy 0 74480 [(0, 16)] lf.S.mem

def okIB (lf : Leaf) : Bool :=
  decide (lf.stop = .call hErr 10561) && decide ((zC .rax, true) ∈ lf.conds) && decide (lf.S.reg .rdi = some (.lit 8)) ||
    (decide (lf.stop = .at 2790) && decide ((zC .rax, false) ∈ lf.conds) && decide (lf.S.mem = []) &&
      decide (lf.S.reg .rsp = some (.ptr 0 16)) && keepR [.rbp, .r13] lf.S && decide (lf.S.reg .rbx = some (.reg .rax)))

def okIC (lf : Leaf) : Bool :=
  decide (lf.stop = .call "memcpy" 2852) && writesIn [0] lf.S && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
    keepR [.rbp, .rbx, .r13] lf.S && decide (lf.S.reg .rdi = some (.ptr 0 11488)) && decide (lf.S.reg .rsi = some (.ptr 0 49872)) &&
    decide (lf.S.reg .rdx = some (.lit 520)) &&
    (List.range 65).all (fun i ↦ wroteAt 0 (49872 + 8 * i) 8 (.lit (mixP i)) lf.S.mem) &&
    keepsBy 0 74480 [(0, 16), (49872, 50392)] lf.S.mem

def okID (lf : Leaf) : Bool :=
  decide (lf.stop = .at 2863) && writesIn [0] lf.S && decide (lf.S.reg .rsp = some (.ptr 0 16)) &&
    keepR [.rbp, .rbx, .r13] lf.S && decide (lf.S.reg .rdx = some (.load 0 5344 8)) &&
    decide (lf.S.reg .rsi = some (.bin .add .W64 (.bin .shl .W64 (.load 0 5344 8) (.lit 11))
      (.bin .mul .W64 (.bin .shl .W64 (.load 0 5344 8) (.lit 11)) (.lit 2)))) &&
    decide (lf.S.reg .r9 = some (.lit 0)) && wroteAt 0 48 8 (.bin .add .W64 (.load 0 5336 8) (.lit 16)) lf.S.mem &&
    wroteAt 0 80 8 (.load 0 5336 8) lf.S.mem && keepsBy 0 74480 [(48, 56), (80, 88), (12008, 12016)] lf.S.mem

/-- The instruction at `2790`, and the same one with a sum. -/
abbrev leaAt : Kraken.X64.Operation .W64 :=
  .lea (.low .rax .W64) ⟨some .rip, none, .sub (.sub (.label lowLbl) (.int64 896)) .after_current_instruction, none⟩
abbrev leaAdd : Kraken.X64.Operation .W64 :=
  .lea (.low .rax .W64) ⟨some .rip, none, .sub (.add (.label lowLbl) (.int64 (-896))) .after_current_instruction, none⟩

def okLea : Bool := decide (ProverProveLayer.code[2790]? = some (.instr (.regular .W64 .W64 leaAt))) &&
  match stepOp leaAdd suD with
  | some (S, x) => decide (x = .fall) && decide (S.mem = []) && decide (S.reg .rsp = some (.ptr 0 16)) &&
      keepR [.rbp, .rbx, .r13] S && decide (S.reg .rax = some ixRax)
  | none => false

end

public section

sym_walk kixA := run code jumpTargets (ixCuts.erase 2784) 2784 pyA
sym_walk kixB := run code jumpTargets (ixCuts.erase 2787) 2787 suD
sym_walk kixC := run code jumpTargets (ixCuts.erase 2791) 2791 ixC
sym_walk kixD := run code jumpTargets (ixCuts.erase 2852) 2852 suD

theorem okIA_run : ∃ lv, run code jumpTargets (ixCuts.erase 2784) 2784 pyA = some lv ∧ lv.all okIA = true :=
  ⟨_, kixA, by heavy_decide⟩
theorem okIB_run : ∃ lv, run code jumpTargets (ixCuts.erase 2787) 2787 suD = some lv ∧ lv.all okIB = true :=
  ⟨_, kixB, by heavy_decide⟩
theorem okIC_run : ∃ lv, run code jumpTargets (ixCuts.erase 2791) 2791 ixC = some lv ∧ lv.all okIC = true :=
  ⟨_, kixC, by heavy_decide⟩
theorem okID_run : ∃ lv, run code jumpTargets (ixCuts.erase 2852) 2852 suD = some lv ∧ lv.all okID = true :=
  ⟨_, kixD, by heavy_decide⟩
theorem okLea_run : okLea = true := by heavy_decide

section
variable [Host]

/-- The two operands are one address. -/
theorem lea_addr [AddressSize] (r : Reg64s) (p : Std.Rco Int64) :
    (⟨some .rip, none, .sub (.sub (.label lowLbl) (.int64 896)) .after_current_instruction, none⟩ : AddrExpr).interp r p =
      (⟨some .rip, none, .sub (.add (.label lowLbl) (.int64 (-896))) .after_current_instruction, none⟩ : AddrExpr).interp r p := by
  have h : (ConstExpr.sub (.sub (.label lowLbl) (.int64 896)) .after_current_instruction).interp! p =
      (ConstExpr.sub (.add (.label lowLbl) (.int64 (-896))) .after_current_instruction).interp! p := by
    show Kraken.Labels.label! lowLbl - 896 - p.upper = Kraken.Labels.label! lowLbl + -896 - p.upper
    rw [Int64.sub_eq_add_neg (Kraken.Labels.label! lowLbl)]
  simp only [AddrExpr.interp, h]

end

section
variable [Host] {k : Nat} {c : DispCtx} {X : BitVec 64 → Prop} {dr : List (Nat × Nat)} {m0 : MachineData} {σ : RtState}

/-- The instruction at `2790`, wherever it is. -/
theorem lea_any (hp : Placed code k) {n : Nat} (hi : ProverProveLayer.code[n]? = some (.instr (.regular .W64 .W64 leaAt))) {S : SState}
    (hstep : stepOp leaAdd suD = some (S, .fall)) {env : Env} (hwf : env.WFRo) {d : MachineData} (hm : Match env suD d) :
    Eventually (step1 Host.exe) (fun st' ↦ Match env S st'.data ∧ st'.pc = Host.addrOf (k + n + 1)) ⟨d, Host.addrOf (k + n)⟩ := by
  have hdp : [Kraken.Directive.instr (.regular .W64 .W64 leaAt)].IsInfixAt Host.prog (k + n) :=
    List.isInfixAt_iff_getElem?.mpr fun j hj ↦ by
      obtain rfl : j = 0 := by simpa using hj
      exact hp.1.getElem?_of hi rfl
  refine Host.eventually_of_interp hdp ?_
  have h := (stepOp_ok (env := env) leaAdd suD S .fall d ⟨Host.addrOf (k + n), Host.addrOf (k + n + 1)⟩ hwf hm hstep
    (fun _ h ↦ by cases h)).all
  simp only [Directive.interp, Instr.interp, Kraken.X64.Operation.interp, lea_addr] at h ⊢
  exact h

/-- **The instruction at `2790`**: RAX is `HIGH` less `896`. -/
theorem lea_step (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2790)) (L : LSt c 16 X dr m0 σ st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2791) ∧ LSt c 16 X dr m0 σ st'.data ∧
      st'.data.dmem = st.data.dmem ∧ (∀ r ∈ [Reg64.rbx, .r13], reg st'.data r = reg st.data r) ∧
      ∀ env : Env, reg st'.data .rax = ixRax.eval env) st := by
  have hok := okLea_run
  unfold okLea at hok
  rw [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hi, hok⟩ := hok
  split at hok
  swap
  · cases hok
  rename_i S x hstep
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨rfl, hme⟩, hsp⟩, hkr⟩, hax⟩ := hok
  obtain ⟨hm, hwf⟩ := suD_match L 0
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = Host.addrOf (k + 2790) := hpc
  refine (lea_any hp hi hstep hwf hm).mono fun st' ⟨hm1, hpc1⟩ ↦ ?_
  have hd := hm1.dmem_eq_ro hwf hme
  have kr := keepR_get hkr hm1 (m := d) fun _ ↦ rfl
  refine ⟨hpc1.trans (congrArg Host.addrOf (Nat.add_assoc k 2790 1)), L.same (r' := 16) (hm1.regs .rsp _ hsp) (hm1.df.trans L.df) (kr .rbp (by simp)) hd, hd, fun r hr ↦ kr r (List.mem_cons_of_mem _ hr), fun env ↦ ?_⟩
  have h := hm1.regs .rax _ hax
  simp only [Sym.eval] at h ⊢
  exact h

/-- Known words of a region. -/
theorem withWords_match {env : Env} {S : SState} {m : MachineData} {r : Nat} {ws : List Nat} (h : Match env S m)
    (hw : ∀ i < ws.length, WordAt env.mem0 (env.base r + BitVec.ofNat 64 (8 * i)) 8 (ws.getD i 0))
    (hlt : ∀ i < ws.length, ws.getD i 0 < 2 ^ 64) : Match env (withWords r ws S) m := by
  unfold withWords
  have key : ∀ (l : List Nat) (S : SState), Match env S m → (∀ i ∈ l, i < ws.length) →
      Match env (l.foldl (fun S i ↦ S.withKnownBytes r (8 * i) 8 (.lit (ws.getD i 0))) S) m := by
    intro l
    induction l with
    | nil => exact fun _ h _ ↦ h
    | cons i l ih =>
      refine fun S h hl ↦ ih _ (h.withKnownBytes fun j hj ↦ ?_) fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
      have hi := hl i List.mem_cons_self
      have := WordAt.byte (hw i hi) hj
      rw [add_add_ofNat] at this
      refine this.trans ?_
      show _ = some (Sym.byteOf (BitVec.ofNat 64 (ws.getD i 0)) j)
      rw [Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt i hi), Nat.pow_mul]
  exact key _ S h fun i hi ↦ List.mem_range.mp hi

/-- The frame's ranges written from `2784` to `2863`. -/
abbrev ixDr : List (Nat × Nat) := [(0, 16), (48, 56), (80, 88), (11488, 12008), (12008, 12016), (49872, 50392)]

/-- **From the tables to the evaluation loop** (`2784` to `2863`): the ternary points' buffer `Z`, the mixed points'
indices at the frame's `11488`, the tables' address; or the buffer's allocation is refused. -/
theorem idx_run (hp : Placed code k) {Si Sm : Nat} (hSi : Si + 8 ≤ c.S) (hca : CallocSpec c.rt Si) (hSm : Sm + 8 ≤ c.S)
    (hmc : MemcpySpec c.rt Sm) {Ls : List (BitVec 64 × Nat)} {B Q : BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 2784)) (H0 : Hp c 16 X Ls dr m0 σ st.data) (hc : IndexConsts X st.data.dmem)
    (h5336 : WordAt st.data.dmem (c.base + BitVec.ofNat 64 5336) 8 B.toNat)
    (h5344 : WordAt st.data.dmem (c.base + BitVec.ofNat 64 5344) 8 56) (h13 : reg st.data .r13 = Q) :
    Eventually (step1 Host.exe) (fun st' ↦ StageStop (layerStage k) st st' ∨ (st'.pc = Host.addrOf (k + 2863) ∧ ∃ Z σ',
      Hp c 16 X Ls ixDr st.data σ' st'.data ∧ σ'.live = (Z, 1944) :: σ.live ∧
      (∀ q, InRange Z 1944 q → ¬ XL X Ls q ∧ ¬ skipK.Stk c q ∧ ∀ x ∈ σ.live, ¬ InRange x.1 x.2 q) ∧ SameThreads σ σ' ∧
      (∀ i < 65, WordAt st'.data.dmem (c.base + BitVec.ofNat 64 (11488 + 8 * i)) 8 (mixP i)) ∧
      WordAt st'.data.dmem (c.base + BitVec.ofNat 64 48) 8 (B + BitVec.ofNat 64 16).toNat ∧
      WordAt st'.data.dmem (c.base + BitVec.ofNat 64 80) 8 B.toNat ∧
      reg st'.data .r9 = BitVec.ofNat 64 0 ∧ reg st'.data .rdx = 56#64 ∧ reg st'.data .rsi = 344064#64 ∧
      reg st'.data .r13 = Q ∧ reg st'.data .rbx = Z)) st := by
  have H := H0.rebase
  have hcG : "calloc" ∈ runtimeSyms := by decide
  have hmG : "memcpy" ∈ runtimeSyms := by decide
  have hf := H.ls.fr
  have hfN : c.base.toNat + 74480 ≤ 2 ^ 64 := hf.frame_nw
  -- `2784`: `calloc(1944, 1)`
  have hwfA := H.ls.wfG (rs := []) (ro := []) hcG (ret := (Host.addrOf (k + 2787)).toBitVec) (by simp) (by simp)
  have hmA : Match (LEnv st.data c ([] ++ [(gotAddr "calloc", 8)]) [1] (Host.addrOf (k + 2787)).toBitVec) pyA st.data :=
    gS_match (rs := []) (ss := []) (ro := []) (known := [fr16]) (lb := []) (al := []) trivial rfl ⟨H.ls.rsp, trivial⟩ trivial
      trivial (H.ls.regGot hcG).2
  obtain ⟨lv, hw, hall⟩ := okIA_run
  refine andReach (walk_cases hp hw hwfA (fun lf hlf ↦ ?_) hpc hmA fun lf hlf st1 h' ↦ .done _ fun q1 ↦ ?_)
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okIA, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1.1.1.1.1]; rfl
  obtain ⟨hm1, -, hpc1⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okIA, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨hs1, hwi⟩, hsp⟩, hkr⟩, hdi⟩, hsi⟩, hko⟩ := hl
  rw [hs1] at hpc1
  have kr1 := keepR_get hkr hm1 (m := st.data) fun _ ↦ rfl
  obtain ⟨H1, -⟩ := H.step hm1 hwfA rfl rfl rfl hwi hko (dr' := [(0, 16)]) (by simp) (fun _ h ↦ h) (r' := 8) hsp (keepR_rbp hkr)
  refine andReach (H1.ls.calloc hSi hca hpc1.1 (n := 1944) (by
      rw [show reg st1.data .rdi = 1944#64 from hm1.regs .rdi _ hdi, show reg st1.data .rsi = 1#64 from hm1.regs .rsi _ hsi]
      rfl) (by decide) fun st2 σ2 hpc2 hr2 L2 ht2 hres _ ↦ .done _ fun q2 ↦ ?_)
  -- `2787`: null stops
  obtain ⟨hmB, hwfB⟩ := suD_match L2 (Host.addrOf (k + 10561)).toBitVec
  obtain ⟨lv, hw, hall⟩ := okIB_run
  refine andReach (walk_cases hp hw hwfB (fun lf hlf ↦ ?_) (hpc2.trans hpc1.2) hmB fun lf hlf st3 h' ↦ .done _ fun q3 ↦ ?_)
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okIB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · rw [h.1.1]; rfl
    · rw [h.1.1.1.1.1]; trivial
  obtain ⟨hm3, hcs, hpc3⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okIB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  rcases hl with ⟨⟨hs3, hc⟩, hdi3⟩ | ⟨⟨⟨⟨⟨hs3, hcz⟩, hme⟩, hsp3⟩, hkr3⟩, hbx⟩
  · rw [hs3] at hpc3
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0) = true :=
      mem_of_allOf hcs hc
    have h0 : reg st2.data .rax = 0 := by rw [and64_self'] at h1; simpa [CmpOp.apply, NativeRustcX64.Sym.low] using h1
    exact .done _ (.inl (layer_lib (i := 2786) (l := "calloc@GOTPCREL") (by decide) rfl q1 hpc1.1 hpc1.2 q2 hpc2 (L2.rsp.trans (by rw [H1.ls.rsp, BitVec.add_assoc]; rfl)) h0 q3
      (.inl ⟨hpc3.1, by rw [show reg st3.data .rdi = 8#64 from hm3.regs .rdi _ hdi3]; decide, (hres.resolve_right fun h ↦ h.1 h0).2⟩)))
  rw [hs3] at hpc3
  have hax : reg st2.data .rax ≠ 0 := fun h0 ↦ by
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0) = false :=
      mem_of_allOf hcs hcz
    rw [h0] at h1
    exact absurd h1 (by decide)
  obtain ⟨-, hlv, -, hZo⟩ := hres.resolve_left fun h ↦ hax h.1
  have kr3 := keepR_get hkr3 hm3 (m := st2.data) fun _ ↦ rfl
  have L3 := L2.same (r' := 16) (hm3.regs .rsp _ hsp3) (hm3.df.trans L2.df) (kr3 .rbp (by simp)) (hm3.dmem_eq_ro hwfB hme)
  have h13' : reg st3.data .r13 = Q := (kr3 .r13 (by simp)).trans ((hr2 .r13 (by decide)).trans ((kr1 .r13 (by simp)).trans h13))
  -- `2790`
  refine Eventually.bind (lea_step hp hpc3 L3) fun st4 ⟨pc4, L4, hd4, kr4, hax4⟩ ↦ ?_
  -- `2791`: the indices, then `memcpy`
  have hkX : ∀ {a : BitVec 64} {n : Nat}, (∀ q, InRange a n q → X q) → ∀ {o v : Nat}, o + 8 ≤ n →
      WordAt st.data.dmem (a + BitVec.ofNat 64 o) 8 v → WordAt st4.data.dmem (a + BitVec.ofNat 64 o) 8 v := fun {a n} hX {o v} ho hw ↦
    L4.wordX (fun i hi ↦ .inl (hX _ (by rw [add_add_ofNat]; exact inRange_of_lt _ (by omega)))) hw
  have hregs4 : ∀ x ∈ [(addrOf lowLbl, 144), (addrOf higLbl, 64)], Reg1 c st4.data x := fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact L4.regX (by decide) hc.highNw fun q hq ↦ .inl (hc.highX q hq)
    · exact L4.regX (by decide) hc.lowNw fun q hq ↦ .inl (hc.lowX q hq)
  have hwfC := L4.wfG hmG (ro := [1, 2]) (ret := (Host.addrOf (k + 2852)).toBitVec) hregs4 (by
    intro j hj; simp only [List.length_cons, List.length_nil] at hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide)
  have hmC0 : Match (LEnv st4.data c ([(addrOf lowLbl, 144), (addrOf higLbl, 64)] ++ [(gotAddr "memcpy", 8)]) [3, 1, 2]
      (Host.addrOf (k + 2852)).toBitVec) ixB st4.data :=
    gS_match (rs := [(addrOf lowLbl, 144), (addrOf higLbl, 64)]) (ss := [144, 64]) (ro := [1, 2]) ⟨rfl, rfl, trivial⟩ rfl
      ⟨L4.rsp, hax4 _, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial (L4.regGot hmG).2
  have hmC := withWords_match (r := 2) (ws := lowW) (withWords_match (r := 1) (ws := highW) hmC0
    (fun i hi ↦ hkX hc.highX (by have : highW.length = 18 := rfl; omega) (hc.high i hi)) (by decide))
    (fun i hi ↦ hkX hc.lowX (by have : lowW.length = 8 := rfl; omega) (hc.low i hi)) (by decide)
  obtain ⟨lv, hw, hall⟩ := okIC_run
  refine walk_cases hp hw hwfC (fun lf hlf ↦ ?_) pc4 hmC fun lf hlf st5 h' ↦ ?_
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okIC, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1.1.1.1.1.1.1]; rfl
  obtain ⟨hm5, -, hpc5⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okIC, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs5, hwi5⟩, hsp5⟩, hkr5⟩, hdi5⟩, hsi5⟩, hdx5⟩, hws⟩, hko5⟩ := hl
  rw [hs5] at hpc5
  have kr5 := keepR_get hkr5 hm5 (m := st4.data) fun _ ↦ rfl
  have L5 : LSt c 8 (XL X Ls) ixDr st.data σ2 st5.data :=
    (L4.mono_dr (dr' := ixDr) (by simp)).walk hm5 hwfC rfl rfl rfl hwi5 hko5 (fun _ h ↦ h) (by simp) (r' := 8) hsp5 (keepR_rbp hkr5)
  have hdi5' : reg st5.data .rdi = c.base + BitVec.ofNat 64 11488 := (hm5.regs .rdi _ hdi5).trans
    (congrArg (c.base + ·) (show BitVec.ofInt 64 11488 = BitVec.ofNat 64 11488 by decide))
  have hsi5' : reg st5.data .rsi = c.base + BitVec.ofNat 64 49872 := (hm5.regs .rsi _ hsi5).trans
    (congrArg (c.base + ·) (show BitVec.ofInt 64 49872 = BitVec.ofNat 64 49872 by decide))
  have hdx5' : (reg st5.data .rdx).toNat = 520 := by rw [show reg st5.data .rdx = 520#64 from hm5.regs .rdx _ hdx5]; rfl
  have hoN : ∀ {o : Nat}, o + 520 ≤ 74480 → NoWrap (c.base + BitVec.ofNat 64 o) 520 := fun {o} h ↦ by
    unfold NoWrap; rw [hf.base_add (show o < 74480 by omega)]; omega
  have hw5 : ∀ i < 65, WordAt st5.data.dmem (c.base + BitVec.ofNat 64 49872 + BitVec.ofNat 64 (8 * i)) 8 (mixP i) := fun i hi ↦ by
    have := ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm5.bytesAt_write (r := 0) (o := 49872 + 8 * i) (n := 8) rfl
      (show 49872 + 8 * i + 8 ≤ 74480 by omega) (wroteAt_get (List.all_eq_true.mp hws i (List.mem_range.mpr hi))))
    rw [add_add_ofNat]
    have hlt : mixP i < 2 ^ 64 := (by decide : ∀ i < 65, mixP i < 2 ^ 64) i hi
    rwa [show ((Sym.lit (mixP i)).eval _).toNat = mixP i from by
      show (BitVec.ofNat 64 (mixP i)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]] at this
  refine memcpy_call hmc hpc5.1 (L5.rtPre hSm) (.of (by
      rw [L5.rsp, hf.base_add (o := 8) (show 8 < 74480 by decide)]
      have := hf.al; omega) L5.df) (by
      rw [hdi5', hdx5']; intro i hi; rw [add_add_ofNat]; exact (L5.frameAt (by omega)).1)
    (by rw [hdi5', hdx5']; exact hoN (by decide)) (by rw [hdx5']; decide)
    (by rw [hsi5', hdx5']; intro i hi; rw [add_add_ofNat]; exact (L5.frameAt (by omega)).1)
    (by rw [hsi5', hdx5']; exact hoN (by decide))
    (by
      rw [hdi5', hsi5', hdx5']; unfold Apart
      rw [hf.base_add (o := 11488) (show _ < 74480 by decide), hf.base_add (o := 49872) (show _ < 74480 by decide)]; omega)
    (by rw [hdi5', hdx5']; intro i hi; rw [add_add_ofNat]; exact L5.offScratch hSm (by omega) (by omega))
    (by rw [hdi5', hdx5']; intro i hi; rw [add_add_ofNat]; exact (L5.frameAt (by omega)).2)
    (by rw [hdi5', hdx5']; exact L5.gotFrame (by decide)) fun st6 pc6 hrsp6 hr6 hdf6 hF6 hcp ↦ ?_
  rw [hdi5', hsi5', hdx5'] at hcp
  rw [hdi5', hdx5'] at hF6
  have L6 := L5.call hSm (D := fun _ ↦ False) hF6 hrsp6 hdf6 (hr6 .rbp rfl) (fun q hq ↦ by
    rcases hq with hq | hq
    · exact .inl hq
    · obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hq
      exact .inr (.inl ⟨(11488, 12008), by simp, 11488 + i, by omega, by omega, by omega, add_add_ofNat ..⟩))
    (fun _ h ↦ h.elim) fun _ h ↦ h.elim
  have hw6 : ∀ i < 65, WordAt st6.data.dmem (c.base + BitVec.ofNat 64 (11488 + 8 * i)) 8 (mixP i) := fun i hi ↦ by
    refine WordAt.of_copy (hw5 i hi) fun j hj ↦ ?_
    have h := hcp (8 * i + j) (by unfold NativeRustcX64.bytesOf; rw [List.length_map, List.length_range]; omega)
    unfold NativeRustcX64.bytesOf at h
    rw [List.getElem_map, List.getElem_range] at h
    rw [add_add_ofNat] at h ⊢
    rw [show 11488 + 8 * i + j = 11488 + (8 * i + j) by omega, h, add_add_ofNat (o := 8 * i)]
    have hs := (hw5 i hi).1 j hj
    rw [add_add_ofNat (o := 8 * i)] at hs
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
    rw [hb]; rfl
  -- `2852`: the loop's registers
  have hup : ∀ {o v : Nat}, 5328 ≤ o → o + 8 ≤ 5352 → WordAt st.data.dmem (c.base + BitVec.ofNat 64 o) 8 v →
      WordAt st6.data.dmem (c.base + BitVec.ofNat 64 o) 8 v := fun h1 h2 hw ↦ L6.word (by omega) (fun i hi ab hab ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega) hw
  obtain ⟨hmD, hwfD⟩ := suD_match L6 0
  obtain ⟨lv, hw, hall⟩ := okID_run
  refine walk_cases hp hw hwfD (fun lf hlf ↦ ?_) (pc6.trans hpc5.2) hmD fun lf hlf st7 h' ↦ ?_
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okID, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1.1.1.1.1.1.1.1]; trivial
  obtain ⟨hm7, -, hpc7⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okID, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs7, hwi7⟩, hsp7⟩, hkr7⟩, hdx7⟩, hsi7⟩, hr9⟩, w48⟩, w80⟩, hko7⟩ := hl
  rw [hs7] at hpc7
  have kr7 := keepR_get hkr7 hm7 (m := st6.data) fun _ ↦ rfl
  have L7r : LSt c 16 (XL X Ls) [(0, 16), (48, 56), (80, 88), (12008, 12016)] st6.data σ2 st7.data :=
    (L6.rebase.mono_dr (dr' := [(0, 16), (48, 56), (80, 88), (12008, 12016)]) (by simp)).walk hm7 hwfD rfl rfl rfl hwi7 hko7
      (fun _ h ↦ h) (by simp) (r' := 16) hsp7 (keepR_rbp hkr7)
  have L7 : LSt c 16 (XL X Ls) ixDr st.data σ2 st7.data := (L6.trans L7r).mono_dr (by simp)
  have hl44 : (LEnv st6.data c [] [] 0).load 0 5344 8 = 56#64 := eval_load64 (r := 0) (hup (by decide) (by decide) h5344)
  have hl36 : (LEnv st6.data c [] [] 0).load 0 5336 8 = B := eval_load64 (r := 0) (hup (by decide) (by decide) h5336)
  refine .done _ (.inr ⟨hpc7, reg st2.data .rax, σ2, ⟨L7, fun x hx ↦ by rw [hlv]; exact List.mem_cons_of_mem _ (H.live x hx),
    H.offX⟩, hlv, hZo, ht2, fun i hi ↦ ?_, ?_, ?_, hm7.regs .r9 _ hr9, (hm7.regs .rdx _ hdx7).trans hl44, ?_, ?_, ?_⟩)
  · exact L7r.word (by omega) (fun j hj ab hab ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl | rfl | rfl <;> simp only <;> omega) (hw6 i hi)
  · have := ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm7.bytesAt_write (r := 0) (o := 48) (n := 8) rfl (by decide) (wroteAt_get w48))
    have e : (Sym.bin .add .W64 (.load 0 5336 8) (.lit 16)).eval (LEnv st6.data c [] [] 0) = B + BitVec.ofNat 64 16 := by
      show BinOp.apply .add .W64 ((LEnv st6.data c [] [] 0).load 0 5336 8) (BitVec.ofNat 64 16) = _
      rw [hl36]
      simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq]
    exact (congrArg (fun x : BitVec 64 ↦ WordAt st7.data.dmem (c.base + BitVec.ofNat 64 48) 8 x.toNat) e).mp this
  · have := ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm7.bytesAt_write (r := 0) (o := 80) (n := 8) rfl (by decide) (wroteAt_get w80))
    exact (congrArg (fun x : BitVec 64 ↦ WordAt st7.data.dmem (c.base + BitVec.ofNat 64 80) 8 x.toNat) hl36).mp this
  · refine (hm7.regs .rsi _ hsi7).trans ?_
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 ((LEnv st6.data c [] [] 0).load 0 5344 8) (BitVec.ofNat 64 11))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 ((LEnv st6.data c [] [] 0).load 0 5344 8) (BitVec.ofNat 64 11)) (BitVec.ofNat 64 2)) = _
    rw [hl44]; decide
  · exact (kr7 .r13 (by simp)).trans ((hr6 .r13 (by decide)).trans ((kr5 .r13 (by simp)).trans ((kr4 .r13 (by simp)).trans h13')))
  · exact (kr7 .rbx (by simp)).trans ((hr6 .rbx (by decide)).trans ((kr5 .rbx (by simp)).trans ((kr4 .rbx (by simp)).trans
      (hm3.regs .rbx _ hbx))))

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
