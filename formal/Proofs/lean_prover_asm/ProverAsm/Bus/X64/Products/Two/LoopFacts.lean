module

public import ProverAsm.Bus.X64.Products.Two.LoopCuts
public import ProverAsm.Bus.X64.Products.Two.MsgEnv
public import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Bus.X64.Products.Slots.Words
import ProverAsm.Bus.X64.Products.Scalars
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Model.Gkr.Vertical.Message
import ProverAsm.Model.Gkr.Products.Walk
import ProverAsm.Heavy

/-!
# The facts of the loop over the first messages

The expressions of `LoopCuts` as numbers; a message as twelve words (`msgW`), at the offsets where the loop gathers it (`Gathered`) or in one piece; what `vertical::message`'s contract asks of the sizes (`fits`), and its
task's call (`Path.vmsg`).
-/

namespace ProverAsm.Bus.X64.Products.Two

open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Statement.Transcript NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Bus.X64.Products.Round (ofNat_of_toNat shr_apply limbWord limb_word es_one)
open ProverAsm.Model.Gkr (SplitEq Msg add4)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- Word `i` of the message `f`. -/
def msgW (f : Msg) (i : Nat) : BitVec 64 := limbWord (f ⟨i / 3 % 4, Nat.mod_lt _ (by decide)⟩) ⟨i % 3, Nat.mod_lt _ (by decide)⟩

/-- **The gathered message is `f`.** -/
def Gathered (m0 m : MachineData) (f : Msg) : Prop := ∀ i < 12, FW m0 m (LoopW.accOff.getD i 0) (msgW f i).toNat

end

public section

section
variable [Kraken.Labels] {env : Env} {a : Sym} {x n : Nat}

theorem leC_eval {b : Nat} (h : a.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) (hb : b < 2 ^ 64) {t : Bool} (e : (LoopW.leC a b).eval env = t) : t = decide (x ≤ b) := by
  have e' : (CmpOp.ult.apply .W64 (a.eval env) (BitVec.ofNat 64 b) || CmpOp.eq.apply .W64 (a.eval env) (BitVec.ofNat 64 b)) = t := e
  rw [h, cmp_ult hx hb rfl, cmp_eq hx hb rfl, ← Bool.decide_or] at e'
  rw [← e']
  exact decide_eq_decide.mpr (by omega)

theorem zeroS_eval (h : a.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) {t : Bool} (e : (LoopW.zeroS a).eval env = t) : t = decide (x = 0) := by
  have e' : CmpOp.eq.apply .W64 (BinOp.apply .and .W64 (a.eval env) (a.eval env)) (BitVec.ofNat 64 0) = t := e
  rw [h, Lin.and_apply, BitVec.and_self] at e'
  exact cmp_eq hx (by decide) e'

omit [Kraken.Labels] in
theorem shr_ofNat {k : Nat} (hx : x < 2 ^ 64) (hk : k < 64) : BinOp.apply .shr .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 k) = BitVec.ofNat 64 (x / 2 ^ k) := by
  rw [shr_apply _ hk]
  refine ofNat_of_toNat ?_
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

theorem groupsS_eval (h : env.vars 23 = BitVec.ofNat 64 n) (hn : n < 2 ^ 63) : LoopW.groupsS.eval env = BitVec.ofNat 64 ((n + 63) / 64) := by
  show BinOp.apply .shr .W64 (BinOp.apply .add .W64 (env.vars 23) (BitVec.ofNat 64 63)) (BitVec.ofNat 64 6) = _
  rw [h, Lin.add_apply, ← BitVec.ofNat_add, shr_ofNat (by omega) (by decide)]
  rfl

omit [Kraken.Labels] in
theorem rest_eval (hx : x < 2 ^ 64) : BinOp.apply .and .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 1984) = BitVec.ofNat 64 (64 * (x / 64 % 32)) := by
  show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x) &&& BitVec.setWidth 32 (BitVec.ofNat 64 1984)) = _
  refine ofNat_of_toNat ?_
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  have e : ∀ y : Nat, y &&& 1984 = 64 * (y / 64 % 32) := fun y ↦ by
    have h1 := Nat.div_add_mod (y &&& 1984) 64
    have h2 : (y &&& 1984) / 64 = y / 64 % 32 := by
      have := @Nat.and_div_two_pow y 1984 6
      rw [show 2 ^ 6 = 64 from rfl] at this
      rw [this]
      exact Nat.and_two_pow_sub_one_eq_mod _ 5
    have h3 : (y &&& 1984) % 64 = 0 := by
      have := @Nat.and_mod_two_pow y 1984 6
      rw [show 2 ^ 6 = 64 from rfl] at this
      rw [this, show 1984 % 64 = 0 from rfl, Nat.and_zero]
    omega
  rw [show 1984 % 2 ^ 64 % 2 ^ 32 = 1984 from rfl, e]
  omega

/-- The number of the tasks. -/
theorem tasksS_eval (h : env.vars 23 = BitVec.ofNat 64 n) (hn : n < 2 ^ 63) : LoopW.tasksS.eval env = BitVec.ofNat 64 (((n + 63) / 64 + 31) / 32) := by
  show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (env.vars 23) (BitVec.ofNat 64 63)) (BitVec.ofNat 64 11)) (BitVec.ofNat 64 18446744073709551615))
    (if CmpOp.ult.apply .W64 (BinOp.apply .and .W32 (BinOp.apply .add .W64 (env.vars 23) (BitVec.ofNat 64 63)) (BitVec.ofNat 64 1984)) (BitVec.ofNat 64 1) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  rw [h, Lin.add_apply, ← BitVec.ofNat_add, shr_ofNat (by omega) (by decide), rest_eval (by omega), cmp_ult (by omega) (by decide) rfl, Round.sub_apply, Round.sub_apply]
  refine ofNat_of_toNat ?_
  split <;> rename_i hc <;> simp only [decide_eq_true_eq] at hc <;> simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] <;> omega

end

theorem allOf_intro {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ x ∈ l, P x) → AllOf P l
  | [], _ => trivial
  | _ :: _, h => ⟨h _ (.head _), allOf_intro fun x hx ↦ h x (.tail _ hx)⟩

/-! ## Messages as words -/

theorem msgW_zero (i : Nat) : msgW 0 i = 0 := by
  rw [msgW, limbWord]
  exact (by decide +kernel : ∀ k : Fin 3, ((0 : E).limb k).lane.toBitVec = 0) _

theorem msgW_add (f g : Msg) (i : Nat) : msgW (add4 f g) i = msgW f i ^^^ msgW g i := by
  simp only [msgW, limbWord, add4, ProverAsm.Bus.X64.Products.E_limb_add]
  rfl

/-- A message in one piece at `o`. -/
theorem msg_words {m0 m : MachineData} {o : Nat} {f : Msg} (h : MsgAt m.dmem (gf m0 o) f) {i : Nat} (hi : i < 12) : FW m0 m (o + 8 * i) (msgW f i).toNat := by
  have h1 := limb_word (es_one h (i := i / 3 % 4) (by rw [List.length_ofFn]; exact Nat.mod_lt _ (by decide))) ⟨i % 3, Nat.mod_lt _ (by decide)⟩
  rw [List.getElem_ofFn, off, off, ← gf_add, ← gf_add, show o + 24 * (i / 3 % 4) + 8 * (i % 3) = o + 8 * i by omega] at h1
  exact ByteWord.word h1

theorem msg_at [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw' X : List (BitVec 64 × Nat)} {m0 m : MachineData}
    (H : Home rt S σ T pool wp tb cell sc blocks rw' X m0) {o : Nat} (ho : o + 96 ≤ 3072) {f : Msg} (h : ∀ i < 12, FW m0 m (o + 8 * i) (msgW f i).toNat) : MsgAt m.dmem (gf m0 o) f := by
  refine ProverAsm.Bus.X64.Products.esAt_of_words (gf_wrap H (by rw [List.length_ofFn]; exact ho)) fun e he l hl ↦ ?_
  rw [List.length_ofFn] at he
  have h1 := h (3 * e + l) (by omega)
  rw [FW, gf_add, show 8 * (3 * e + l) = 24 * e + 8 * l by omega] at h1
  rw [show (List.ofFn f).getD e 0 = f ⟨(3 * e + l) / 3 % 4, Nat.mod_lt _ (by decide)⟩ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left he]; exact congrArg f (Fin.ext (by simp only; omega))]
  have e3 : (⟨(3 * e + l) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = ⟨l, hl⟩ := Fin.ext (by simp only; omega)
  rw [msgW, e3] at h1
  match l, hl with
  | 0, _ => exact h1
  | 1, _ => exact h1
  | 2, _ => exact h1

/-! ## The sizes -/

/-- **The sizes that `vertical::message` asks for.** -/
theorem v_fits {s : Layer} {t : Array E} {i : Nat} (h : ProverAsm.Model.Gkr.TreeOk s t i) (hg : s.groups = #[]) (hi : 10 ≤ i) {vars : List E} (hv : vars.length + 1 = i) (hlt : (SplitEq.new vars).loBits < 59) :
    let n := (s.values.size + 63) / 64
    EqFits (SplitEq.new vars) n ∧ LoFits (SplitEq.new vars) n := by
  intro n
  have hr : s.rows = s.values := ProverAsm.Model.Gkr.rows_of_groups s hg
  obtain ⟨h4, hle, -⟩ := h.rep
  rw [hr, h.rows, ← hv, Nat.pow_succ] at hle
  have h3 := SplitEq.three_le_loBits (vars := vars) (by omega)
  have hk := SplitEq.loBits_le vars
  have hlo : (SplitEq.new vars).lo.size = 2 ^ (SplitEq.new vars).loBits := by
    show (eqTable (vars.take (SplitEq.new vars).loBits)).size = _
    rw [ProverAsm.Model.Gkr.size_eqTable, List.length_take, Nat.min_eq_left hk]
  have hhi : (SplitEq.new vars).hi.size = 2 ^ (vars.length - (SplitEq.new vars).loBits) := by
    show (eqTable (vars.drop (SplitEq.new vars).loBits)).size = _
    rw [ProverAsm.Model.Gkr.size_eqTable, List.length_drop]
  rw [EqFits, LoFits]
  generalize (SplitEq.new vars).loBits = b at h3 hk hlt hlo hhi ⊢
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 3 := ⟨b - 3, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, vars.length = c + 3 + u := ⟨vars.length - (c + 3), by omega⟩
  have hn : n ≤ 2 ^ c * 2 ^ u := by
    have : 2 ^ vars.length = 8 * (2 ^ c * 2 ^ u) := by rw [hu, Nat.pow_add, Nat.pow_add]; simp only [Nat.reducePow]; rw [Nat.mul_right_comm, Nat.mul_comm]
    omega
  have hpos : 0 < 2 ^ c * 2 ^ u := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  refine ⟨⟨by omega, by omega, ?_⟩, ?_⟩
  · rw [hhi, hu, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
    have := Nat.two_pow_pos u
    exact Nat.div_lt_of_lt_mul (by omega)
  · rw [hlo, Nat.add_sub_cancel, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
    omega


/-! ## The task's call -/

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {l1 l2 hold own : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {L : List (Nat × Nat)} {W : EqBufs} {eq : SplitEq} {b : TreeBufs} {s : Layer}

/-- **A task of `vertical::message` on the stack of the function**: its environment at `o`, its result at 1472. -/
theorem vmsg_call (H : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 readOnly) (hT : TablesAt m0 S productsRodata)
    (P : Kit.Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 .rdx) g.ps L hold h0 lines (depth m0 + 8) l1 l2 σ' pv sp bytes st.data) (hsp : VMessageSpec rt Sr) (hSr : Sr + 3184 ≤ S)
    (hpc : st.pc = Kraken.label! vMessageLabel) (hdi : reg st.data .rdi = gf m0 1472) {o task : Nat} (ho : o = 1728 ∨ o = 2336) (hsi : reg st.data .rsi = gf m0 o) (hdx : (reg st.data .rdx).toNat = task)
    (env : Reads (TaskIn m0 hold (vIn o)) (fun d ↦ VMessageEnvAt (TaskIn m0 hold (vIn o)) d (gf m0 o) s.values s.ones eq) st.data.dmem) (ht : task * ProverAsm.Model.Gkr.Vertical.TASK < (s.values.size + 63) / 64)
    (hw : 24 * s.values.size < 2 ^ 63) (hf : EqFits eq ((s.values.size + 63) / 64)) (hl : LoFits eq ((s.values.size + 63) / 64)) (hso : ProverAsm.Model.Gkr.Sorted s.ones) (hL : within [(1472, 1568)] L = true) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = retOf st.data → Kit.Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 .rdx) g.ps L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data →
      FrSame m0 [(1472, 1568)] st.data.dmem st'.data.dmem → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → OwnSame (l1 ++ pv.block 1 ++ l2) st.data.dmem st'.data.dmem →
      MsgAt st'.data.dmem (gf m0 1472) (ProverAsm.Model.Gkr.Vertical.messageTask s.values s.ones eq task) → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hpre := fun (h1 : RtPre rt Sr σ' st.data) (h2 : CallRule st.data) ↦ task_pre (F := vIn o) (o := 1472) (n := 96) H P.kept hSr (Rt.sub fun _ h ↦ List.mem_append_right _ h) hT (by decide) (by decide) (fun b hb ↦ P.mem hb)
    (by rcases ho with rfl | rfl <;> decide) env h1 h2
  refine Path.closure (Q0 := fun m d ↦ MsgAt d (reg m .rdi) _) H (psIn g m0) hop P hSr (o := 1472) (n := 96) (hsp s.values s.ones eq task (TaskIn m0 hold (vIn o))) hpc hdi (by decide) (fun h1 h2 ↦ ?_) hL hs fun st' a b' c d e f' g' ↦ cont st' a b' c d e (by rwa [hdi] at f') g'
  rw [← hsi, ← hdi] at hpre
  exact ⟨(hpre h1 h2).1, hdx, ht, hw, hf, hso, hl, (hpre h1 h2).2⟩

end

end

#guard_axioms vmsg_call
#guard_axioms v_fits

end ProverAsm.Bus.X64.Products.Two
