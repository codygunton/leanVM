module

public import ProverAsm.Bus.X64.Balance.Serial.Level
public import ProverAsm.Bus.X64.Balance.Serial.Blocks
import ProverAsm.Bus.X64.Balance.Leaves.Stretch
import all ProverAsm.Bus.X64.Balance.Serial.Cuts
import ProverAsm.Heavy

/-!
# The serial pass: the two levels of a side (x86-64)

`fours_step`: from directive 2682 to 2893 the products of four of the side's last leaves go to the second level. `sixteens_step`: from 2893 to 2618 their products go to the third. No assertion on the numbers of slots fails.
-/

namespace ProverAsm.Bus.X64.Balance.Serial

open LeanVM.Parameters LeanVM.Prover
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Model.Bus.Leaves (Levels writeAt)
open ProverAsm.Model.Bus.Stages (BusState)
open LeanVM.Protocol.Compile (Sponge)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

/-! ## The walks -/

@[expose] public section

/-- The elements left, the whole fours of them, and the slots that the next level has for them. -/
def nR : Sym := .bin .sub .W64 (va 0) (va 1)
def fS (x : Sym) : Sym := .bin .shr .W64 x (.lit 2)
def slS (j : Nat) : Sym := .bin .sub .W64 (va 2) (.bin .shr .W64 (va 1) (.lit j))

/-- The conditions of the two assertions on them: the products are more than the slots, or the slots are more than one more. -/
def cC (f c : Sym) : SBool := .and (.not (.cmp .ult .W64 f c)) (.not (.cmp .eq .W64 f c))
def p1S (f : Sym) : Sym := .bin .add .W64 f (.lit 1)
def flS (f c : Sym) : Sym := .bin .merge .W8 (p1S f) (.ite (.or (.cmp .ult .W64 c (p1S f)) (.cmp .eq .W64 c (p1S f))) (.lit 1) (.lit 0))
def cD (f c : Sym) : SBool := .cmp .eq .W8 (.bin .and .W8 (flS f c) (flS f c)) (.lit 0)

/-- Element `x` behind `a`. -/
def atS (a x : Sym) : Sym := .bin .add .W64 a (.bin .shl .W64 (.bin .add .W64 x (.bin .mul .W64 x (.lit 2))) (.lit 3))

/-- `2^59 - 4`. -/
def mk : Nat := 576460752303423484

def call5 (l : Nat) (S : SState) : Bool := writesWithin S [(0, 0, 8), (0, 16, 32), (0, 112, 120), (0, 200, 208), (0, 616, 624)] && S.reg .rsp == some (.ptr 0 (0 : Nat)) && S.reg .rdi == some (atS (va 3) (va 1)) &&
  S.reg .rsi == some (.bin .and .W64 nR (.lit mk)) && S.reg .rdx == some (atS (va 4) (.bin .shr .W64 (va 1) (.lit 2))) && S.reg .rcx == some (fS nR) && S.reg .rbx == some nR && S.reg .r12 == some (.bin .and .W64 nR (.lit mk)) &&
  S.reg .r13 == some (fS nR) && S.reg .r14 == some (atS (va 3) (va 1)) && S.reg .r15 == some (atS (va 4) (.bin .shr .W64 (va 1) (.lit 2))) && S.reg .rbp == some (.lit l)

def words5 (l : Nat) (S : SState) : Bool := hasWord (p5 l) S 0 (8 + 8) (va 1) && hasWord (p5 l) S 0 (16 + 8) (slS 2) && hasWord (p5 l) S 0 (104 + 8) (.lit mk) && hasWord (p5 l) S 0 (608 + 8) (.lit (24 * l))

def call7 (l : Nat) (S : SState) : Bool := writesWithin S [(0, 0, 8)] && S.reg .rsp == some (.ptr 0 (0 : Nat)) && S.reg .rdi == some (.reg .r15) &&
  S.reg .rsi == some (.bin .and .W64 (va 3) (va 0)) && S.reg .rdx == some (atS (va 4) (.bin .shr .W64 (va 1) (.lit 4))) && S.reg .rcx == some (fS (va 0)) && S.reg .rbx == some (atS (va 4) (.bin .shr .W64 (va 1) (.lit 4))) &&
  S.reg .r12 == some (.bin .and .W64 (va 3) (va 0)) && S.reg .r13 == some (fS (va 0)) && S.reg .r14 == some (slS 4) && S.reg .r15 == some (.reg .r15) && S.reg .rbp == some (.lit l)

def W5 (l : Nat) : Prop := ∃ S0 S1 S2 S3 S4, run code jtS [3753, 3758, 4098] (p5 l).i (p5 l).S = some [⟨[(.cmp .ult .W64 (va 0) (va 1), true)], S0, .at 3753⟩,
    ⟨[(.cmp .ult .W64 (va 2) (.bin .shr .W64 (va 1) (.lit 2)), true), (.cmp .ult .W64 (va 0) (va 1), false)], S1, .at 3758⟩,
    ⟨[(cC (fS nR) (slS 2), true), (.cmp .ult .W64 (va 2) (.bin .shr .W64 (va 1) (.lit 2)), false), (.cmp .ult .W64 (va 0) (va 1), false)], S2, .at 4098⟩,
    ⟨[(cD (fS nR) (slS 2), true), (cC (fS nR) (slS 2), false), (.cmp .ult .W64 (va 2) (.bin .shr .W64 (va 1) (.lit 2)), false), (.cmp .ult .W64 (va 0) (va 1), false)], S3, .at 4098⟩,
    ⟨[(cD (fS nR) (slS 2), false), (cC (fS nR) (slS 2), false), (.cmp .ult .W64 (va 2) (.bin .shr .W64 (va 1) (.lit 2)), false), (.cmp .ult .W64 (va 0) (va 1), false)], S4, .call productsIntoLabel 2728⟩] ∧
  call5 l S4 = true ∧ words5 l S4 = true

def W7 (l : Nat) : Prop := ∃ S1 S2 S3 S4, run code jtS [3762, 4098] (p7 l).i (p7 l).S = some [⟨[(.cmp .ult .W64 (va 2) (.bin .shr .W64 (va 1) (.lit 4)), true)], S1, .at 3762⟩,
    ⟨[(cC (fS (va 0)) (slS 4), true), (.cmp .ult .W64 (va 2) (.bin .shr .W64 (va 1) (.lit 4)), false)], S2, .at 4098⟩,
    ⟨[(cD (fS (va 0)) (slS 4), true), (cC (fS (va 0)) (slS 4), false), (.cmp .ult .W64 (va 2) (.bin .shr .W64 (va 1) (.lit 4)), false)], S3, .at 4098⟩,
    ⟨[(cD (fS (va 0)) (slS 4), false), (cC (fS (va 0)) (slS 4), false), (.cmp .ult .W64 (va 2) (.bin .shr .W64 (va 1) (.lit 4)), false)], S4, .call productsIntoLabel 2924⟩] ∧ call7 l S4 = true

/-- The conditions after the first call. -/
def cN : SBool := .not (.cmp .ult .W64 (va 2) (va 4))
def cZ (x : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 x (.lit 3)) (.lit 0)
def cM : SBool := .not (.cmp .ult .W64 (va 1) (va 2))

def W6 : Prop := ∃ S0 S1 S2, run code jtS [2735, 2883, 2893] p6.i p6.S = some [⟨[(cN, true)], S0, .at 2893⟩, ⟨[(cZ (va 0), true), (cN, false)], S1, .at 2883⟩, ⟨[(cZ (va 0), false), (cN, false)], S2, .at 2735⟩] ∧
  (∀ S ∈ [S0, S1, S2], writesWithin S [] = true ∧ S.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ S.reg .rbp = some (.reg .rbp) ∧ S.reg .r15 = some (.reg .r15) ∧ S.reg .r13 = some (va 2)) ∧ S0.reg .rcx = some (va 4) ∧
  S2.reg .rax = some (plS 3 1) ∧ S2.reg .rbx = some (.bin .and .W64 (va 0) (.lit 3))

def W8 : Prop := ∃ S0 S1 S2, run code jtS [2608, 2618, 2932] p8.i p8.S = some [⟨[(cM, true)], S0, .at 2618⟩, ⟨[(cZ (va 5), true), (cM, false)], S1, .at 2608⟩, ⟨[(cZ (va 5), false), (cM, false)], S2, .at 2932⟩] ∧
  (∀ S ∈ [S0, S1, S2], writesWithin S [] = true ∧ S.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ S.reg .rbp = some (.reg .rbp) ∧ S.reg .rbx = some (.reg .rbx) ∧ S.reg .r13 = some (va 1)) ∧ S0.reg .rcx = some (va 4) ∧
  S2.reg .rax = some (plS 3 0) ∧ S2.reg .r9 = some (.bin .and .W64 (va 5) (.lit 3))

end

public section

set_option Elab.async false in
theorem w5_all : ∀ l < 3, W5 l
  | 0, _ => ⟨_, _, _, _, _, w5_0, by decide +kernel, by decide +kernel⟩
  | 1, _ => ⟨_, _, _, _, _, w5_1, by decide +kernel, by decide +kernel⟩
  | 2, _ => ⟨_, _, _, _, _, w5_2, by decide +kernel, by decide +kernel⟩

set_option Elab.async false in
theorem w7_all : ∀ l < 3, W7 l
  | 0, _ => ⟨_, _, _, _, w7_0, by decide +kernel⟩
  | 1, _ => ⟨_, _, _, _, w7_1, by decide +kernel⟩
  | 2, _ => ⟨_, _, _, _, w7_2, by decide +kernel⟩

theorem w6_ok : W6 := ⟨_, _, _, w6, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem w8_ok : W8 := ⟨_, _, _, w8, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

section
variable [Host] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {v : Levels} {st : MachineState} {k l Sr : Nat}

/-- A word of the frame at a leaf of a walk. -/
theorem leaf_fw {i w ret : Nat} {ns : List Nat} {regs : List (Reg64 × Sym)} {words : List Write} {labels : List (Label × Nat)} {vregs : List (RegMm × List Sym)} {bounds : List (Sym × Nat)} {rs : List (BitVec 64 × Nat)} {vs : List (BitVec 64)}
    (hns : ns = rs.map (·.2)) (hl : rs.length ≤ 20) {lf : Leaf} {st1 : MachineState} (h : lf.Holds ((tm i ns w regs words labels ret vregs bounds).envAt k (gh c.m0 rs vs) st.data) k st1) {o n : Nat} {x : Sym}
    (hw : hasWord (tm i ns w regs words labels ret vregs bounds) lf.S 0 (o + 8) x = true) (hx : (x.eval ((tm i ns w regs words labels ret vregs bounds).envAt k (gh c.m0 rs vs) st.data)).toNat = n) : FW c st1.data o n := by
  have hrs := tm_regions (i := i) (w := w) (ret := ret) (regs := regs) (words := words) (labels := labels) (vregs := vregs) (bounds := bounds) (m0 := c.m0) (vs := vs) hns hl
  have := leaf_word h.1 hw (show ((tm i ns w regs words labels ret vregs bounds).regions (gh c.m0 rs vs))[0]? = some (frameReg c.m0 2456 64) by rw [hrs]; rfl)
  have e := congrArg₂ (fun a n ↦ ProverAsm.Runtime.WordAt st1.data.dmem a 8 n) (frame_slot (m0 := c.m0) (F := 2456) (n := 64) o) hx
  exact Eq.mp e this

omit [Host] in
theorem frw {m m' : MachineData} {o n : Nat} (h : FrSame c.m0 2456 (2456 + 8 + 64) [] m.dmem m'.dmem) (ho : o + 8 ≤ 2528) (hw : FW c m o n) : FW c m' o n := h.word rfl ho hw

omit [Host] in
theorem ofNat_nat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem level_block (h : Pass c F B V G ts s sp σ' lines v st.data) {k' : Nat} (hk : k' < 3) (hl : l < 3) : (levelAt v k' l).size ≤ levCap (levels1 c.a s) k' l ∧ (levB c V s k' l).2 = 24 * levCap (levels1 c.a s) k' l ∧
    (V k' l).toNat + 24 * levCap (levels1 c.a s) k' l < 2 ^ 64 ∧ 24 * levCap (levels1 c.a s) k' l < 2 ^ 63 := by
  have hl' := own_live h.base.body.call (levB_own (F := F) (B := B) (G := G) (ts := ts) (V := V) (c := c) (s := s) hk hl)
  exact ⟨by rw [h.size k' hk l hl]; exact size_cap, rfl, hl'.2.2.2.2.2, Nat.lt_trans hl'.2.2.2.1 (by decide)⟩

/-- **The products of four**: `xs` are the last leaves of the side, from slot `t` on. -/
theorem fours_step (hpi : ∀ cur, Spec (Kraken.label! productsIntoLabel) (ProductsIntoPre c.rt Sr cur) (ProductsIntoPost Sr cur)) (hp : Placed code k) (hE : AtEntry c) (hSr : Sr + 2464 ≤ c.S) (hl : l < 3) (h : Pass c F B V G ts s sp σ' lines v st.data)
    {t : Nat} {xs : List E} (hxl : xs.length = (levelAt v 0 l).size - t) (ht : t ≤ (levelAt v 0 l).size) (hxs : ∀ i, (hi : i < xs.length) → (levelAt v 0 l)[t + i]? = some (some xs[i]))
    (ht4 : t / 4 ≤ (levelAt v 1 l).size) (hc : xs.length / 4 ≤ (levelAt v 1 l).size - t / 4 ∧ (levelAt v 1 l).size - t / 4 ≤ xs.length / 4 + 1) (hpc : st.pc = Host.addrOf (k + 2682))
    (hsi : (reg st.data .rsi).toNat = (levelAt v 0 l).size) (h9 : (reg st.data .r9).toNat = t) (hbp : reg st.data .rbp = BitVec.ofNat 64 l) (h15 : reg st.data .r15 = BitVec.ofNat 64 (24 * l)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2893) ∧ Pass c F B V G ts s sp σ' lines (put v 1 l (writeAt (levelAt v 1 l) (t / 4) ((prods xs ((levelAt v 1 l).size - t / 4)).map some).toArray)) st'.data ∧
      (reg st'.data .rcx).toNat = (levelAt v 1 l).size - t / 4 ∧ reg st'.data .rbp = BitVec.ofNat 64 l ∧ reg st'.data .r15 = off (V 1 l) (24 * (t / 4)) ∧ FW c st'.data 8 t ∧ FW c st'.data 104 mk ∧ FW c st'.data 608 (24 * l) ∧
      FW c st'.data 16 ((levelAt v 1 l).size - t / 4) ∧ Reaches st st') st := by
  obtain ⟨S0, S1, S2, S3, S4, hw, hk5, hw5⟩ := w5_all l hl
  have b := h.base.body
  have hW0 : levB c V s 0 l ∈ ownS c F B V G ts s := levB_own (by decide) hl
  have hW1 : levB c V s 1 l ∈ ownS c F B V G ts s := levB_own (by decide) hl
  obtain ⟨z1, z2, z3, z4⟩ := level_block h (k' := 0) (by decide) hl
  obtain ⟨y1, y2, y3, y4⟩ := level_block h (k' := 1) (by decide) hl
  obtain ⟨e1, e2⟩ := h.lev (k := 1) (by decide) hl
  obtain ⟨e3, -⟩ := h.lev (k := 0) (by decide) hl
  rw [← h.size 1 (by decide) l hl] at e2
  have hn4 : (levelAt v 1 l).size < 2 ^ 64 := by omega
  let vs : List (BitVec 64) := [reg st.data .rsi, reg st.data .r9, BitVec.ofNat 64 (levelAt v 1 l).size, V 0 l, V 1 l]
  let env := (p5 l).envAt k (gh c.m0 ([] ++ []) vs) st.data
  have v0 : ((va 0).eval env).toNat = (levelAt v 0 l).size := hsi
  have v1 : ((va 1).eval env).toNat = t := h9
  have v2 : ((va 2).eval env).toNat = (levelAt v 1 l).size := ofNat_nat hn4
  have vR : (nR.eval env).toNat = xs.length := (sub_eval (by rw [v0, v1]; exact ht)).trans (by rw [v0, v1, hxl])
  have vF : ((fS nR).eval env).toNat = xs.length / 4 := (shr_eval _ (by decide)).trans (by rw [vR]; rfl)
  have vT : ((Sym.bin .shr .W64 (va 1) (.lit 2)).eval env).toNat = t / 4 := (shr_eval _ (by decide)).trans (by rw [v1]; rfl)
  have vS : ((slS 2).eval env).toNat = (levelAt v 1 l).size - t / 4 := (sub_eval (by rw [vT, v2]; exact ht4)).trans (by rw [vT, v2])
  have vP : ((p1S (fS nR)).eval env).toNat = xs.length / 4 + 1 := (inc_eval (by rw [vF]; omega)).trans (by rw [vF])
  have n0 : ∀ {b : Bool}, CmpOp.ult.apply .W64 (env.vars 40) (env.vars 41) = b → b = true → False := fun h1 h2 ↦ by
    have := of_decide_eq_true ((ult_dec h1).symm.trans h2)
    rw [show env.vars 40 = reg st.data .rsi from rfl, show env.vars 41 = reg st.data .r9 from rfl, hsi, h9] at this
    omega
  have n1 : ∀ {b : Bool}, CmpOp.ult.apply .W64 (env.vars 42) ((Sym.bin .shr .W64 (va 1) (.lit 2)).eval env) = b → b = true → False := fun h1 h2 ↦ by
    have := of_decide_eq_true ((ult_dec h1).symm.trans h2)
    rw [vT, show (env.vars 42).toNat = _ from v2] at this
    omega
  refine tm_walk hE b (by omega) hp [] [] vs hw hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun _ h ↦ absurd h List.not_mem_nil) List.Pairwise.nil (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st1 hl1 _ _ ↦ (n0 hl1.2.1.1 rfl).elim, fun st1 hl1 _ _ ↦ (n1 hl1.2.1.1 rfl).elim, fun st1 hl1 _ _ ↦ (slots_ok (f := (fS nR).eval env) (c := (slS 2).eval env) (by rw [vF, vS]; exact hc.1) (show _ = true from hl1.2.1.1)).elim,
      fun st1 hl1 _ _ ↦ (slots_ok' (c := (slS 2).eval env) (p := (p1S (fS nR)).eval env) (x := (p1S (fS nR)).eval env) (by rw [vS, vP]; exact hc.2) (show _ = true from hl1.2.1.1)).elim, fun st1 hl1 hr1 hk1 ↦ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · exact hbp
    · exact h15
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · refine ⟨rfl, fw_in (v := (levelAt v 1 l).size) ?_ v2⟩
      rw [show 752 + 24 * l = levOff 1 + 24 * l + 16 by show _ = 736 + _ + _; omega]
      exact e2
    · refine ⟨rfl, fw_in (v := (V 0 l).toNat) ?_ rfl⟩
      rw [show 904 + 24 * l = levOff 0 + 24 * l + 8 by show _ = 896 + _ + _; omega]
      exact e3
    · refine ⟨rfl, fw_in (v := (V 1 l).toNat) ?_ rfl⟩
      rw [show 744 + 24 * l = levOff 1 + 24 * l + 8 by show _ = 736 + _ + _; omega]
      exact e1
  -- the call
  simp only [call5, Bool.and_eq_true, beq_iff_eq] at hk5
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩ := hk5
  simp only [words5, Bool.and_eq_true] at hw5
  obtain ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩ := hw5
  have K := hk1 (o := 0) (δ' := 8) _ a2 rfl a1 rfl
  have st1' : Stay c passL (psRegion c :: ownS c F B V G ts s) st.data st1.data := K.stay0 hE b (fun y hy ↦ List.mem_cons.mp hy) rfl (by decide)
  have f8 : FW c st1.data 8 t := leaf_fw rfl (Nat.le_of_ble_eq_true rfl) hl1 w1 h9
  have f16 : FW c st1.data 16 ((levelAt v 1 l).size - t / 4) := leaf_fw rfl (Nat.le_of_ble_eq_true rfl) hl1 w2 vS
  have f104 : FW c st1.data 104 mk := leaf_fw rfl (Nat.le_of_ble_eq_true rfl) hl1 w3 (ofNat_nat (by decide))
  have f608 : FW c st1.data 608 (24 * l) := leaf_fw rfl (Nat.le_of_ble_eq_true rfl) hl1 w4 (ofNat_nat (by omega))
  have vsrc : (atS (va 3) (va 1)).eval env = off (V 0 l) (24 * t) := (at_eval _ _).trans (by rw [v1]; rfl)
  have vdst : (atS (va 4) (.bin .shr .W64 (va 1) (.lit 2))).eval env = off (V 1 l) (24 * (t / 4)) := (at_eval _ _).trans (by rw [vT]; rfl)
  have vM : ((Sym.bin .and .W64 nR (.lit mk)).eval env).toNat = xs.length / 4 * 4 := (mask_eval (by rw [vR]; omega)).trans (by rw [vR])
  have hcur0 : ∀ i, (hi : i < xs.length) → BytesAt st.data.dmem (off (off (V 0 l) (24 * t)) (24 * i)) xs[i].toBytes := scalars_of_slots (h.levels 0 (by decide) l hl).2 (by omega) hxs
  have hcur1 : ∀ {m' : MachineData}, Wrote c (ownS c F B V G ts s) (levB c V s 1 l) (24 * (t / 4)) (24 * ((levelAt v 1 l).size - t / 4)) st.data m' → ∀ i, (hi : i < xs.length) → BytesAt m'.dmem (off (off (V 0 l) (24 * t)) (24 * i)) xs[i].toBytes := fun {m'} hm i hi ↦ by
    have h5 := hcur0 i hi
    rw [off_off] at h5 ⊢
    intro j hj
    have hj' : j < 24 := by rwa [eBytes_length] at hj
    have h6 := h5 j hj
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at h6 ⊢
    rw [← h6]
    have hin : InRange (levB c V s 0 l).1 (levB c V s 0 l).2 (V 0 l + BitVec.ofNat 64 (24 * t + 24 * i + j)) := inRange_lt' (by rw [z2]; omega)
    refine hm _ (.inr hW0) _ hin fun hx ↦ ?_
    have hx2 : InRange (levB c V s 1 l).1 (levB c V s 1 l).2 (V 0 l + BitVec.ofNat 64 (24 * t + 24 * i + j)) := by
      have e5 : (off (V 1 l) (24 * (t / 4))).toNat = (V 1 l).toNat + 24 * (t / 4) := toNat_add_ofNat _ _ (by omega)
      have := (inRange_iff (show (off (V 1 l) (24 * (t / 4))).toNat + 24 * ((levelAt v 1 l).size - t / 4) ≤ 2 ^ 64 by omega)).mp hx
      exact (inRange_iff (show (V 1 l).toNat + 24 * levCap (levels1 c.a s) 1 l ≤ 2 ^ 64 by omega)).mpr (by omega)
    exact lev_ne h.nodup (by decide) hl (by decide) hl (by simp) (own_eq b.call hW0 hW1 hin hx2)
  have w01 : Wrote c (ownS c F B V G ts s) (levB c V s 1 l) (24 * (t / 4)) (24 * ((levelAt v 1 l).size - t / 4)) st.data st1.data := wrote_of st1'
  refine (eventually_reaches (into_step (o := 24 * t) (o' := 24 * (t / 4)) (cur := xs) hpi hE hSr K.body hl1.2.2.1 hW0 hW1 (lev_ne h.nodup (by decide) hl (by decide) hl (by simp)) ((hl1.1.regs _ _ a3).trans vsrc)
    ((congrArg BitVec.toNat (hl1.1.regs _ _ a4)).trans vM) ((hl1.1.regs _ _ a5).trans vdst) ((congrArg BitVec.toNat (hl1.1.regs _ _ a6)).trans vF) (by rw [z2]; omega) (by rw [y2]; omega) (hcur1 w01))).bind
    fun st2 ⟨⟨q1, b2, q2, q3, q4, q5⟩, hr2⟩ ↦ ?_
  have w12 : Wrote c (ownS c F B V G ts s) (levB c V s 1 l) (24 * (t / 4)) (24 * ((levelAt v 1 l).size - t / 4)) st1.data st2.data := Wrote.sub (lo' := 24 * (t / 4)) (n' := 24 * (xs.length / 4))
    (fun x hx q hq hn ↦ q4 q (mine_stk (bs := [x]) hE K.body (fun y hy ↦ List.mem_singleton.mp hy ▸ hx) (List.mem_singleton_self x) hq) hn) (Nat.le_refl _) (by omega) (by show (V 1 l).toNat + _ < _; omega)
  have keep : ∀ {r : Reg64} {y : Sym}, calleeSaved r = true → S4.reg r = some y → reg st2.data r = y.eval env := fun hr h ↦ (q3 _ hr).trans (hl1.1.regs _ _ h)
  have hpc2 : st2.pc = Host.addrOf (k + 2728) := q1.trans hl1.2.2.2
  have k15 := (keep rfl a11).trans vdst
  have kbp : reg st2.data .rbp = BitVec.ofNat 64 l := keep rfl a12
  have g16 := frw q5 (by omega) f16
  have one2 : FW c st2.data 160 1 ∧ FW c st2.data 168 0 := ⟨frw q5 (by omega) (st1'.fw h.one.1 (by decide) (by omega)), frw q5 (by omega) (st1'.fw h.one.2 (by decide) (by omega))⟩
  refine (stage_end (o := 24 * t) (o' := 24 * (t / 4)) (cur := xs) (W := levB c V s 0 l) chain1 wr1_ok hp hE (by omega) one2 g16 (by decide) hW0 hW1 k15 (by rw [y2]; omega) hc (by rw [z2]; omega) b2 (hcur1 (w01.trans w12)) q2 ?_).mono
    fun st3 ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ ↦ ?_
  · obtain ⟨T0, T1, T2, hw6, hT, t1, t2, t3⟩ := w6_ok
    obtain ⟨u1, u2, u3, u4, u5⟩ := hT T0 (by simp)
    obtain ⟨v1, v2', v3, v4, v5⟩ := hT T1 (by simp)
    obtain ⟨x1, x2, x3, x4, x5⟩ := hT T2 (by simp)
    have kb : (reg st2.data .rbx).toNat = xs.length := (congrArg BitVec.toNat (keep rfl a7)).trans vR
    have k12 : (reg st2.data .r12).toNat = xs.length / 4 * 4 := (congrArg BitVec.toNat (keep rfl a8)).trans vM
    have k13 : (reg st2.data .r13).toNat = xs.length / 4 := (congrArg BitVec.toNat (keep rfl a9)).trans vF
    have k14 := (keep rfl a10).trans vsrc
    let vs2 : List (BitVec 64) := [reg st2.data .rbx, reg st2.data .r12, reg st2.data .r13, reg st2.data .r14, BitVec.ofNat 64 ((levelAt v 1 l).size - t / 4)]
    have hall : ∀ y ∈ psRegion c :: ownS c F B V G ts s, y = psRegion c ∨ y ∈ ownS c F B V G ts s := fun y hy ↦ List.mem_cons.mp hy
    have e5 : (BitVec.ofNat 64 ((levelAt v 1 l).size - t / 4)).toNat = (levelAt v 1 l).size - t / 4 := ofNat_nat (by omega)
    have cN' : ∀ {b : Bool}, (!CmpOp.ult.apply .W64 (reg st2.data .r13) (BitVec.ofNat 64 ((levelAt v 1 l).size - t / 4))) = b → (b = true ↔ xs.length / 4 = (levelAt v 1 l).size - t / 4) := fun {b} hc' ↦ by
      rw [ult_dec (x := reg st2.data .r13) (y := BitVec.ofNat 64 ((levelAt v 1 l).size - t / 4)) rfl, k13, e5] at hc'
      rw [← hc', Bool.not_eq_true', decide_eq_false_iff_not]
      omega
    have cZ' : ∀ {b : Bool}, CmpOp.eq.apply .W64 (BinOp.apply .and .W64 (reg st2.data .rbx) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 0) = b → (b = true ↔ xs.length % 4 = 0) := fun {b} hc' ↦ by
      rw [eq_dec hc', decide_eq_true_iff, ← BitVec.toNat_inj, low3_eval, kb]
      rfl
    refine tm_walk hE b2 (by omega) hp [] [] vs2 hw6 hpc2 rfl rfl (Nat.le_of_ble_eq_true rfl) (fun _ h ↦ absurd h List.not_mem_nil) List.Pairwise.nil (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st3 hl3 hr3 hk3 ↦ .done _ ?_, fun st3 hl3 hr3 hk3 ↦ .done _ ?_, fun st3 hl3 hr3 hk3 ↦ .done _ ?_, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl <;> rfl
    · obtain rfl := List.mem_singleton.mp hw'
      exact ⟨rfl, fw_in g16 e5⟩
    · have K3 := hk3 (o := 8) (δ' := 0) [] u2 rfl u1 rfl
      exact ⟨K3.body, K3.stay0 hE b2 hall rfl rfl, hl3.1.regs _ _ u3, hl3.1.regs _ _ u4, hr3, .inl ⟨hl3.2.2, (cN' hl3.2.1.1).mp rfl, (congrArg BitVec.toNat (hl3.1.regs _ _ t1)).trans e5⟩⟩
    · have K3 := hk3 (o := 8) (δ' := 0) [] v2' rfl v1 rfl
      have := mt (cN' hl3.2.1.2.1).mpr Bool.false_ne_true
      exact ⟨K3.body, K3.stay0 hE b2 hall rfl rfl, hl3.1.regs _ _ v3, hl3.1.regs _ _ v4, hr3, .inr ⟨by omega, (congrArg BitVec.toNat (hl3.1.regs _ _ v5)).trans k13, .inl ⟨hl3.2.2, (cZ' hl3.2.1.1).mp rfl⟩⟩⟩
    · have K3 := hk3 (o := 8) (δ' := 0) [] x2 rfl x1 rfl
      have := mt (cN' hl3.2.1.2.1).mpr Bool.false_ne_true
      refine ⟨K3.body, K3.stay0 hE b2 hall rfl rfl, hl3.1.regs _ _ x3, hl3.1.regs _ _ x4, hr3, .inr ⟨by omega, (congrArg BitVec.toNat (hl3.1.regs _ _ x5)).trans k13, .inr ⟨hl3.2.2, mt (cZ' hl3.2.1.1).mpr Bool.false_ne_true, ?_, ?_⟩⟩⟩
      · exact (hl3.1.regs _ _ t2).trans ((place_eval (reg st2.data .r14) _ k12).trans (by rw [k14]; rfl))
      · exact (congrArg BitVec.toNat (hl3.1.regs _ _ t3)).trans ((low3_eval _).trans (by rw [show Sym.eval _ (va 0) = reg st2.data .rbx from rfl, kb]))
  · refine ⟨r1, h.write hE r2 (by decide) hl (by rw [prods_len]; omega) (((st1'.fr.trans q5).trans r3).mono (by decide)) ?_ (fun i hi ↦ ?_), r6, r7.trans kbp, r8.trans k15, frw r3 (by omega) (frw q5 (by omega) f8), frw r3 (by omega) (frw q5 (by omega) f104),
      frw r3 (by omega) (frw q5 (by omega) f608), frw r3 (by omega) g16, hr1.trans (hr2.trans r9)⟩
    · rw [prods_len]
      exact (w01.trans w12).trans r4
    · have hi' := hi
      rw [prods_len] at hi'
      rw [prods_get]
      exact r5 i hi'

/-- **The products of sixteen**: `ys` are the second level's elements from slot `t / 4` on. -/
theorem sixteens_step (hpi : ∀ cur, Spec (Kraken.label! productsIntoLabel) (ProductsIntoPre c.rt Sr cur) (ProductsIntoPost Sr cur)) (hp : Placed code k) (hE : AtEntry c) (hSr : Sr + 2464 ≤ c.S) (hl : l < 3) (h : Pass c F B V G ts s sp σ' lines v st.data)
    {t X : Nat} {ys : List E} (hyl : ys.length = (levelAt v 1 l).size - t / 4) (ht : t / 4 ≤ (levelAt v 1 l).size) (hys : ∀ i, (hi : i < ys.length) → (levelAt v 1 l)[t / 4 + i]? = some (some ys[i])) (ht2 : t < 2 ^ 64)
    (ht4 : t / 16 ≤ (levelAt v 2 l).size) (hc : ys.length / 4 ≤ (levelAt v 2 l).size - t / 16 ∧ (levelAt v 2 l).size - t / 16 ≤ ys.length / 4 + 1) (hpc : st.pc = Host.addrOf (k + 2893))
    (hcx : (reg st.data .rcx).toNat = ys.length) (hbp : reg st.data .rbp = BitVec.ofNat 64 l) (h15 : reg st.data .r15 = off (V 1 l) (24 * (t / 4))) (f8 : FW c st.data 8 t) (f16 : FW c st.data 16 ys.length) (f64 : FW c st.data 64 X) (hX : X < 2 ^ 64)
    (f104 : FW c st.data 104 mk) (f608 : FW c st.data 608 (24 * l)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2618) ∧ Pass c F B V G ts s sp σ' lines (put v 2 l (writeAt (levelAt v 2 l) (t / 16) ((prods ys ((levelAt v 2 l).size - t / 16)).map some).toArray)) st'.data ∧
      (reg st'.data .rcx).toNat = X ∧ reg st'.data .rbp = BitVec.ofNat 64 l ∧ FW c st'.data 608 (24 * l) ∧ Reaches st st') st := by
  obtain ⟨S1, S2, S3, S4, hw, hk7⟩ := w7_all l hl
  have b := h.base.body
  have hW0 : levB c V s 1 l ∈ ownS c F B V G ts s := levB_own (by decide) hl
  have hW1 : levB c V s 2 l ∈ ownS c F B V G ts s := levB_own (by decide) hl
  obtain ⟨z1, z2, z3, z4⟩ := level_block h (k' := 1) (by decide) hl
  obtain ⟨y1, y2, y3, y4⟩ := level_block h (k' := 2) (by decide) hl
  obtain ⟨e1, e2⟩ := h.lev (k := 2) (by decide) hl
  rw [← h.size 2 (by decide) l hl] at e2
  have hn4 : (levelAt v 2 l).size < 2 ^ 64 := by omega
  let vs : List (BitVec 64) := [reg st.data .rcx, BitVec.ofNat 64 t, BitVec.ofNat 64 (levelAt v 2 l).size, BitVec.ofNat 64 mk, V 2 l]
  let env := (p7 l).envAt k (gh c.m0 ([] ++ []) vs) st.data
  have v0 : ((va 0).eval env).toNat = ys.length := hcx
  have v1 : ((va 1).eval env).toNat = t := ofNat_nat ht2
  have v2 : ((va 2).eval env).toNat = (levelAt v 2 l).size := ofNat_nat hn4
  have vF : ((fS (va 0)).eval env).toNat = ys.length / 4 := (shr_eval _ (by decide)).trans (by rw [v0]; rfl)
  have vT : ((Sym.bin .shr .W64 (va 1) (.lit 4)).eval env).toNat = t / 16 := (shr_eval _ (by decide)).trans (by rw [v1]; rfl)
  have vS : ((slS 4).eval env).toNat = (levelAt v 2 l).size - t / 16 := (sub_eval (by rw [vT, v2]; exact ht4)).trans (by rw [vT, v2])
  have vP : ((p1S (fS (va 0))).eval env).toNat = ys.length / 4 + 1 := (inc_eval (by rw [vF]; omega)).trans (by rw [vF])
  have n1 : ∀ {b : Bool}, CmpOp.ult.apply .W64 (env.vars 42) ((Sym.bin .shr .W64 (va 1) (.lit 4)).eval env) = b → b = true → False := fun h1 h2 ↦ by
    have := of_decide_eq_true ((ult_dec h1).symm.trans h2)
    rw [vT, show (env.vars 42).toNat = _ from v2] at this
    omega
  refine tm_walk hE b (by omega) hp [] [] vs hw hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun _ h ↦ absurd h List.not_mem_nil) List.Pairwise.nil (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st1 hl1 _ _ ↦ (n1 hl1.2.1.1 rfl).elim, fun st1 hl1 _ _ ↦ (slots_ok (f := (fS (va 0)).eval env) (c := (slS 4).eval env) (by rw [vF, vS]; exact hc.1) (show _ = true from hl1.2.1.1)).elim,
      fun st1 hl1 _ _ ↦ (slots_ok' (c := (slS 4).eval env) (p := (p1S (fS (va 0))).eval env) (x := (p1S (fS (va 0))).eval env) (by rw [vS, vP]; exact hc.2) (show _ = true from hl1.2.1.1)).elim, fun st1 hl1 hr1 hk1 ↦ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · rfl
    · exact hbp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl
    · exact ⟨rfl, fw_in f8 v1⟩
    · refine ⟨rfl, fw_in (v := (levelAt v 2 l).size) ?_ v2⟩
      rw [show 992 + 24 * l = levOff 2 + 24 * l + 16 by show _ = 976 + _ + _; omega]
      exact e2
    · exact ⟨rfl, fw_in f104 (ofNat_nat (by decide))⟩
    · refine ⟨rfl, fw_in (v := (V 2 l).toNat) ?_ rfl⟩
      rw [show 984 + 24 * l = levOff 2 + 24 * l + 8 by show _ = 976 + _ + _; omega]
      exact e1
  -- the call
  simp only [call7, Bool.and_eq_true, beq_iff_eq] at hk7
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩ := hk7
  have K := hk1 (o := 0) (δ' := 8) _ a2 rfl a1 rfl
  have hall : ∀ y ∈ psRegion c :: ownS c F B V G ts s, y = psRegion c ∨ y ∈ ownS c F B V G ts s := fun y hy ↦ List.mem_cons.mp hy
  have st1' : Stay c [] (psRegion c :: ownS c F B V G ts s) st.data st1.data := K.stay0 hE b hall rfl (by decide)
  have vdst : (atS (va 4) (.bin .shr .W64 (va 1) (.lit 4))).eval env = off (V 2 l) (24 * (t / 16)) := (at_eval _ _).trans (by rw [vT]; rfl)
  have vM : ((Sym.bin .and .W64 (va 3) (va 0)).eval env).toNat = ys.length / 4 * 4 := (mask_eval' (x := (va 0).eval env) (by rw [v0]; omega)).trans (by rw [v0])
  have hcur0 : ∀ i, (hi : i < ys.length) → BytesAt st.data.dmem (off (off (V 1 l) (24 * (t / 4))) (24 * i)) ys[i].toBytes := scalars_of_slots (h.levels 1 (by decide) l hl).2 (by omega) hys
  have hcur1 : ∀ {m' : MachineData}, Wrote c (ownS c F B V G ts s) (levB c V s 2 l) (24 * (t / 16)) (24 * ((levelAt v 2 l).size - t / 16)) st.data m' → ∀ i, (hi : i < ys.length) → BytesAt m'.dmem (off (off (V 1 l) (24 * (t / 4))) (24 * i)) ys[i].toBytes := fun {m'} hm i hi ↦ by
    have h5 := hcur0 i hi
    rw [off_off] at h5 ⊢
    intro j hj
    have hj' : j < 24 := by rwa [eBytes_length] at hj
    have h6 := h5 j hj
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at h6 ⊢
    rw [← h6]
    have hin : InRange (levB c V s 1 l).1 (levB c V s 1 l).2 (V 1 l + BitVec.ofNat 64 (24 * (t / 4) + 24 * i + j)) := inRange_lt' (by rw [z2]; omega)
    refine hm _ (.inr hW0) _ hin fun hx ↦ ?_
    have hx2 : InRange (levB c V s 2 l).1 (levB c V s 2 l).2 (V 1 l + BitVec.ofNat 64 (24 * (t / 4) + 24 * i + j)) := by
      have e5 : (off (V 2 l) (24 * (t / 16))).toNat = (V 2 l).toNat + 24 * (t / 16) := toNat_add_ofNat _ _ (by omega)
      have := (inRange_iff (show (off (V 2 l) (24 * (t / 16))).toNat + 24 * ((levelAt v 2 l).size - t / 16) ≤ 2 ^ 64 by omega)).mp hx
      exact (inRange_iff (show (V 2 l).toNat + 24 * levCap (levels1 c.a s) 2 l ≤ 2 ^ 64 by omega)).mpr (by omega)
    exact lev_ne h.nodup (by decide) hl (by decide) hl (by simp) (own_eq b.call hW0 hW1 hin hx2)
  have w01 : Wrote c (ownS c F B V G ts s) (levB c V s 2 l) (24 * (t / 16)) (24 * ((levelAt v 2 l).size - t / 16)) st.data st1.data := wrote_of st1'
  refine (eventually_reaches (into_step (o := 24 * (t / 4)) (o' := 24 * (t / 16)) (cur := ys) hpi hE hSr K.body hl1.2.2.1 hW0 hW1 (lev_ne h.nodup (by decide) hl (by decide) hl (by simp)) ((hl1.1.regs _ _ a3).trans h15)
    ((congrArg BitVec.toNat (hl1.1.regs _ _ a4)).trans vM) ((hl1.1.regs _ _ a5).trans vdst) ((congrArg BitVec.toNat (hl1.1.regs _ _ a6)).trans vF) (by rw [z2]; omega) (by rw [y2]; omega) (hcur1 w01))).bind
    fun st2 ⟨⟨q1, b2, q2, q3, q4, q5⟩, hr2⟩ ↦ ?_
  have w12 : Wrote c (ownS c F B V G ts s) (levB c V s 2 l) (24 * (t / 16)) (24 * ((levelAt v 2 l).size - t / 16)) st1.data st2.data := Wrote.sub (lo' := 24 * (t / 16)) (n' := 24 * (ys.length / 4))
    (fun x hx q hq hn ↦ q4 q (mine_stk (bs := [x]) hE K.body (fun y hy ↦ List.mem_singleton.mp hy ▸ hx) (List.mem_singleton_self x) hq) hn) (Nat.le_refl _) (by omega) (by show (V 2 l).toNat + _ < _; omega)
  have keep : ∀ {r : Reg64} {y : Sym}, calleeSaved r = true → S4.reg r = some y → reg st2.data r = y.eval env := fun hr h ↦ (q3 _ hr).trans (hl1.1.regs _ _ h)
  have hpc2 : st2.pc = Host.addrOf (k + 2924) := q1.trans hl1.2.2.2
  have kbx := (keep rfl a7).trans vdst
  have kbp : reg st2.data .rbp = BitVec.ofNat 64 l := keep rfl a12
  have pass2 : ∀ {o n : Nat}, o + 8 ≤ 2528 → FW c st.data o n → FW c st2.data o n := fun ho hf ↦ frw q5 ho (st1'.fw hf rfl ho)
  have one2 : FW c st2.data 160 1 ∧ FW c st2.data 168 0 := ⟨pass2 (by omega) h.one.1, pass2 (by omega) h.one.2⟩
  refine (stage_end (o := 24 * (t / 4)) (o' := 24 * (t / 16)) (cur := ys) (W := levB c V s 1 l) chain2 wr2_ok hp hE (by omega) one2 (pass2 (by omega) f64) (by decide) hW0 hW1 kbx (by rw [y2]; omega) hc (by rw [z2]; omega) b2 (hcur1 (w01.trans w12)) q2 ?_).mono
    fun st3 ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ ↦ ?_
  · obtain ⟨T0, T1, T2, hw8, hT, t1, t2, t3⟩ := w8_ok
    obtain ⟨u1, u2, u3, u4, u5⟩ := hT T0 (by simp)
    obtain ⟨v1, v2', v3, v4, v5⟩ := hT T1 (by simp)
    obtain ⟨x1, x2, x3, x4, x5⟩ := hT T2 (by simp)
    have k12 : (reg st2.data .r12).toNat = ys.length / 4 * 4 := (congrArg BitVec.toNat (keep rfl a8)).trans vM
    have k13 : (reg st2.data .r13).toNat = ys.length / 4 := (congrArg BitVec.toNat (keep rfl a9)).trans vF
    have k14 : (reg st2.data .r14).toNat = (levelAt v 2 l).size - t / 16 := (congrArg BitVec.toNat (keep rfl a10)).trans vS
    have k15 : reg st2.data .r15 = off (V 1 l) (24 * (t / 4)) := (keep rfl a11).trans h15
    let vs2 : List (BitVec 64) := [reg st2.data .r12, reg st2.data .r13, reg st2.data .r14, reg st2.data .r15, BitVec.ofNat 64 X, BitVec.ofNat 64 ys.length]
    have e5 : (BitVec.ofNat 64 ys.length).toNat = ys.length := ofNat_nat (by omega)
    have cN' : ∀ {b : Bool}, (!CmpOp.ult.apply .W64 (reg st2.data .r13) (reg st2.data .r14)) = b → (b = true ↔ ys.length / 4 = (levelAt v 2 l).size - t / 16) := fun {b} hc' ↦ by
      rw [ult_dec (x := reg st2.data .r13) (y := reg st2.data .r14) rfl, k13, k14] at hc'
      rw [← hc', Bool.not_eq_true', decide_eq_false_iff_not]
      omega
    have cZ' : ∀ {b : Bool}, CmpOp.eq.apply .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 ys.length) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 0) = b → (b = true ↔ ys.length % 4 = 0) := fun {b} hc' ↦ by
      rw [eq_dec hc', decide_eq_true_iff, ← BitVec.toNat_inj, low3_eval, e5]
      rfl
    refine tm_walk hE b2 (by omega) hp [] [] vs2 hw8 hpc2 rfl rfl (Nat.le_of_ble_eq_true rfl) (fun _ h ↦ absurd h List.not_mem_nil) List.Pairwise.nil (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st3 hl3 hr3 hk3 ↦ .done _ ?_, fun st3 hl3 hr3 hk3 ↦ .done _ ?_, fun st3 hl3 hr3 hk3 ↦ .done _ ?_, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl <;> rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl
      · exact ⟨rfl, fw_in (pass2 (by omega) f64) (ofNat_nat hX)⟩
      · exact ⟨rfl, fw_in (pass2 (by omega) f16) e5⟩
    · have K3 := hk3 (o := 8) (δ' := 0) [] u2 rfl u1 rfl
      exact ⟨K3.body, K3.stay0 hE b2 hall rfl rfl, hl3.1.regs _ _ u3, hl3.1.regs _ _ u4, hr3, .inl ⟨hl3.2.2, (cN' hl3.2.1.1).mp rfl, (congrArg BitVec.toNat (hl3.1.regs _ _ t1)).trans (ofNat_nat hX)⟩⟩
    · have K3 := hk3 (o := 8) (δ' := 0) [] v2' rfl v1 rfl
      have := mt (cN' hl3.2.1.2.1).mpr Bool.false_ne_true
      exact ⟨K3.body, K3.stay0 hE b2 hall rfl rfl, hl3.1.regs _ _ v3, hl3.1.regs _ _ v4, hr3, .inr ⟨by omega, (congrArg BitVec.toNat (hl3.1.regs _ _ v5)).trans k13, .inl ⟨hl3.2.2, (cZ' hl3.2.1.1).mp rfl⟩⟩⟩
    · have K3 := hk3 (o := 8) (δ' := 0) [] x2 rfl x1 rfl
      have := mt (cN' hl3.2.1.2.1).mpr Bool.false_ne_true
      refine ⟨K3.body, K3.stay0 hE b2 hall rfl rfl, hl3.1.regs _ _ x3, hl3.1.regs _ _ x4, hr3, .inr ⟨by omega, (congrArg BitVec.toNat (hl3.1.regs _ _ x5)).trans k13, .inr ⟨hl3.2.2, mt (cZ' hl3.2.1.1).mpr Bool.false_ne_true, ?_, ?_⟩⟩⟩
      · exact (hl3.1.regs _ _ t2).trans ((place_eval (reg st2.data .r15) _ k12).trans (by rw [k15]; rfl))
      · exact (congrArg BitVec.toNat (hl3.1.regs _ _ t3)).trans ((low3_eval _).trans (by rw [show Sym.eval _ (va 5) = BitVec.ofNat 64 ys.length from rfl, e5]))
  · refine ⟨r1, h.write hE r2 (by decide) hl (by rw [prods_len]; omega) (((st1'.fr.trans q5).trans r3).mono (by decide)) ?_ (fun i hi ↦ ?_), r6, r7.trans kbp, frw r3 (by omega) (pass2 (by omega) f608), hr1.trans (hr2.trans r9)⟩
    · rw [prods_len]
      exact (w01.trans w12).trans r4
    · have hi' := hi
      rw [prods_len] at hi'
      rw [prods_get]
      exact r5 i hi'

end

#guard_axioms fours_step
#guard_axioms sixteens_step

end

end ProverAsm.Bus.X64.Balance.Serial
