module

public import ProverAsm.Bus.X64.VFold.Rw2State
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.VFold.Rw2State
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4
import ProverAsm.Heavy

/-!
# `vertical::fold`'s task: the rows' path

At `rw2` (input group `2 g` of rows, not covered) the code stages the identity at 4096, then: the
group's sixty-four rows within the table go to `rf2` (`rw2_full`); else the rows left from `128 g`
(at most 64, `rw2_panic` the other arm) are copied over the identity (`memcpy`, `rw2_pad`) to `pd2`.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverAsm.Bus.X64.ProductsInto (limbW badd bsub bult)
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

sym_walk wRw2 := run code jumpTargets cuts rw2.i rw2.S

/-- The edge from `rw2` to `rf2`: the group's rows, `3072 g + 1360` past the table less 1360. -/
def σRf : List (Nat × Sym) := [(44, .bin .sub .W64 (.bin .add .W64 (.var 34) (.var 48)) (.lit 1360))]

/-- The identity's staging at 4096: each row `1`, `0`, `0` (`F192::ONE`'s words, region 7). -/
def padW (Sy : SState) : Bool :=
  (List.range 192).all fun q => (List.range 8).all fun t =>
    findWrite 8 (4096 + (8 * q + t)) Sy.mem ==
      some (if q % 3 = 0 then .load 7 0 8 else if q % 3 = 1 then .load 7 8 8 else .lit 0, t)

theorem padW_get {Sy : SState} (h : padW Sy = true) {q t : Nat} (hq : q < 192) (ht : t < 8) :
    findWrite 8 (4096 + (8 * q + t)) Sy.mem =
      some (if q % 3 = 0 then .load 7 0 8 else if q % 3 = 1 then .load 7 8 8 else .lit 0, t) := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h q (List.mem_range.mpr hq)) t (List.mem_range.mpr ht)
  exact beq_iff_eq.mp this

theorem rw2_pad_ok : padW wRw2.S2 = true := by heavy_decide

theorem rw2_rf_ok : edgeOk2 σRf rw2 rf2 15 wRw2.S0 dirtyB = true ∧
    (rw2.dirty ++ dirtyB).all (covered σRf [] rw2 rf2) = true :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem rw2_pd_ok : callOk2 [] [] [] rw2 pd2 15 wRw2.S2 dirtyC [(8, 4096, 4096 + 1536)] [] = true ∧
    (rw2.dirty ++ dirtyB ++ [(8, 4096, 4096 + 1536)]).all (covered [] (exOf [] []) rw2 pd2) = true :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The identity's limbs: `1`, `0`, `0`. -/
theorem limbW_one (c : Fin 3) : limbW 1 c = if c.val = 0 then 1#64 else 0#64 := by
  rw [E.one_def]
  match c with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

theorem shl7 (x : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (128 * x) := by
  rw [ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide), shlN]
  congr 1
  ring

theorem min_eval {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true then BitVec.ofNat 64 a
      else BitVec.ofNat 64 b) = BitVec.ofNat 64 (min a b) := by
  rw [bult, toNat_of ha, toNat_of hb]
  by_cases h : a < b
  · simp [h, Nat.min_eq_left (by omega : a ≤ b)]
  · simp [h, Nat.min_eq_right (by omega : b ≤ a)]

theorem sub_eval {a b : Nat} (ha : a < 2 ^ 64) (hb : b ≤ a) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  rw [bsub]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, toNat_of ha, toNat_of (by omega)]; omega),
    toNat_of ha, toNat_of (by omega), toNat_of (by omega)]

theorem mul24_eval (a : Nat) :
    BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (24 * a) := by
  rw [ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide), shlN, badd, bmul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  ring

theorem row_addr (p : BitVec 64) (a : Nat) :
    BinOp.apply .add .W64 p (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 a)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
      p + BitVec.ofNat 64 (24 * a) := by
  rw [badd, bmul, badd, bmul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 2
  ring

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- **The rows' bytes from `o`** (`o + n` within the table): not wrapping, data memory, the task's
input. -/
theorem rows_obj (hpre : VFoldPre rt S inputs r eq dst i inp m0) {t : Nat} (ht : t < 3) {v : Array E}
    (hd : (vIn inputs t).data = .rows v) {o n : Nat} (h : o + n ≤ 24 * v.size) :
    NoWrap (dbuf m0 t + BitVec.ofNat 64 o) n ∧ Mapped m0.dmem (dbuf m0 t + BitVec.ofNat 64 o) n ∧
      Within inp (dbuf m0 t + BitVec.ofNat 64 o) n ∧ 24 * v.size ≤ 2 ^ 64 := by
  obtain ⟨⟨-, hdat, -⟩, -, -⟩ := input_at hpre ht
  rw [hd] at hdat
  obtain ⟨-, p, hp8, -, hes, hwin⟩ := hdat
  have hdb : dbuf m0 t = p := by rw [dbuf, word_of_usizeAt hp8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hnw := hes.1
  simp only [Array.length_toList] at hnw
  unfold NoWrap at hnw
  have hl : (v.toList.flatMap E.toBytes).length = 24 * v.size := by
    rw [ProverAsm.Bus.X64.ProductsInto.flatMap_length_uniform _ ProverAsm.Bus.X64.ProductsInto.E.toBytes_length,
      Array.length_toList]
  rw [hdb]
  refine ⟨?_, fun j hj => ?_, within_sub hwin (by omega), by omega⟩
  · unfold NoWrap
    by_cases hlt : p.toNat + o < 2 ^ 64
    · rw [toNat_add_ofNat _ _ hlt]; omega
    · have := (p + BitVec.ofNat 64 o).isLt
      omega
  rw [addr_add, ProverAsm.Bus.X64.ProductsInto.BytesAt.get? hes.2 (by rw [hl]; omega),
    List.getElem?_eq_getElem (by rw [hl]; omega)]
  rfl

/-- `F192::ONE`'s two words (region 7), wherever `Mem` holds. -/
theorem one_words (hpre : VFoldPre rt S inputs r eq dst i inp m0) {d : MachineData}
    (hM : Mem S inputs dst i m0 d) {env : Env} (h0 : env.mem0 = d.dmem)
    (hb : env.base 7 = (Kraken.label! oneL).toBitVec) :
    env.load 7 0 8 = 1#64 ∧ env.load 7 8 8 = 0#64 := by
  have hc := (const_facts hpre (t := (oneL, wordsLE [1, 0, 0])) (by simp [consts])).1
  have hb8 : ∀ q < 24, env.mem0.get? (env.base 7 + BitVec.ofNat 64 q) = (wordsLE [1, 0, 0])[q]? := fun q hq => by
    rw [h0, hb, const_now hpre hM (t := (oneL, wordsLE [1, 0, 0])) (by simp [consts]) (lt_of_lt_of_eq hq (by decide))]
    exact ProverAsm.Bus.X64.ProductsInto.BytesAt.get? hc (lt_of_lt_of_eq hq (by decide))
  refine ⟨load_usize ⟨by decide, fun j hj => ?_⟩, load_usize ⟨by decide, fun j hj => ?_⟩⟩
  · rw [NativeRustc.length_wordBytes] at hj
    rw [addr_add, hb8 _ (by omega)]
    interval_cases j <;> rfl
  · rw [NativeRustc.length_wordBytes] at hj
    rw [addr_add, hb8 _ (by omega)]
    interval_cases j <;> rfl

end

/-- `128 g` as the code shifts it. -/
abbrev x128 (g : Nat → BitVec 64) : BitVec 64 := BinOp.apply .shl .W64 (g 31) (BitVec.ofNat 64 7)

/-- The rows' path's first row: `min n (128 g)`. -/
abbrev minV (g : Nat → BitVec 64) : BitVec 64 :=
  if CmpOp.apply .ult .W64 (g 49) (x128 g) = true then g 49 else x128 g

/-- The padded copy's first row: `min n x` (the rows' count ghost 49). -/
def minS (x : Sym) : Sym := .ite (.cmp .ult .W64 (.var 49) x) (.var 49) x

/-- The padded copy's length: `24 (n - m)`. -/
def rdxS (m : Sym) : Sym :=
  .bin .add .W64 (.bin .shl .W64 (.bin .sub .W64 (.var 49) m) (.lit 3))
    (.bin .mul .W64 (.bin .shl .W64 (.bin .sub .W64 (.var 49) m) (.lit 3)) (.lit 2))

/-- The padded copy's source: row `m` of the rows (ghost 48). -/
def rsiS (m : Sym) : Sym := .bin .add .W64 (.var 48) (.bin .mul .W64 (.bin .add .W64 m (.bin .mul .W64 m (.lit 2))) (.lit 8))

theorem rw2_regs : wRw2.S2.reg .rdi = some (.ptr 8 4096) ∧ wRw2.S2.reg .rsp = some (.ptr 8 (-8)) ∧
    wRw2.S2.reg .rdx = some (rdxS (minS (.bin .shl .W64 (.var 31) (.lit 7)))) ∧
    wRw2.S2.reg .rsi = some (rsiS (minS (.bin .shl .W64 (.var 31) (.lit 7)))) := by
  heavy_decide

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- Group `g` of rows' output: its second input group's first row `64 (2 g + 1)` at most 63 past
the rows. -/
theorem rows_x {g : Nat → BitVec 64} {d : MachineData} (hP : Ph S inputs dst i m0 g d)
    (ht3 : (task inputs i).1 < 3) {v : Array E} (hd : (vIn inputs (task inputs i).1).data = .rows v) :
    64 * (2 * (g 31).toNat + 1) ≤ v.size + 63 := by
  have h1 := hP.lt
  have h2 := hP.en
  have e : vNOut inputs (task inputs i).1 = ((v.size + 63) / 64 + 1) / 2 := by
    unfold vNOut
    split
    · unfold Vertical.nOutOf
      rw [show inputs ⟨(task inputs i).1, _⟩ = vIn inputs (task inputs i).1 by simp only [vIn, ht3, ↓reduceDIte]]
      unfold Vertical.Input.len
      rw [hd]
    · omega
  omega

/-- `rw2`'s leaf to the full rows `rf2`: the group's sixty-four rows within the table. -/
theorem rw2_full (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {g : Nat → BitVec 64}
    {st st' : MachineState} {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X)
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) rw2 (fun g d => Prw2 S inputs dst i m0 g d ∧ X g d) g st)
    (hm : Match (rw2.envAt k g st.data) wRw2.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + rf2.i))
    {v : Array E} (hd : (vIn inputs (task inputs i).1).data = .rows v) (h48 : g 48 = dbuf m0 (task inputs i).1)
    (hle : 128 * (g 31).toNat + 64 ≤ v.size) :
    AtCX k S inputs dst i m0 X rf2 Prf2 st' := by
  have hP := hA.p.1
  obtain ⟨ht3, h31, h21, h17, h5, h30, hM', hk, -⟩ := stage_ctx hpre hS rfl rfl rfl hA hP.toPh
  let env := rw2.envAt k g st.data
  let G := gOf σRf env
  have hkeep : ∀ j, j ≠ 44 → G j = g j := fun j hj => gOf_keep rw2 σRf
    (by rw [σRf, List.lookup_cons, show (j == 44) = false from beq_false_of_ne hj]; rfl)
  have G44 : G 44 = dbuf m0 (task inputs i).1 + BitVec.ofNat 64 (3072 * (g 31).toNat) := by
    show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 34) (g 48)) (BitVec.ofNat 64 1360) = _
    rw [bsub, badd, hP.r34, h48, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 1360),
      ← BitVec.add_assoc, BitVec.add_sub_cancel, BitVec.add_comm]
  obtain ⟨hnw, hmap, hwin, -⟩ := rows_obj hpre ht3 hd (o := 3072 * (g 31).toNat) (n := 1536) (by omega)
  rw [← G44] at hnw hmap hwin
  refine ⟨_, hA.next (B := rf2) (H' := Hv inputs dst i m0) (P' := fun G d => Prf2 S inputs dst i m0 G d ∧ X G d)
    hm hpc (σ := σRf) (p := 15) (lim := dirtyB) rw2_rf_ok.1
    (fresh_one hpre hS rfl rfl (by decide +kernel) rfl (by decide) (by decide +kernel) (hk hm) hP.loc hP.ret
      h17 h5 rfl (by decide) ⟨hnw, hmap, hwin⟩)
    (fun q hq => by
      simp only [rf2, mk, List.mem_singleton] at hq
      subst hq
      exact alias_ret (k := k) (c := rf2) rfl hP.ret st'.data)
    (bounds_loop hpre (c := rf2) (k := k) (G := G) (d := st'.data) rfl rfl hP.loc h21
      (by rw [Env.base_eq (show (rf2.envAt k G st'.data).regions[11]? = some (g 26, 192) from rfl)];
          exact hP.chal) h30)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) rw2_rf_ok.2 h)) .inr)
    ⟨{toPh := hP.toPh.keep (hM' hm (edgeOk2_within rw2_rf_ok.1)) ((hm.df).trans hP.df)
        (fun j hj => hkeep j (by omega)) rfl,
      rb := (hkeep 37 (by decide)).trans hP.rb, rc := (hkeep 46 (by decide)).trans hP.rc,
      g47 := hP.g47, nc := hP.nc, rows := ⟨v, hd, hle, G44⟩ },
      x_next hpre hS rfl hA hP.loc hm (edgeOk2_within rw2_rf_ok.1) (by decide) hX hA.p.2⟩⟩

/-- **The rows from `n0` padded with the identity** at the local area's 4096 (`memcpy` of the rows
from `m = min n n0`, `n < n0 + 64`, over the identity a cut `A`'s walk staged, `padW`): at the loop's
cut `B` with `P'`, given `Ph` and the padded rows. -/
theorem pad_copy (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {Sm : Nat}
    (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S) {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hAc : A.rs.take 10 = baseRs) (hAb : A.born = [8, 9])
    (hAl : A.S.labels.lookup ".LCPI400_1" = some 6) (hAo : A.S.labels.lookup oneL = some 7)
    (hA14 : A.rs[14]? = some (29, 40)) {g : Nat → BitVec 64}
    {st st' : MachineState} {Sy : SState} (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) A P g st)
    (hP : Ph S inputs dst i m0 g st.data) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st' (.call "memcpy" B.i))
    (hBr : B.rs = loopRs) (hBal : B.aliases = [(.ptr 8 (-8), 9, 0)])
    (hBb : B.bounds = alignB ++ [alignFact 11 32, alignFact 11 16, (.var 30, 3)])
    (hok : callOk2 [] [] [] A B 15 Sy dirtyC [(8, 4096, 4096 + 1536)] [] = true)
    (hcv : (A.dirty ++ dirtyB ++ [(8, 4096, 4096 + 1536)]).all (covered [] (exOf [] []) A B) = true)
    (hpw : padW Sy = true) {mS : Sym} (hrdi : Sy.reg .rdi = some (.ptr 8 4096))
    (hrsp : Sy.reg .rsp = some (.ptr 8 (-8))) (hrdx : Sy.reg .rdx = some (rdxS mS))
    (hrsi : Sy.reg .rsi = some (rsiS mS))
    {v : Array E} (hd : (vIn inputs (task inputs i).1).data = .rows v) (h48 : g 48 = dbuf m0 (task inputs i).1)
    (h49 : g 49 = BitVec.ofNat 64 v.size) {n0 : Nat}
    (hmV : mS.eval (A.envAt k g st.data) = BitVec.ofNat 64 (min v.size n0)) (hlt : v.size < n0 + 64)
    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) (hx : X g st.data)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP' : ∀ d, Ph S inputs dst i m0 g d → PadAt d.dmem (g 23) v n0 → P' g d) :
    Eventually C.tr (fun st2 => ∃ G, At2 k m0 48 (Out S m0) (Hv inputs dst i m0) B
      (fun G d => P' G d ∧ X G d) G st2) st' := by
  obtain ⟨ht3, h31, h21, h17, h5, h30, -, hk, -⟩ := stage_ctx hpre hS hAc hAl hA14 hA hP
  let env := A.envAt k g st.data
  set m := min v.size n0 with hm1
  obtain ⟨hnw, hmap, hwin, h24n⟩ := rows_obj hpre ht3 hd (o := 24 * m) (n := 24 * (v.size - m)) (by omega)
  have hsub : BinOp.apply .sub .W64 (g 49) (mS.eval env) = BitVec.ofNat 64 (v.size - m) := by
    rw [hmV, h49, sub_eval (by omega) (by omega)]
  have hsf := stack_facts hpre
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hP.loc
  obtain ⟨-, -, h8, h9⟩ := regions_base (k := k) hAc g st.data
  have e4096 : (g 23 + BitVec.ofNat 64 4096).toNat = (g 23).toNat + 4096 := toNat_add_ofNat _ _ (by omega)
  have hw : writesWithin Sy dirtyC = true := by
    have h := hok
    simp only [callOk2, Bool.and_eq_true] at h
    exact h.1.1.1.1.2
  have hM1 := mem_dirtyC hpre hS hAc hA hP.toBase hm nil_W hw
  obtain ⟨o1, o2⟩ := one_words hpre hP.mem (env := env) rfl (hA.m.labels _ _ hAo)
  refine Eventually.monoR (copy_call hpre hS hcpy hSm (A := A) (B := B) (P' := fun G d => P' G d ∧ X G d)
    hAc hAb hA hP.toBase hm hpc
    (o := 4096) (n := 24 * (v.size - m)) (N := 1536) (by decide) (by omega)
    (by rw [show reg st'.data .rdi = _ from hm.regs .rdi _ hrdi]
        show env.base 8 + BitVec.ofInt 64 4096 = _
        rw [Env.base_eq h8]; rfl)
    (by rw [show reg st'.data .rdx = _ from hm.regs .rdx _ hrdx]
        show (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BinOp.apply .sub .W64 (g 49) (mS.eval env))
          (BitVec.ofNat 64 3)) (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BinOp.apply .sub .W64 (g 49)
            (mS.eval env)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2))).toNat = _
        rw [hsub, mul24_eval, toNat_of (by omega)])
    (by rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp,
          alias_ret (k := k) (c := A) hAc hP.ret st.data, Env.base_eq h9, hP.ret,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    (src := dbuf m0 (task inputs i).1 + BitVec.ofNat 64 (24 * m))
    (by rw [show reg st'.data .rsi = _ from hm.regs .rsi _ hrsi]
        show BinOp.apply .add .W64 (g 48) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (mS.eval env)
          (BinOp.apply .mul .W64 (mS.eval env) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
        rw [hmV, row_addr, h48])
    (fun j hj => hk hm _ (hmap j hj)) hnw
    (by
      by_cases hz : v.size - m = 0
      · unfold Apart; omega
      · exact apart_on_stack hpre (within_off hpre (by omega) hwin hnw (by omega)).1 (by rw [e4096]; omega)
          (by rw [e4096]; omega))
    (σ := []) (res := []) (resM := []) (p := 15) nil_W hok hcv
    fun st2 hM2 hdf2 hcp hout => ?_) fun st2 h => ⟨_, h⟩
  have eG : gC [] [] [] env st2.data = g := funext fun _ => rfl
  rw [eG]
  have hPh := hP.keep hM2 hdf2 (G := g) (fun _ _ => rfl) rfl
  obtain ⟨hfr, hal, hbd⟩ := loop_post hpre hBr hBal hBb hPh h21 h30
  refine ⟨hfr, hal, hbd, hP' st2.data hPh fun e he c hc u hu => ?_, hX _ _ _ _ hx rfl rfl (fun _ _ => rfl)
    (stk_call hpre hS hAc hA hP.toBase hm hw (o := 4096) (n := 24 * (v.size - m)) (by omega) hout)⟩
  by_cases hin : n0 + e < v.size
  · have hmx : m = n0 := by omega
    rw [hcp _ (by omega), addr_add, show 24 * m + (24 * e + 8 * c + u) = 24 * (n0 + e) + (8 * c + u) by
      rw [hmx]; ring]
    exact row_byte hpre (by omega) hM1 ht3 hd hin hc hu
  · have h1 : v.getD (n0 + e) 1 = 1 := by simp [Array.getD, hin]
    have e2 : (g 23 + BitVec.ofNat 64 (4096 + (24 * e + 8 * c + u))).toNat =
        (g 23).toNat + 4096 + (24 * e + 8 * c + u) := by rw [toNat_add_ofNat _ _ (by omega)]; omega
    rw [hout _ (fun h => by simp only at h; rw [e2] at h; omega), hm.mem 8 (g 23) 8768 h8 _ (by omega), h1]
    unfold memByte
    rw [show 4096 + (24 * e + 8 * c + u) = 4096 + (8 * (3 * e + c) + u) by ring,
      padW_get hpw (by omega) hu, limbW_one, show (3 * e + c) % 3 = c by omega]
    interval_cases c
    · simp only [↓reduceIte]; exact congrArg (fun w => some (Sym.byteOf w u)) o1
    · simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]; exact congrArg (fun w => some (Sym.byteOf w u)) o2
    · simp only [↓reduceIte, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide]; rfl

/-- **The rows' path** (`rw2`): the group's sixty-four rows within the table to `rf2`, else the rows
left padded with the identity at 4096 to `pd2`. -/
theorem rw2_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Sm : Nat} (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S) {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) rw2 (fun g d => Prw2 S inputs dst i m0 g d ∧ X g d) g st) :
    Eventually C.tr (fun st => AtCX k S inputs dst i m0 X rf2 Prf2 st ∨
      AtCX k S inputs dst i m0 X pd2 Ppd2 st) st := by
  have hP := hA.p.1
  obtain ⟨ht3, h31, -⟩ := stage_ctx hpre hS rfl rfl rfl hA hP.toPh
  obtain ⟨v, hd, h48, h49⟩ := hP.rows
  obtain ⟨-, -, -, h24n⟩ := rows_obj hpre ht3 hd (o := 0) (n := 0) (by omega)
  have hxb := rows_x hP.toPh ht3 hd
  have hx31 : g 31 = BitVec.ofNat 64 (g 31).toNat := ofNat_toNat64 _
  have hX7 : x128 g = BitVec.ofNat 64 (128 * (g 31).toNat) := by
    show BinOp.apply .shl .W64 (g 31) (BitVec.ofNat 64 7) = _
    conv_lhs => rw [hx31]
    exact shl7 _
  have hmV : minV g = BitVec.ofNat 64 (min v.size (128 * (g 31).toNat)) := by
    show (if CmpOp.apply .ult .W64 (g 49) (x128 g) = true then g 49 else x128 g) = _
    rw [hX7, h49, min_eval (a := v.size) (b := 128 * (g 31).toNat) (by omega) (by omega)]
  have hsub : BinOp.apply .sub .W64 (g 49) (minV g) =
      BitVec.ofNat 64 (v.size - min v.size (128 * (g 31).toNat)) := by
    rw [hmV, h49, sub_eval (by omega) (by omega)]
  have hC : (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (x128 g) (BitVec.ofNat 64 64)) (g 49) ||
      CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (x128 g) (BitVec.ofNat 64 64)) (g 49)) =
      decide (128 * (g 31).toNat + 64 ≤ v.size) := by
    rw [hX7, badd, ← BitVec.ofNat_add, h49, le_eval (st := 128 * (g 31).toNat + 64) (s := v.size) (by omega) (by omega)]
  have hL : (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (g 49) (minV g)) (BitVec.ofNat 64 64) &&
      !CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (g 49) (minV g)) (BitVec.ofNat 64 64)) =
      decide (64 < v.size - min v.size (128 * (g 31).toNat)) := by
    rw [hsub, gt_eval (by omega) (by omega)]
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wRw2 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have c := hc.1
    change (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (x128 g) (BitVec.ofNat 64 64)) (g 49) ||
      CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (x128 g) (BitVec.ofNat 64 64)) (g 49)) = true at c
    rw [hC, decide_eq_true_eq] at c
    exact .done _ (.inl (rw2_full hpre hS hX hA hm hpc hd h48 c))
  · have c1 := hc.1
    have c2 := hc.2.1
    change (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (g 49) (minV g)) (BitVec.ofNat 64 64) &&
      !CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (g 49) (minV g)) (BitVec.ofNat 64 64)) = true at c1
    change (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (x128 g) (BitVec.ofNat 64 64)) (g 49) ||
      CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (x128 g) (BitVec.ofNat 64 64)) (g 49)) = false at c2
    rw [hL, decide_eq_true_eq] at c1
    rw [hC, decide_eq_false_iff_not] at c2
    omega
  · have c2 := hc.2.1
    change (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (x128 g) (BitVec.ofNat 64 64)) (g 49) ||
      CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (x128 g) (BitVec.ofNat 64 64)) (g 49)) = false at c2
    rw [hC, decide_eq_false_iff_not] at c2
    obtain ⟨rdi, rsp, rdx, rsi⟩ := rw2_regs
    exact Eventually.monoR (pad_copy (B := pd2) (P' := Ppd2 S inputs dst i m0) hpre hS hcpy hSm rfl rfl rfl rfl rfl
      hA hP.toPh hm hpc rfl rfl rfl rw2_pd_ok.1 rw2_pd_ok.2 rw2_pad_ok rdi rsp rdx rsi hd h48 h49 hmV (by omega) hX hA.p.2
      fun d hPh hpad => ⟨hPh, hP.toRuns, hP.g47, hP.nc, v, hd, by omega, hpad⟩) fun _ h => .inr h

end

end

end ProverAsm.Bus.X64.VFold
