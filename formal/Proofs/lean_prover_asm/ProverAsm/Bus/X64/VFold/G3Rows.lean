module

public import ProverAsm.Bus.X64.VFold.G3Search
public import ProverAsm.Bus.X64.VFold.Rw2Step

/-!
# `vertical::fold`'s task: the second input group's rows

At `rw3` (input group `2 g + 1` of rows, not covered) the code stages the identity at 4096, then:
the group's sixty-four rows within the table go to `rf3` (`rw3_full`); else the rows left from
`64 (2 g + 1)` are copied over the identity (`pad_copy`) to `pd3`. Both are transposed to 1664 and
copied to 7168 (`rows_copy`), to `fo`.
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

theorem shl6 (x : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (64 * x) := by
  rw [ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide), shlN]
  congr 1
  ring

/-- `64 (2 g + 1)` as the code shifts it. -/
abbrev x64 (g : Nat → BitVec 64) : BitVec 64 := BinOp.apply .shl .W64 (g 47) (BitVec.ofNat 64 6)

/-- The second input group's rows' first row: `min n (64 (2 g + 1))`. -/
abbrev minV3 (g : Nat → BitVec 64) : BitVec 64 :=
  if CmpOp.apply .ult .W64 (g 49) (x64 g) = true then g 49 else x64 g

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- `rw3`'s leaf to the full rows `rf3`: the group's sixty-four rows within the table. -/
theorem rw3_full (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {g : Nat → BitVec 64}
    {st st' : MachineState} {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X)
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) rw3
      (fun g d => Prw3 S inputs dst i m0 g d ∧ X g d) g st)
    (hm : Match (rw3.envAt k g st.data) wRw3.S2 st'.data) (hpc : st'.pc = Host.addrOf (k + rf3.i))
    {v : Array E} (hd : (vIn inputs (task inputs i).1).data = .rows v) (h48 : g 48 = dbuf m0 (task inputs i).1)
    (hle : 64 * (2 * (g 31).toNat + 1) + 64 ≤ v.size) :
    AtCX k S inputs dst i m0 X rf3 Prf3 st' := by
  have hP := hA.p.1
  have hx := hA.p.2
  obtain ⟨ht3, h31, h21, h17, h5, h30, hM', hk, -⟩ := stage_ctx hpre hS rfl rfl rfl hA hP.toPh
  let env := rw3.envAt k g st.data
  let G := gOf σRf3 env
  have hkeep : ∀ j, j ≠ 44 → G j = g j := fun j hj => gOf_keep rw3 σRf3
    (by rw [σRf3, List.lookup_cons, show (j == 44) = false from beq_false_of_ne hj]; rfl)
  have G44 : G 44 = dbuf m0 (task inputs i).1 + BitVec.ofNat 64 (1536 * (2 * (g 31).toNat + 1)) := by
    show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 35) (g 48)) (BitVec.ofNat 64 1360) = _
    rw [bsub, badd, hP.r35, h48, show 3072 * (g 31).toNat + 2896 = 1536 * (2 * (g 31).toNat + 1) + 1360 by ring,
      BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 1360), ← BitVec.add_assoc,
      BitVec.add_sub_cancel, BitVec.add_comm]
  obtain ⟨hnw, hmap, hwin, -⟩ := rows_obj hpre ht3 hd (o := 1536 * (2 * (g 31).toNat + 1)) (n := 1536) (by omega)
  rw [← G44] at hnw hmap hwin
  have k31 : gOf σRf3 env 31 = g 31 := gOf_keep rw3 σRf3 rfl
  have hPh := hP.toPh.keep (hM' hm (edgeOk2_within rw3_rf_ok.1)) ((hm.df).trans hP.df)
    (fun j hj => hkeep j (by omega)) rfl
  refine ⟨_, hA.next (B := rf3) (H' := Hv inputs dst i m0) (P' := fun G d => Prf3 S inputs dst i m0 G d ∧ X G d)
    hm hpc (σ := σRf3) (p := 15) (lim := dirtyB) rw3_rf_ok.1
    (fresh_one hpre hS rfl rfl (by decide +kernel) rfl (by decide) (by decide +kernel) (hk hm) hP.loc hP.ret
      h17 h5 rfl (by decide) ⟨hnw, hmap, hwin⟩)
    (fun q hq => by
      simp only [rf3, mk, List.mem_singleton] at hq
      subst hq
      exact alias_ret (k := k) (c := rf3) rfl hP.ret st'.data)
    (bounds_loop hpre (c := rf3) (k := k) (G := G) (d := st'.data) rfl rfl hP.loc h21
      (by rw [Env.base_eq (show (rf3.envAt k G st'.data).regions[11]? = some (g 26, 192) from rfl)];
          exact hP.chal) h30)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) rw3_rf_ok.2 h)) .inr)
    ⟨{toQ3 := hP.toQ3.keep (by decide) rfl rfl hPh,
      nc := by rw [k31]; exact hP.nc,
      rows := ⟨v, hd, by rw [k31]; exact hle, by rw [k31]; exact G44⟩ },
      x_next hpre hS rfl hA hP.loc hm (edgeOk2_within rw3_rf_ok.1) (by decide) hX hx⟩⟩

/-- **The second input group's rows' path** (`rw3`): the group's sixty-four rows within the table to
`rf3`, else the rows left padded with the identity at 4096 to `pd3`. -/
theorem rw3_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Sm : Nat} (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S)
    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) rw3
      (fun g d => Prw3 S inputs dst i m0 g d ∧ X g d) g st) :
    Eventually C.tr (fun st => AtCX k S inputs dst i m0 X rf3 Prf3 st ∨
      AtCX k S inputs dst i m0 X pd3 Ppd3 st) st := by
  have hP := hA.p.1
  have hx := hA.p.2
  obtain ⟨ht3, h31, -⟩ := stage_ctx hpre hS rfl rfl rfl hA hP.toPh
  obtain ⟨v, hd, h48, h49⟩ := hP.rows
  obtain ⟨-, -, -, h24n⟩ := rows_obj hpre ht3 hd (o := 0) (n := 0) (by omega)
  have hxb := rows_x hP.toPh ht3 hd
  set x := (g 31).toNat with hxd
  have hX6 : x64 g = BitVec.ofNat 64 (64 * (2 * x + 1)) := by
    show BinOp.apply .shl .W64 (g 47) (BitVec.ofNat 64 6) = _
    rw [hP.g47]
    exact shl6 _
  have hmV : minV3 g = BitVec.ofNat 64 (min v.size (64 * (2 * x + 1))) := by
    show (if CmpOp.apply .ult .W64 (g 49) (x64 g) = true then g 49 else x64 g) = _
    rw [hX6, h49, min_eval (a := v.size) (b := 64 * (2 * x + 1)) (by omega) (by omega)]
  have hsub : BinOp.apply .sub .W64 (g 49) (minV3 g) =
      BitVec.ofNat 64 (v.size - min v.size (64 * (2 * x + 1))) := by
    rw [hmV, h49, sub_eval (by omega) (by omega)]
  have hC : CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (x64 g) (BitVec.ofNat 64 63)) (g 49) =
      decide (64 * (2 * x + 1) + 63 < v.size) := by
    rw [hX6, badd, ← BitVec.ofNat_add, h49, ultN (by omega) (by omega)]
  have hL : CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (g 49) (minV3 g)) (BitVec.ofNat 64 65) =
      decide (v.size - min v.size (64 * (2 * x + 1)) < 65) := by
    rw [hsub, ultN (by omega) (by decide)]
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wRw3 ⟨trivial, rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- more than 64 rows left: never
    have c1 := hc.1
    have c2 := hc.2.1
    change (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (g 49) (minV3 g)) (BitVec.ofNat 64 65)) = true at c1
    change (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (x64 g) (BitVec.ofNat 64 63)) (g 49)) = true at c2
    rw [hL, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    rw [hC, Bool.not_eq_true', decide_eq_false_iff_not] at c2
    omega
  · -- the rows left, padded
    have c2 := hc.2.1
    change (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (x64 g) (BitVec.ofNat 64 63)) (g 49)) = true at c2
    rw [hC, Bool.not_eq_true', decide_eq_false_iff_not] at c2
    obtain ⟨rdi, rsp, rdx, rsi⟩ := rw3_regs
    exact Eventually.monoR (pad_copy (B := pd3) (P' := Ppd3 S inputs dst i m0) hpre hS hcpy hSm rfl rfl rfl rfl rfl
      hA hP.toPh hm hpc rfl rfl rfl rw3_pd_ok.1 rw3_pd_ok.2.1 rw3_pd_ok.2.2 rdi rsp rdx rsi hd h48 h49 hmV
      (by omega) hX hx fun d hPh hpad => ⟨{ hP.toQ3 with toPh := hPh }, hP.nc, v, hd, by omega, hpad⟩) fun _ h => .inr h
  · -- the sixty-four rows within the table
    have c := hc.1
    change (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (x64 g) (BitVec.ofNat 64 63)) (g 49)) = false at c
    rw [hC, Bool.not_eq_false', decide_eq_true_eq] at c
    exact .done _ (.inl (rw3_full hpre hS hX hA hm hpc hd h48 (by omega)))

/-- **The second input group's full rows** (`rf3`): transposed from region 15 and copied to 7168, at
`fo`. -/
theorem rf3_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Sm : Nat} (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S)
    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) rf3
      (fun g d => Prf3 S inputs dst i m0 g d ∧ X g d) g st) :
    Eventually C.tr (fun st => AtCX k S inputs dst i m0 X fo Pfo st) st := by
  have hP := hA.p.1
  have hx := hA.p.2
  obtain ⟨ht3, -⟩ := stage_ctx hpre hS rfl rfl rfl hA hP.toPh
  obtain ⟨v, hd, hsz, h44⟩ := hP.rows
  obtain ⟨rdi, rdx, rsp, rsi, -⟩ := rp3_regs
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wRf3 ⟨rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine rows_copy (B := fo) (P' := Pfo S inputs dst i m0) hpre hS hcpy hSm rfl rfl rfl rfl hA hP.toPh hm hpc
    (od := 7168) (b := 600) (by decide) (by decide) (by decide) rdi rdx rsp rsi (σ := []) (fun _ _ => rfl) rfl
    (fun _ _ => rfl) rfl rfl rfl rf3_ok.1 rf3_ok.2.1 rf3_ok.2.2
    (src := fun e => v.getD (64 * (2 * (g 31).toNat + 1) + e) 1) (fun e he c hc => ?_) hX hx
    fun G d hPh hG hst => pfo_copy hP.toQ3 hPh hG (hst.trans (get_rows hd rfl hP.nc).symm)
  refine ProverAsm.Bus.X64.ProductsInto.Kernel.load_of_byteOf fun u hu => ?_
  rw [Env.base_eq (show (rf3.envAt k g st.data).regions[15]? = some (g 44, 1536) from rfl), h44, addr_add,
    show 1536 * (2 * (g 31).toNat + 1) + (0 + (24 * e + 8 * c) + u) =
      24 * (64 * (2 * (g 31).toNat + 1) + e) + (8 * c + u) by ring]
  exact row_byte hpre (by omega) hP.mem ht3 hd (by omega) hc hu

/-- **The second input group's padded rows** (`pd3`): transposed from 4096 and copied to 7168, at
`fo`. -/
theorem pd3_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Sm : Nat} (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S)
    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) pd3
      (fun g d => Ppd3 S inputs dst i m0 g d ∧ X g d) g st) :
    Eventually C.tr (fun st => AtCX k S inputs dst i m0 X fo Pfo st) st := by
  have hP := hA.p.1
  have hx := hA.p.2
  obtain ⟨v, hd, -, hpad⟩ := hP.rows
  obtain ⟨-, -, h8, -⟩ := regions_base (k := k) (c := pd3) rfl g st.data
  obtain ⟨-, -, -, -, rdi, rdx, rsp, rsi⟩ := rp3_regs
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wPd3 ⟨rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine rows_copy (B := fo) (P' := Pfo S inputs dst i m0) hpre hS hcpy hSm rfl rfl rfl rfl hA hP.toPh hm hpc
    (od := 7168) (b := 600) (by decide) (by decide) (by decide) rdi rdx rsp rsi (σ := []) (fun _ _ => rfl) rfl
    (fun _ _ => rfl) rfl rfl rfl pd3_ok.1 pd3_ok.2.1 pd3_ok.2.2
    (src := fun e => v.getD (64 * (2 * (g 31).toNat + 1) + e) 1) (fun e he c hc => ?_) hX hx
    fun G d hPh hG hst => pfo_copy hP.toQ3 hPh hG (hst.trans (get_rows hd rfl hP.nc).symm)
  refine ProverAsm.Bus.X64.ProductsInto.Kernel.load_of_byteOf fun u hu => ?_
  rw [Env.base_eq h8, show 4096 + (24 * e + 8 * c) + u = 4096 + (24 * e + 8 * c + u) by ring]
  exact hpad e he c hc u hu

end

end

end ProverAsm.Bus.X64.VFold
