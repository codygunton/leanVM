module

public import ProverAsm.Bus.X64.VFold.ExitWalk
public import ProverAsm.Bus.X64.VFold.Mq

/-!
# `vertical::fold`'s task: the exit

From `x0` (every group done, `VX`): the result zeroed and the message at 3232 copied to 1664
(`memcpy`, `x0_step`), `flush` of the copy (`x1_step`), its total stored at the result's `96 t`
and the return (`x2_step`): the contract's return, its messages `vfoldValue` (`vfoldValue_eq`: the
task's tree's `Message.finish` of `vmsgAt` at the task's end, zero in the others), its groups
`VDone`'s.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverAsm.Bus.X64.ProductsInto (beq64 inBytes_getElem? flatMap_length_uniform)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk lwk_eq)
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

/-- The task's end: `min (n_out t) (first + 32)`. -/
abbrev vEnd (inputs : Fin 3 → Vertical.Input) (i : Nat) : Nat :=
  min (vNOut inputs (task inputs i).1) ((task inputs i).2 + 32)

/-- After the copy (`x1c`): `Px0`, `VX`, the copy's `SplitEq` address (ghost 160) and block (161). -/
def Px1 [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq)
    (dst : Fin 3 → BitVec 64) (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Px0 S inputs dst i m0 g d ∧ VX inputs r eq dst i g d ∧ g 160 = g 25 ∧ g 161 = g 33

/-- After `flush` (`x2c`): `Px0`, the groups written, the copy's total the flushed message's. -/
def Px2 [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq)
    (dst : Fin 3 → BitVec 64) (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Px0 S inputs dst i m0 g d ∧ VDone inputs r dst i (g 31).toNat d.dmem ∧
    ∀ j (h : j < 12), g (148 + j) =
      lwk (j % 3) ((Vertical.Message.flush eq (vmsgAt inputs r eq i (g 31).toNat)).total ⟨j / 3, by omega⟩)

/-- The task's contract's return. -/
def VPost (S : Nat) (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m m' : MachineData) : Prop :=
  TaskPost S ((reg m .rdi, 288) :: (vfoldGroups inputs i).map (vfoldOut dst))
    (fun d ↦ EsAt d (reg m .rdi) ((List.finRange 3).flatMap fun t ↦ List.ofFn (vfoldValue inputs r eq i t)) ∧
      ∀ j ∈ vfoldGroups inputs i,
        BytesAt d (vfoldOut dst j).1 (groupEnc.enc (Vertical.foldGroup inputs (Vertical.splat r) j.1 j.2))) m m'

/-- The task's run's end: the contract's return. -/
def VFin [Host] (S : Nat) (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ VPost S inputs r eq dst i m0 st.data

end

public section

/-- **`vfoldValue`**: the task's tree's `Message.finish` of its message at its end, zero in the
others. -/
theorem vfoldValue_eq {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq} {i : Nat}
    (ht : (task inputs i).1 < 3) (u : Fin 3) :
    vfoldValue inputs r eq i u =
      if u = ⟨_, ht⟩ then Vertical.Message.finish eq (vmsgAt inputs r eq i (vEnd inputs i)) else 0 := by
  unfold vfoldValue vfoldVec
  rw [dite_eq_left_of_eq_true (eq_true ht)]
  unfold Vertical.taskVec Vertical.taskMsg vmsgAt
  rw [dite_eq_left_of_eq_true (eq_true ht)]
  simp only [vEnd, vNOut, ht, dite_true, Vertical.TASK, Nat.min_comm]
  rfl

theorem fix36_eval [Kraken.Labels] {env : Env} {n : Nat} (h : env.vars 36 = BitVec.ofNat 64 n) (s : Sym) :
    (fix36 n s).eval env = s.eval env := by
  fun_induction fix36 n s with
  | case1 c a b hc ih =>
    have e : BitVec.ofNat 64 n = BitVec.ofNat 64 c := BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
    show _ = (if CmpOp.apply .eq .W64 (env.vars 36) (BitVec.ofNat 64 c) = true then a.eval env else b.eval env)
    rw [h, e, beq64, beq_self_eq_true, ite_eq_left_of_eq_true _ _ (eq_true rfl), ih]
  | case2 c a b hc ih =>
    have e : BitVec.ofNat 64 n ≠ BitVec.ofNat 64 c := fun e => hc (by
      have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega)
    show _ = (if CmpOp.apply .eq .W64 (env.vars 36) (BitVec.ofNat 64 c) = true then a.eval env else b.eval env)
    rw [h, beq64, beq_eq_false_iff_ne.mpr e, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), ih]
  | case3 => rfl

/-- The message's words at 3232 at `x0`. -/
theorem msgV_x0 : ∀ q < 62, (⟨8, 3232 + 8 * q, 8, msgV q⟩ : Write) ∈ x0.words := by
  decide

/-- The copy's word `q`: its sums and totals, block, `SplitEq` address. -/
def cpV (q : Nat) : Sym := if q < 60 then .var (100 + q) else if q = 60 then .var 161 else .var 160

theorem cpV_x1 : ∀ q < 62, (⟨8, 1664 + 8 * q, 8, cpV q⟩ : Write) ∈ x1c.words := by
  decide

theorem zeroW_x2 : ∀ w < 36, (⟨1, 8 * w, 8, .lit 0⟩ : Write) ∈ x2c.words := by
  decide

theorem resCp_find : ∀ q < 62,
    resCp.find? (fun x => x.2.2 == (if q < 60 then 100 + q else if q = 60 then 161 else 160)) =
      some (8, 1664 + 8 * q, if q < 60 then 100 + q else if q = 60 then 161 else 160) := by
  decide

theorem resCp_none {j : Nat} (h : j < 100 ∨ 162 ≤ j) : resCp.find? (fun x => x.2.2 == j) = none := by
  rw [List.find?_eq_none]
  intro x hx
  simp only [resCp, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  rcases hx with ⟨q, hq, rfl⟩ | rfl | rfl <;> simp only [beq_iff_eq] <;> omega

theorem resT_find : ∀ j < 12, resT.find? (fun x => x.2.2 == 148 + j) = some (8, 2048 + 8 * j, 148 + j) := by
  decide

theorem resT_none {j : Nat} (h : j < 148 ∨ 160 ≤ j) : resT.find? (fun x => x.2.2 == j) = none := by
  rw [List.find?_eq_none]
  intro x hx
  simp only [resT, List.mem_map, List.mem_range] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  simp only [beq_iff_eq]
  omega

section
variable [Host] {rt : Runtime} {S k : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- **The groups written stay** where memory changed only on the task's stack and in the result. -/
theorem VDone.keepOut (hpre : VFoldPre rt S inputs r eq dst i inp m0) {n : Nat} {d d' : DataMem}
    (h : VDone inputs r dst i n d)
    (hk : ∀ a, ¬Stk m0 S a → ¬InRange (reg m0 .rdi) 288 a → d'.get? a = d.get? a) :
    VDone inputs r dst i n d' :=
  h.keep fun j hj _ x hx => hk _ (fun ⟨h1, h2⟩ => by
      obtain ⟨-, -, -, hap, -⟩ := out_facts hpre hj
      have hsf := stack_facts hpre
      unfold Apart at hap
      rw [rsp_sub_toNat hpre le_rfl] at hap
      rw [out_addr hpre hj hx] at h1 h2
      omega)
    fun hr => by
      obtain ⟨-, -, -, -, hres⟩ := out_facts hpre hj
      rw [inRange_iff (res_facts hpre).1, out_addr hpre hj hx] at hr
      unfold Apart at hres
      omega

/-- **The message's block is below `hi`'s size**, at a group up to the task's end. -/
theorem vmsgAt_block_le (hpre : VFoldPre rt S inputs r eq dst i inp m0) {n : Nat}
    (hn : n ≤ vNOut inputs (task inputs i).1) : (vmsgAt inputs r eq i n).block < eq.hi.size := by
  obtain ⟨-, -, hfit⟩ := eq_fits hpre
  have hfirst := (task_first hpre).2
  have h0 : ∃ x < vNOut inputs (task inputs i).1,
      (Vertical.Message.new eq (task inputs i).2).block = x / 2 ^ (eq.loBits - 3) := ⟨_, hfirst, rfl⟩
  obtain ⟨x, hx, e⟩ : ∃ x < vNOut inputs (task inputs i).1,
      (vmsgAt inputs r eq i n).block = x / 2 ^ (eq.loBits - 3) := by
    unfold vmsgAt
    split
    · exact foldl_block _ _ h0 fun y hy => by
        have := List.mem_range'_1.mp hy
        omega
    · exact h0
  rw [e]
  exact Nat.lt_of_le_of_lt (Nat.div_le_div_right (by omega)) hfit

omit [Host] in
/-- A group of the task is below its end. -/
theorem vfoldGroups_lt {j : Fin 3 × Nat} (hj : j ∈ vfoldGroups inputs i) : j.2 < vEnd inputs i := by
  unfold vfoldGroups at hj
  dsimp only at hj
  by_cases h : (task inputs i).1 < 3
  · rw [dite_eq_left_of_eq_true (eq_true h)] at hj
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hj
    have := List.mem_range'_1.mp (List.mem_filter.mp hg).1
    simp only [vEnd, task, Vertical.TASK] at this ⊢
    omega
  · rw [dite_eq_right_of_eq_false (eq_false h)] at hj
    cases hj

/-- The task's end at `x0`: `g 31` is `vEnd`. -/
theorem x0_end {g : Nat → BitVec 64} {d : MachineData} (hP : Px0 S inputs dst i m0 g d) :
    (g 31).toNat = vEnd inputs i := by
  rw [hP.done, hP.en]

/-- **The exit's `memcpy`**: the result zeroed, the message copied to 1664, to `x1c`. -/
theorem x0_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Sm : Nat} (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) x0
      (fun g d => Px0 S inputs dst i m0 g d ∧ VX inputs r eq dst i g d) g st) :
    Eventually C.tr (fun st => ∃ g', At2 k m0 48 (Out S m0) (Hv inputs dst i m0) x1c
      (Px1 S inputs r eq dst i m0) g' st) st := by
  obtain ⟨hP, hx⟩ := hA.p
  let env := x0.envAt k g st.data
  obtain ⟨-, -, h8, h9⟩ := regions_base (k := k) (c := x0) rfl g st.data
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hP.loc
  obtain ⟨-, -, hl3⟩ := id hP.loc
  have hsf := stack_facts hpre
  have hres := res_facts hpre
  have h21 := g21_of hA rfl rfl
  have b1 : env.regions[1]? = some (reg m0 .rdi, 288) := by
    have e : env.regions[1]? = some (g Reg64.rdi.idx, 288) := rfl
    rw [e, hA.fixed.regs]
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wX0 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨rdi, rsi, rdx, rsp⟩ := x0_regs
  have l8 : (g 23 - BitVec.ofNat 64 8).toNat = (g 23).toNat - 8 := toNat_sub_ofNat (by omega)
  have hrdi : reg st1.data .rdi = g 23 + BitVec.ofNat 64 1664 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdi]
    show env.base 8 + BitVec.ofInt 64 1664 = _
    rw [Env.base_eq h8]; rfl
  have hrsi : reg st1.data .rsi = g 23 + BitVec.ofNat 64 3232 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rsi]
    show env.base 8 + BitVec.ofInt 64 3232 = _
    rw [Env.base_eq h8]; rfl
  have hrdx : (reg st1.data .rdx).toNat = 512 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx]; rfl
  have hrsp : rspOf st1.data = g 23 - BitVec.ofNat 64 8 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ rsp, alias_ret (k := k) (c := x0) rfl hP.ret st.data,
      Env.base_eq h9, hP.ret, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hex : ∀ a, InLim env [(1, 0, 288)] a → W S inputs dst i m0 a := by
    rintro a ⟨q, hq, b, sz, hb, ha1, ha2⟩
    simp only [List.mem_singleton] at hq
    subst hq
    rw [b1] at hb
    cases hb
    dsimp only at ha1 ha2
    exact .inr ⟨_, List.mem_cons_self .., (inRange_iff hres.1).mpr ⟨by omega, by omega⟩⟩
  have hw : writesWithin wX0.S0 ([(1, 0, 288)] ++ dirtyC) = true := by
    have hok := x0_x1.1
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.2
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have es : (g 23 + BitVec.ofNat 64 3232).toNat = (g 23).toNat + 3232 := toNat_add_ofNat _ _ (by omega)
  have eo : (g 23 + BitVec.ofNat 64 1664).toNat = (g 23).toNat + 1664 := toNat_add_ofNat _ _ (by omega)
  -- the message at 3232 at the call
  have hsrc : ∀ q < 62, ∀ t < 8, st1.data.dmem.get? (g 23 + BitVec.ofNat 64 3232 + BitVec.ofNat 64 (8 * q + t)) =
      some (Sym.byteOf ((msgV q).eval env) t) := by
    intro q hq t ht
    rw [addr_add, hm.mem 8 (g 23) 8768 h8 _ (by omega)]
    unfold memByte
    rw [x0_free _ (by omega), ← Env.base_eq h8, show 3232 + (8 * q + t) = 3232 + 8 * q + t by omega]
    exact hA.m.known _ (msgV_x0 q hq) t ht
  -- memory off the stack and the result
  have hst1 : ∀ a, ¬Stk m0 S a → ¬InRange (reg m0 .rdi) 288 a → st1.data.dmem.get? a = st.data.dmem.get? a := by
    intro a hs hr
    refine (hm.sameOutside_within hA.wf hw) a fun ⟨q, hq, b, sz, hb, ha1, ha2⟩ => ?_
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_singleton] at hq
      subst hq
      rw [b1] at hb
      cases hb
      dsimp only at ha1 ha2
      exact hr ((inRange_iff hres.1).mpr ⟨by omega, by omega⟩)
    · rw [dirtyC, List.mem_append] at hq
      rcases hq with hq | hq
      · exact hs (stk_dirty hpre hS rfl hA.fixed hP.loc ⟨q, hq, b, sz, hb, ha1, ha2⟩)
      · simp only [List.mem_singleton] at hq
        subst hq
        rw [h9] at hb
        cases hb
        dsimp only at ha1 ha2
        rw [hP.ret, toNat_sub_ofNat (by omega)] at ha1 ha2
        exact hs ⟨by omega, by omega⟩
  refine Eventually.monoR (copy_call hpre hS hcpy hSm (A := x0) (B := x1c) (P' := Px1 S inputs r eq dst i m0)
    rfl rfl hA hP.toBase hm hpc (o := 1664) (n := 512) (N := 512) (by decide) le_rfl hrdi hrdx hrsp
    (src := g 23 + BitVec.ofNat 64 3232) hrsi
    (fun j hj => by rw [addr_add]; exact hk1 _ (hA.wf.mapped 8 (g 23) 8768 h8 (3232 + j) (by omega)))
    (by unfold NoWrap; rw [es]; omega)
    (by unfold Apart; rw [eo, es]; omega)
    (σ := []) (res := []) (resM := resCp) (p := 11) hex x0_x1.1 x0_x1.2 fun st2 hM2 hdf2 hcp hout => ?_)
    fun st2 h => ⟨_, h⟩
  let G := gC [] [] resCp env st2.data
  have low : ∀ j, (j < 100 ∨ 162 ≤ j) → G j = g j := fun j hj => Products.VMessage.gC_low (resCp_none hj) rfl
  have hcopy : ∀ q < 62, G (if q < 60 then 100 + q else if q = 60 then 161 else 160) = (msgV q).eval env := by
    intro q hq
    show gC [] [] resCp env st2.data _ = _
    rw [Products.VMessage.gC_res (resCp_find q hq), Env.base_eq h8]
    apply ProverAsm.Commit.X64.word_of_bytes
    intro t ht
    rw [addr_add, show 1664 + 8 * q + t = 1664 + (8 * q + t) by omega, hcp _ (by omega)]
    exact hsrc q hq t ht
  have hm100 : ∀ j < 60, G (100 + j) = g (100 + j) := fun j hj => by
    have := hcopy j (by omega)
    simp only [show j < 60 from hj, ite_true] at this
    rw [this]
    show (msgV j).eval env = _
    rw [show msgV j = .var (100 + j) from ite_eq_left_iff.mpr (fun h => absurd hj h)]
    rfl
  have h160 : G 160 = g 25 := by
    have := hcopy 61 (by decide)
    simp only [show ¬(61 < 60) by decide, show ¬(61 = 60) by decide, ite_false] at this
    rw [this]
    show env.base 10 + BitVec.ofInt 64 0 = g 25
    rw [Env.base_eq (show env.regions[10]? = some (g 25, 80) from rfl), show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
  have h161 : G 161 = g 33 := by
    have := hcopy 60 (by decide)
    simp only [show ¬(60 < 60) by decide, ite_true, ite_false] at this
    exact this
  have hPl : Pl S inputs dst i m0 G st2.data :=
    hP.toPl.keep hM2 hdf2 (fun j hj _ _ _ => low j (by omega)) (low 99 (by omega))
  have h31 : G 31 = g 31 := low 31 (by omega)
  have h33 : G 33 = g 33 := low 33 (by omega)
  have hk2 : ∀ a, ¬Stk m0 S a → ¬InRange (reg m0 .rdi) 288 a → st2.data.dmem.get? a = st.data.dmem.get? a :=
    fun a hs hr => (hout a fun h => hs ⟨h.1, by omega⟩).trans (hst1 a hs hr)
  refine ⟨fresh2_none (by decide), fun q hq => ?_, alignB_ok hpre (c := x1c) rfl hPl.loc
      ((low 21 (by omega)).trans h21) st2.data,
    ⟨⟨hPl, by show (G 31).toNat = (G 32).toNat; rw [h31, low 32 (by omega)]; exact hP.done⟩,
      ⟨by show MsgQ (vmsgAt inputs r eq i (G 31).toNat) G; rw [h31]; exact hx.1.keep h33 hm100,
        by show VDone inputs r dst i (G 31).toNat st2.data.dmem; rw [h31]; exact hx.2.keepOut hpre hk2⟩,
      h160.trans (low 25 (by omega)).symm, h161.trans h33.symm⟩⟩
  simp only [x1c, x1, mkX, List.mem_singleton] at hq
  subst hq
  exact alias_ret (c := x1c) rfl hPl.ret st2.data

/-- **The exit's `flush`** of the copy: its total the flushed message's, to `x2c`. -/
theorem x1_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Sf : Nat} (hF : FlushSpecW C Sf) (hSf : Sf + 8888 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) x1c (Px1 S inputs r eq dst i m0) g st) :
    Eventually C.tr (fun st => ∃ g', At2 k m0 48 (Out S m0) (Hv inputs dst i m0) x2c
      (Px2 S inputs r eq dst i m0) g' st) st := by
  obtain ⟨hP, hx, h160, h161⟩ := hA.p
  let env := x1c.envAt k g st.data
  let m := vmsgAt inputs r eq i (g 31).toNat
  obtain ⟨-, -, h8, h9⟩ := regions_base (k := k) (c := x1c) rfl g st.data
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hP.loc
  obtain ⟨-, -, hl3⟩ := id hP.loc
  have hsf := stack_facts hpre
  have h21 := g21_of hA rfl rfl
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wX1 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨rdi, rsp⟩ := x1_regs
  have l8 : (g 23 - BitVec.ofNat 64 8).toNat = (g 23).toNat - 8 := toNat_sub_ofNat (by omega)
  have eo : (g 23 + BitVec.ofNat 64 1664).toNat = (g 23).toNat + 1664 := toNat_add_ofNat _ _ (by omega)
  have hrdi : reg st1.data .rdi = g 23 + BitVec.ofNat 64 1664 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdi]
    show env.base 8 + BitVec.ofInt 64 1664 = _
    rw [Env.base_eq h8]; rfl
  have hrsp : rspOf st1.data = g 23 - BitVec.ofNat 64 8 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ rsp, alias_ret (k := k) (c := x1c) rfl hP.ret st.data,
      Env.base_eq h9, hP.ret, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hw : writesWithin wX1.S0 dirtyC = true := by
    have hok := x1_x2.1
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.2
  have hM1 : Mem S inputs dst i m0 st1.data := mem_dirtyC hpre hS rfl hA hP.toBase hm nil_W hw
  -- the copy's words at the call
  have hb' : ∀ q < 62, ∀ t < 8, st1.data.dmem.get? (g 23 + BitVec.ofNat 64 1664 + BitVec.ofNat 64 (8 * q + t)) =
      some (Sym.byteOf (msgGh g (Products.VMessage.msgG q)) t) := by
    intro q hq t ht
    rw [addr_add, hm.mem 8 (g 23) 8768 h8 _ (by omega)]
    unfold memByte
    rw [x1_free _ (by omega), ← Env.base_eq h8, show 1664 + (8 * q + t) = 1664 + 8 * q + t by omega]
    have hv : (cpV q).eval env = msgGh g (Products.VMessage.msgG q) := by
      by_cases h60 : q < 60
      · rw [show cpV q = .var (100 + q) from ite_eq_left_iff.mpr (fun h => absurd h60 h),
          show Products.VMessage.msgG q = 300 + q from ite_eq_left_iff.mpr (fun h => absurd h60 h)]
        show g (100 + q) = msgGh g (300 + q)
        simp only [msgGh, show 300 + q ≠ 24 by omega, show 300 + q ≠ 23 by omega, ite_false,
          show 300 + q - 200 = 100 + q by omega]
      · by_cases h61 : q = 60
        · subst h61
          exact h161
        · obtain rfl : q = 61 := by omega
          exact h160
    refine (hA.m.known _ (cpV_x1 q hq) t ht).trans ?_
    rw [hv]
  obtain ⟨hMA, hE⟩ := Products.VMessage.msg_words hb' (msgGh_acc hx.1)
    (fun j hj => by
      simp only [msgGh, show 348 + j ≠ 24 by omega, show 348 + j ≠ 23 by omega, ite_false,
        show 348 + j - 200 = 148 + j by omega]
      exact hx.1.tot j hj) hx.1.blk (by rw [eo]; omega)
  have hk1 : ∀ a, inp a → st1.data.dmem.get? a = m0.dmem.get? a := fun a ha => byte_now hpre (by omega) hM1 ha
  have hlt : m.block < eq.hi.size := vmsgAt_block_le hpre (by
    rw [x0_end hP]; exact Nat.min_le_left _ _)
  refine Eventually.monoR (loc_call hpre hS (Sm := Sf) (l := flushLabel) (Pc := FlushPre Sf eq m)
    (Qc := FlushPost Sf eq m) (hF eq m) hSf (A := x1c) (B := x2c) rfl rfl
    hA hP.toBase hm hpc (fun q hq => flushW_sub rfl hq) (o := 1664) (n := 480) (N := 480) (by decide) le_rfl hrdi hrsp ?_ ?_ (σ := []) (res := [])
    (resM := resT) (p := 11) (P' := Px2 S inputs r eq dst i m0) nil_W x1_x2.1 x1_x2.2 ?_)
    fun st2 h => ⟨_, h⟩
  · intro hstk _ _ _ _ _
    obtain ⟨hl1, hl2, -⟩ := id hP.loc
    have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    obtain ⟨hnwE, hapE⟩ := splitEq_apart hpre (by omega) (a := g 23 + BitVec.ofNat 64 1664)
      (by rw [eo]; omega) (by rw [eo]; omega)
    obtain ⟨htab, haptab⟩ := TaskPre.flush_tables hpre.1 outs_pos (Sf := Sf) hM1 hk0
      (by rw [hrsp, l8]; omega) (by rw [hrsp, l8]; omega) (a := g 23 + BitVec.ofNat 64 1664)
      (by rw [eo]; omega) (by rw [eo]; omega)
    refine ⟨hstk, by rw [hrdi]; exact hMA, by rw [hrdi, eo]; omega, hlt,
      ⟨envW m0 1, ?_, (splitEq_now hpre hk1).1, hnwE, by rw [hrdi]; exact hapE, ?_⟩, ⟨?_, ?_⟩, htab,
      by rw [hrdi]; exact haptab⟩
    · rw [hrdi]
      have := hE
      simp only [msgGh, show (23 : Nat) ≠ 24 by decide, ite_false, ite_true] at this
      rwa [hP.eqh] at this
    · rintro p ⟨q, hq, hin⟩ hin2
      have hinp := (splitEq_now hpre hk1).2 q p hq hin
      apply (inp_off hpre (by omega) hinp).1
      rw [scratchRet_iff hpre]
      rw [hrdi, inRange_iff (by rw [eo]; omega), eo] at hin2
      omega
    · unfold NoWrap; rw [hrdi, eo]; omega
    · unfold Apart
      rw [hrdi, hrsp, eo, toNat_sub_ofNat (by rw [l8]; omega), l8]
      omega
  · rintro m' ⟨-, hso, hsv, hdf⟩
    exact ⟨hso, hsv.2, hsv.1, by rw [hdf]; exact hm.df.trans hP.df⟩
  · intro st2 hq hM2 hdf2 hout
    obtain ⟨hMA2, -, -, -⟩ := hq
    rw [hrdi] at hMA2
    let G := gC [] [] resT env st2.data
    have low : ∀ j, (j < 148 ∨ 160 ≤ j) → G j = g j := fun j hj => Products.VMessage.gC_low (resT_none hj) rfl
    have hPl : Pl S inputs dst i m0 G st2.data :=
      hP.toPl.keep hM2 hdf2 (fun j hj _ _ _ => low j (by omega)) (low 99 (by omega))
    have h31 : G 31 = g 31 := low 31 (by omega)
    have hk2 : ∀ a, ¬Stk m0 S a → st2.data.dmem.get? a = st.data.dmem.get? a :=
      stk_call hpre hS rfl hA hP.toBase hm hw (o := 1664) (n := 480) (by decide) hout
    refine ⟨fresh2_none (by decide), fun q hq => ?_, ?_, ⟨hPl, by
        show (G 31).toNat = (G 32).toNat; rw [h31, low 32 (by omega)]; exact hP.done⟩,
      by show VDone inputs r dst i (G 31).toNat st2.data.dmem
         rw [h31]; exact hx.2.keepOut hpre fun a hs _ => hk2 a hs,
      fun j hj => ?_⟩
    · simp only [x2c, x2, mkX, List.mem_singleton] at hq
      subst hq
      exact alias_ret (c := x2c) rfl hPl.ret st2.data
    · intro q hq
      simp only [x2c, x2, List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact alignB_ok hpre (c := x2c) rfl hPl.loc ((low 21 (by omega)).trans h21) st2.data q hq
      · show (G 36).toNat < 7
        rw [hPl.t3, hPl.t, toNat_of (by have := (task_facts hpre).2.2.2.2.2.2.1; omega)]
        have := (task_facts hpre).2.2.2.2.2.2.1
        omega
    · show gC [] [] resT env st2.data (148 + j) = _
      rw [Products.VMessage.gC_res (resT_find j hj), Env.base_eq h8,
        show 2048 + 8 * j = 384 + (24 * (j / 3) + 8 * (j % 3)) + 1664 by omega,
        show gC [] [] resT env st2.data 31 = g 31 from low 31 (by omega)]
      have := Products.VMessage.word_of_esAt hMA2.2.1 (e := j / 3) (c := j % 3) (by simp; omega) (by omega)
      rw [show g 23 + BitVec.ofNat 64 (384 + (24 * (j / 3) + 8 * (j % 3)) + 1664) =
          off (g 23 + BitVec.ofNat 64 1664) 384 + BitVec.ofNat 64 (24 * (j / 3) + 8 * (j % 3)) by
        rw [show 384 + (24 * (j / 3) + 8 * (j % 3)) + 1664 = 1664 + 384 + (24 * (j / 3) + 8 * (j % 3)) by omega]
        simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add], this, List.getElem_ofFn]

/-- **The store and the return**: the total at the result's tree, the contract's return. -/
theorem x2_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) x2c (Px2 S inputs r eq dst i m0) g st) :
    Eventually C.tr (VFin S inputs r eq dst i m0) st := by
  obtain ⟨hP, hD, hT⟩ := hA.p
  let env := x2c.envAt k g st.data
  have ht3 := (task_facts hpre).2.2.2.2.2.2.1
  have hres := res_facts hpre
  have b1 : env.regions[1]? = some (reg m0 .rdi, 288) := by
    have e : env.regions[1]? = some (g Reg64.rdi.idx, 288) := rfl
    rw [e, hA.fixed.regs]
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wX2 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc x2_exit
  have hww : writesWithin wX2.S0 (dirtyB ++ [(1, 0, 288)]) = true := by
    have hok := x2_exit
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have hW : ∀ a, InLim env (dirtyB ++ [(1, 0, 288)]) a → W S inputs dst i m0 a := by
    rintro a ⟨q, hq, b, sz, hb, ha1, ha2⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact W_dirty hpre hS (c := x2c) rfl hA.fixed hP.loc ⟨q, hq, b, sz, hb, ha1, ha2⟩
    · simp only [List.mem_singleton] at hq
      subst hq
      rw [b1] at hb
      cases hb
      dsimp only at ha1 ha2
      exact .inr ⟨_, List.mem_cons_self .., (inRange_iff hres.1).mpr ⟨by omega, by omega⟩⟩
  have hM' : Mem S inputs dst i m0 st'.data := mem_leaf hP.mem rfl hm hA.wf hww hW
  have hk : ∀ a, ¬Stk m0 S a → ¬InRange (reg m0 .rdi) 288 a → st'.data.dmem.get? a = st.data.dmem.get? a := by
    intro a hs hr
    refine (hm.sameOutside_within hA.wf hww) a fun ⟨q, hq, b, sz, hb, ha1, ha2⟩ => ?_
    rcases List.mem_append.mp hq with hq | hq
    · exact hs (stk_dirty hpre hS rfl hA.fixed hP.loc ⟨q, hq, b, sz, hb, ha1, ha2⟩)
    · simp only [List.mem_singleton] at hq
      subst hq
      rw [b1] at hb
      cases hb
      dsimp only at ha1 ha2
      exact hr ((inRange_iff hres.1).mpr ⟨by omega, by omega⟩)
  have hend := x0_end hP
  -- the result's bytes
  have h36 : env.vars 36 = BitVec.ofNat 64 (3 * (task inputs i).1) := by
    show g 36 = _
    rw [hP.t3, hP.t]
  have hzero : ∀ w < 36, env.load 1 (8 * w) 8 = 0#64 := by
    intro w hw
    have hb : ∀ t < 8, st.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 t) =
        some (Sym.byteOf 0#64 t) := fun t ht => by
      have := hA.m.known _ (zeroW_x2 w hw) t ht
      rw [Env.base_eq b1] at this
      rw [addr_add]
      exact this
    rw [ProverAsm.Bus.X64.FoldWindow.load_word (fun t ht => by
        show (st.data.dmem.get? (env.base 1 + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 t)).isSome
        rw [Env.base_eq b1, hb t ht]; rfl), Env.base_eq b1]
    exact ProverAsm.Commit.X64.word_of_bytes hb
  let xs := (List.finRange 3).flatMap fun t => List.ofFn (vfoldValue inputs r eq i t)
  have hlen : xs.length = 12 := rfl
  have hxs : ∀ e (he : e < 12), xs[e]'(by rw [hlen]; exact he) =
      vfoldValue inputs r eq i ⟨e / 4, by omega⟩ ⟨e % 4, by omega⟩ := by
    intro e he
    interval_cases e <;> rfl
  refine .done _ ⟨h1, h2, hm.df.trans hP.df, h3, hM'.mono fun a h => h.elim .inr .inl,
    ⟨by show NoWrap _ (24 * xs.length); rw [hlen]; exact hres.1, fun i' hi => ?_⟩,
    fun j hj => (hD.keepOut hpre hk) j hj (by rw [hend]; exact vfoldGroups_lt hj)⟩
  change i' < (xs.flatMap E.toBytes).length at hi
  rw [flatMap_length_uniform _ ProverAsm.Bus.X64.ProductsInto.E.toBytes_length, hlen] at hi
  have hst := x2_stores _ ht3 (i' / 8) (by omega) (i' % 8) (by omega)
  rw [show 8 * (i' / 8) + i' % 8 = i' by omega] at hst
  obtain ⟨⟨v, b'⟩, hv, he⟩ := Option.map_eq_some_iff.mp hst
  simp only [Prod.mk.injEq] at he
  obtain ⟨hfix, rfl⟩ := he
  rw [hm.mem 1 _ 288 b1 i' (by omega)]
  unfold memByte
  rw [hv]
  dsimp only
  rw [← fix36_eval h36 v, hfix]
  have hi' : i' = 24 * (i' / 24) + (8 * (i' % 24 / 8) + i' % 8) := by omega
  have key := inBytes_getElem? xs (e := i' / 24) (k := i' % 24 / 8) (t := i' % 8) (by rw [hlen]; omega)
    (by omega) (by omega)
  rw [← hi', List.getElem?_eq_getElem (by rw [flatMap_length_uniform _ ProverAsm.Bus.X64.ProductsInto.E.toBytes_length, hlen]; omega),
    Option.some.injEq] at key
  rw [key]
  rw [hxs _ (by omega), vfoldValue_eq ht3]
  unfold resV
  by_cases hin : 12 * (task inputs i).1 ≤ i' / 8 ∧ i' / 8 < 12 * (task inputs i).1 + 12
  · have hu : (⟨i' / 24 / 4, by omega⟩ : Fin 3) = ⟨(task inputs i).1, ht3⟩ := Fin.ext (by dsimp only; omega)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hin), ite_eq_left_of_eq_true _ _ (eq_true hu)]
    show some (Sym.byteOf (g (148 + (i' / 8 - 12 * (task inputs i).1))) (i' % 8)) = _
    rw [hT _ (by omega), lwk_eq (by omega), hend]
    have e1 : (i' / 8 - 12 * (task inputs i).1) % 3 = i' % 24 / 8 := by omega
    have e2 : (i' / 8 - 12 * (task inputs i).1) / 3 = i' / 24 % 4 := by omega
    simp only [e1, e2]
    rfl
  · have hu : (⟨i' / 24 / 4, by omega⟩ : Fin 3) ≠ ⟨(task inputs i).1, ht3⟩ := fun h => hin (by
      have := congrArg Fin.val h; dsimp only at this; omega)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hin), ite_eq_right_of_eq_false _ _ (eq_false hu)]
    show some (Sym.byteOf (env.load 1 (8 * (i' / 8)) 8) (i' % 8)) = _
    rw [hzero _ (by omega), Pi.zero_apply, ← lwk_eq (by omega), ProverAsm.Bus.X64.Products.Closure.lwk_zero]

end

end

end ProverAsm.Bus.X64.VFold
