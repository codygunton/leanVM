module

public import ProverAsm.Bus.X64.VFold.Local
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.VFold.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-!
# `vertical::fold`'s task: from the realignment to the task's entry

The walk from `f` (`f_step`): the stack probes, then `panic_bounds_check` when the task is past the
tasks' end (not reached: the entry's task is below the tasks' count), else to `ft` with the task's entry `(t, first)` a new read-only region (17) at
`16 i` into the tasks' buffer, `t < 3`.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

sym_walk wF := run code jumpTargets cuts f.i f.S

/-- The edge to `ft`: the task's entry (ghost 26), the tasks' buffer (ghost 33). -/
def σT : List (Nat × Sym) :=
  [(26, .bin .add .W64 (.load 10 8 8) (.bin .shl .W64 (.var 3) (.lit 4))), (33, .load 10 8 8)]

/-- The tasks' buffer. -/
def tbuf (m0 : MachineData) : BitVec 64 := word m0.dmem (off (envW m0 0) 8)

/-- Task `i`: its tree and its first group. -/
abbrev task (inputs : Fin 3 → Vertical.Input) (i : Nat) : Nat × Nat := (vfoldTasks (vNOut inputs)).getD i (0, 0)

/-- At `ft`: as at `f`, the tasks' buffer (ghost 33) and the task's entry in it (ghost 26). -/
structure Pft [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Penv S inputs dst i m0 g d where
  buf : g 33 = tbuf m0
  ent : g 26 = off (tbuf m0) (16 * i)

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- Where `f`'s walk goes. -/
def FOut (k S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64) (i : Nat)
    (m0 : MachineData) (st : MachineState) : Prop :=
  ∃ g, At2 k m0 48 (Out S m0) (Hv inputs dst i m0) ft (Pft S inputs dst i m0) g st

/-- **The tasks' buffer and task `i`'s entry**: the buffer's address a `usize` of the tasks' `Vec`;
the entry not wrapping, data memory, within the bytes the task reads, its tree below 3. -/
theorem task_facts (hpre : VFoldPre rt S inputs r eq dst i inp m0) :
    UsizeAt m0.dmem (off (envW m0 0) 8) (tbuf m0).toNat ∧ Within inp (off (envW m0 0) 8) 8 ∧
      NoWrap (off (tbuf m0) (16 * i)) 16 ∧ Within inp (off (tbuf m0) (16 * i)) 16 ∧
      Mapped m0.dmem (off (tbuf m0) (16 * i)) 16 ∧
      UsizeAt m0.dmem (off (tbuf m0) (16 * i)) (task inputs i).1 ∧ (task inputs i).1 < 3 ∧
      16 * i < 2 ^ 64 := by
  obtain ⟨tv, e, n, o, i', x, q, tp, h0, -, -, -, -, -, -, hvec, -, -, ntp, -, -, -, -, -, -, -, wtv, wtp,
    -, -, -, -, -, ht, -⟩ := env_m0 hpre
  have hi := (pre_parts hpre).2.2.2.2.2.2.2.2.2.2.1
  have e0 : envW m0 0 = tv := by
    rw [envW, show off (reg m0 .rsi) (8 * 0) = reg m0 .rsi by simp [off], word_of_usizeAt h0,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨cap, -, hp, -⟩ := hvec
  have eb : tbuf m0 = tp := by
    rw [tbuf, e0, word_of_usizeAt hp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨u1, u2⟩ := ht i hi
  have hti : task inputs i = (vfoldTasks (vNOut inputs))[i] := by
    rw [task, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have h3 : (task inputs i).1 < 3 := by
    rw [hti]; exact (vfoldTasks_mem.mp (List.getElem_mem hi)).1
  unfold NoWrap at ntp
  have hoff : (off tp (16 * i)).toNat = tp.toNat + 16 * i := toNat_add_ofNat _ _ (by omega)
  refine ⟨by rw [e0, eb]; exact hp, by rw [e0]; exact within_sub wtv (by omega),
    by rw [eb]; unfold NoWrap; rw [hoff]; omega, by rw [eb]; exact within_sub wtp (by omega), ?_,
    by rw [eb, hti]; exact u1, h3, by omega⟩
  rw [eb]
  intro j hj
  rcases Nat.lt_or_ge j 8 with h8 | h8
  · exact UsizeAt.mapped u1 j h8
  · have := UsizeAt.mapped u2 (j - 8) (by omega)
    rw [off, addr_add] at this
    rw [off, addr_add, show 16 * i + j = 16 * i + 8 + (j - 8) by omega]
    exact this

omit [Host] in
/-- `i << 4`. -/
theorem shl4 {i : Nat} (h : 16 * i < 2 ^ 64) : BitVec.ofNat 64 i <<< 4 = BitVec.ofNat 64 (16 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt h,
    show i * 2 ^ 4 = 16 * i by ring, Nat.mod_eq_of_lt h]

/-- **After the realignment.** -/
theorem f_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) f (Penv S inputs dst i m0) g st) :
    Eventually C.tr (FOut k S inputs dst i m0) st := by
  have hB := hA.p
  have h21 := g21_of hA rfl rfl
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.toBase) (cuts := cuts) (jt := jumpTargets) wF ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- `panic_bounds_check`: the task below the tasks' count, so not reached
    have c := hc.1
    change (!(CmpOp.apply .ult .W64 (g 3) ((f.envAt k g st.data).load 10 16 8))) = true at c
    obtain ⟨tv, e, n, o, i', x, q, tp, h0, -, -, -, -, -, -, hvec, -, -, -, -, -, -, -, -, -, -, wtv, -,
      -, -, -, -, -, -, -⟩ := env_m0 hpre
    obtain ⟨-, -, -, hlen, -⟩ := hvec
    have hi := (pre_parts hpre).2.2.2.2.2.2.2.2.2.2.1
    have e0 : envW m0 0 = tv := by
      rw [envW, show off (reg m0 .rsi) (8 * 0) = reg m0 .rsi by simp [off], word_of_usizeAt h0,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hb10 : (f.envAt k g st.data).base 10 = tv :=
      ((Env.base_eq (show (f.envAt k g st.data).regions[10]? = some (g 25, 24) from rfl)).trans
        (hB.env 0 (by decide))).trans e0
    have L : (f.envAt k g st.data).load 10 16 8 = BitVec.ofNat 64 (vfoldTasks (vNOut inputs)).length :=
      load_usize (by rw [hb10]; exact usize_now hpre (by omega) hB.mem hlen (within_sub wtv (by omega)))
    have g3 : g 3 = BitVec.ofNat 64 i := by
      rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs, ← (pre_parts hpre).2.2.2.2.2.2.2.2.2.1,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have h16 := (task_facts hpre).2.2.2.2.2.2.2
    have hlt : (vfoldTasks (vNOut inputs)).length < 2 ^ 64 := hlen.1
    rw [g3, L, ProverAsm.Bus.X64.ProductsInto.bult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt hlt] at c
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c
    exact absurd hi c
  · -- the task's entry
    let env := f.envAt k g st.data
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hM' : Mem S inputs dst i m0 st'.data := mem_dirty hpre hS rfl hA hB.toBase hm (by decide +kernel)
    obtain ⟨hub, hwb, hnw, hwe, hmap, hu1, ht3, h16⟩ := task_facts hpre
    have hb10 : env.base 10 = envW m0 0 :=
      (Env.base_eq (show env.regions[10]? = some (g 25, 24) from rfl)).trans (hB.env 0 (by decide))
    have g33 : gOf σT env 33 = tbuf m0 := by
      show env.load 10 8 8 = _
      rw [load_usize (by rw [hb10]; exact usize_now hpre (by omega) hB.mem hub hwb), BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    have g3 : g 3 = BitVec.ofNat 64 i := by
      rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs, ← (pre_parts hpre).2.2.2.2.2.2.2.2.2.1,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have g26 : gOf σT env 26 = off (tbuf m0) (16 * i) := by
      show BinOp.apply .add .W64 (env.load 10 8 8) (BinOp.apply .shl .W64 (g 3) (BitVec.ofNat 64 4)) = _
      rw [ProverAsm.Bus.X64.ProductsInto.badd, ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide), g3,
        show env.load 10 8 8 = tbuf m0 from g33, shl4 h16]
    have hB' : Penv S inputs dst i m0 (gOf σT env) st'.data :=
      ⟨⟨hM', (hm.df).trans hB.df, hB.loc, hB.ret⟩, fun j hj =>
        (show gOf σT env (envG j) = g (envG j) by interval_cases j <;> rfl).trans (hB.env j hj)⟩
    have hsf := stack_facts hpre
    have h48 := rsp_sub_toNat hpre (n := 48) (by omega)
    obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hB.loc
    have l8 : (g 23 - BitVec.ofNat 64 8).toNat = (g 23).toNat - 8 := toNat_sub_ofNat (by omega)
    have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hA.fixed.base_eq
    have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
    obtain ⟨hst, hout, hno⟩ := within_off hpre (by omega) hwe hnw (by decide)
    have e17 : (ft.regions (gOf σT env))[17]? = some (gOf σT env 26, 16) := rfl
    refine .done _ ⟨_, hA.next (B := ft) hm hpc (σ := σT) (p := 17) (lim := dirtyB)
      (by decide +kernel) ?_ ?_ ?_
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨hB', g33, g26⟩⟩
    · -- the task's entry is new
      intro r hr b n hb
      have h18 : r < 18 := by
        have := (List.getElem?_eq_some_iff.mp hb).1
        simpa [Cut.regions, ft, baseRs, envRs] using this
      obtain rfl : r = 17 := by omega
      rw [e17, Option.some.injEq, Prod.mk.injEq, g26] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine ⟨fun j hj => hk _ (hmap j hj), hnw, fun r2 b2 n2 hne hb2 hro2 => ?_, fun _ => hno,
        fun h => absurd h (by decide)⟩
      have h18' : r2 < 18 := by
        have := (List.getElem?_eq_some_iff.mp hb2).1
        simpa [Cut.regions, ft, baseRs, envRs] using this
      have key : ∀ x < 18, x ∉ ft.ro → x = 0 ∨ x = 1 ∨ x = 8 ∨ x = 9 := by decide
      rcases key r2 h18' (hro2.resolve_left (by decide)) with rfl | rfl | rfl | rfl
      · rw [show (ft.regions (gOf σT env))[0]? = some (g 17, 56) from rfl, Option.some.injEq,
          Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        exact apart_on_stack hpre hst (by rw [h17, h48]; omega) (by rw [h17, h48]; omega) |>.symm
      · rw [show (ft.regions (gOf σT env))[1]? = some (g 5, 288) from rfl, Option.some.injEq,
          Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        rw [h5]
        exact hout _ (List.mem_cons_self ..) (res_facts hpre).1 (show 0 < 288 by decide)
      · rw [show (ft.regions (gOf σT env))[8]? = some (g 23, 8768) from rfl, Option.some.injEq,
          Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        exact apart_on_stack hpre hst (by omega) (by omega) |>.symm
      · rw [show (ft.regions (gOf σT env))[9]? = some (g 24, 8) from rfl, Option.some.injEq,
          Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        rw [hB.ret]
        exact apart_on_stack hpre hst (by rw [l8]; omega) (by rw [l8]; omega) |>.symm
    · -- the aliases
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact alias_ret rfl hB'.ret _
      rcases List.mem_append.mp hq with hq | hq
      · exact envAl_ok hpre (by omega) (c := ft) rfl hB' (hA.fixed.regs .rsi) q hq
      · rw [List.mem_singleton] at hq
        subst hq
        show BinOp.apply .add .W64 (gOf σT env 33) (BinOp.apply .shl .W64 (g 3) (BitVec.ofNat 64 4)) =
          (ft.envAt k (gOf σT env) st'.data).base 17 + BitVec.ofInt 64 0
        rw [Env.base_eq e17, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rfl
    · -- the bounds: the local area's and the table's alignment, the tree below 3
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact alignB_ok hpre (c := ft) (g := gOf σT env) rfl hB.loc h21 _ q hq
      · rw [List.mem_singleton] at hq
        subst hq
        show ((ft.envAt k (gOf σT env) st'.data).load 17 0 8).toNat < 3
        have hu : UsizeAt st'.data.dmem ((ft.envAt k (gOf σT env) st'.data).base 17 + BitVec.ofNat 64 0)
            (task inputs i).1 := by
          rw [Env.base_eq e17, g26, BitVec.add_zero]
          exact usize_now hpre (by omega) hM' hu1 fun j hj => hwe j (by omega)
        rw [load_usize hu, BitVec.toNat_ofNat]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ht3

end

end

end ProverAsm.Bus.X64.VFold
