module

public import ProverAsm.Bus.X64.VFold.Loop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.VFold.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4
public import ProverAsm.Bus.X64.VFold.Ft

/-!
# `vertical::fold`'s task: from the task's entry to the loop

The walk from `ft` (`ft_step`): `panic_bounds_check` when the tree is past the three; the
exit when the task has no group (`x0`); else the loop's head `h` at the task's first group, with the
`SplitEq`'s header, the challenge, the outputs' addresses, the tree's runs and its input as new
read-only regions (10 to 14), the message zero.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

sym_walk wFt := run code jumpTargets cuts ft.i ft.S

/-- The task's tree and first group, at `ft`. -/
def t17 : Sym := .load 17 0 8
def f17 : Sym := .load 17 8 8

/-- The task's end: `min (n_out t) (first + 32)`. -/
def endS : Sym :=
  .ite (.cmp .ult .W64 (.loadx 12 0 (.bin .mul .W64 t17 (.lit 8)) 8) (.bin .add .W64 f17 (.lit 32)))
    (.loadx 12 0 (.bin .mul .W64 t17 (.lit 8)) 8) (.bin .add .W64 f17 (.lit 32))

/-- The message's block: `first >> (lo_bits - 3)`. -/
def blkS : Sym :=
  .bin .shr .W64 f17 (.bin .merge .W8 (.un (.zext .W8) .W32 (.load 11 72 1))
    (.bin .add .W8 (.lit 61) (.un (.zext .W8) .W32 (.load 11 72 1))))

/-- `3 t`. -/
def t3S : Sym := .bin .add .W64 t17 (.bin .mul .W64 t17 (.lit 2))

/-- `3072 first`. -/
def g3k : Sym :=
  .bin .add .W64 (.bin .shl .W64 f17 (.lit 10)) (.bin .mul .W64 (.bin .shl .W64 f17 (.lit 10)) (.lit 2))

/-- The message zero. -/
def msg0 : List (Nat × Sym) := (List.range 60).map fun j => (100 + j, .lit 0)

/-- The edge to `h`. -/
def σH : List (Nat × Sym) :=
  [(25, .load 2 8 8), (26, .load 2 40 8), (27, .load 2 48 8),
   (28, .bin .add .W64 (.load 2 24 8) (.bin .mul .W64 t3S (.lit 8))),
   (29, .bin .add .W64 (.load 2 32 8)
     (.bin .shl .W64 (.bin .add .W64 t17 (.bin .mul .W64 t17 (.lit 4))) (.lit 3))),
   (30, t17), (31, f17), (32, endS), (33, blkS), (34, .bin .add .W64 (.lit 1360) g3k),
   (35, .bin .add .W64 g3k (.lit 2896)), (36, t3S), (99, .load 5 0 8)] ++ msg0

/-- What the loop keeps, whatever the group: `Base`; the tree `t` (ghost 30), the task's end (32,
`min (n_out t) (first + 32)`), `3 t` (36), `1` (99); the regions 10 to 14 the `SplitEq`'s header,
the challenge, the outputs' addresses, tree `t`'s runs and its input. -/
structure Pl [Host] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Base S inputs dst i m0 g d where
  t : (g 30).toNat = (task inputs i).1
  en : (g 32).toNat = min (vNOut inputs (task inputs i).1) ((task inputs i).2 + 32)
  t3 : g 36 = BitVec.ofNat 64 (3 * (g 30).toNat)
  one : g 99 = 1#64
  eqh : g 25 = envW m0 1
  chal : g 26 = envW m0 5
  outs : g 27 = envW m0 6
  runs : g 28 = off (envW m0 3) (24 * (g 30).toNat)
  inpt : g 29 = off (envW m0 4) (40 * (g 30).toNat)

/-- At the loop's head: `Pl`; the group `g` (ghost 31) from the task's first, below the end;
`3072 g + 1360` (34), `3072 g + 2896` (35). -/
structure Ph [Host] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Pl S inputs dst i m0 g d where
  first : (task inputs i).2 ≤ (g 31).toNat
  lt : (g 31).toNat < (g 32).toNat
  r34 : g 34 = BitVec.ofNat 64 (3072 * (g 31).toNat + 1360)
  r35 : g 35 = BitVec.ofNat 64 (3072 * (g 31).toNat + 2896)

/-! ## Arithmetic -/

theorem bmul (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp [BinOp.apply, low, ext]

theorem t3_eq {t : Nat} (ht : t < 3) :
    BitVec.ofNat 64 t + BitVec.ofNat 64 t * BitVec.ofNat 64 2 = BitVec.ofNat 64 (3 * t) := by
  interval_cases t <;> decide

theorem t24_eq {t : Nat} (ht : t < 3) :
    (BitVec.ofNat 64 t + BitVec.ofNat 64 t * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = BitVec.ofNat 64 (24 * t) := by
  interval_cases t <;> decide

theorem t40_eq {t : Nat} (ht : t < 3) :
    (BitVec.ofNat 64 t + BitVec.ofNat 64 t * BitVec.ofNat 64 4) <<< 3 = BitVec.ofNat 64 (40 * t) := by
  interval_cases t <;> decide

theorem t8_eq {t : Nat} (ht : t < 3) : (BitVec.ofNat 64 t * BitVec.ofNat 64 8).toNat = 8 * t := by
  interval_cases t <;> decide

theorem shl10 (n : Nat) : BitVec.ofNat 64 n <<< 10 = BitVec.ofNat 64 (n * 1024) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem g3k_eq (n c : Nat) :
    BitVec.ofNat 64 n <<< 10 + BitVec.ofNat 64 n <<< 10 * BitVec.ofNat 64 2 + BitVec.ofNat 64 c =
      BitVec.ofNat 64 (3072 * n + c) := by
  rw [shl10, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 1
  ring


theorem g34_eq (n : Nat) :
    BitVec.ofNat 64 1360 + (BitVec.ofNat 64 n <<< 10 + BitVec.ofNat 64 n <<< 10 * BitVec.ofNat 64 2) =
      BitVec.ofNat 64 (3072 * n + 1360) := by
  rw [BitVec.add_comm, g3k_eq]

theorem end_eval {N f : Nat} (hN : N < 2 ^ 58) (hf : f < 2 ^ 58) :
    (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 N) (BinOp.apply .add .W64 (BitVec.ofNat 64 f) (BitVec.ofNat 64 32)) = true
      then BitVec.ofNat 64 N else BinOp.apply .add .W64 (BitVec.ofNat 64 f) (BitVec.ofNat 64 32)) =
      BitVec.ofNat 64 (min N (f + 32)) := by
  rw [ProverAsm.Bus.X64.ProductsInto.badd, ← BitVec.ofNat_add, ProverAsm.Bus.X64.ProductsInto.bult,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show N < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show f + 32 < 2 ^ 64 by omega)]
  by_cases h : N < f + 32
  · simp only [decide_eq_true h, ↓reduceIte]
    rw [Nat.min_eq_left (by omega)]
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.min_eq_right (by omega)]

theorem toNat_small {n : Nat} (h : n < 2 ^ 58) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-! ## The environment's facts -/

/-- A tree's output groups fit far below `2 ^ 64`. -/
theorem nOut_lt (hpre : VFoldPre rt S inputs r eq dst i inp m0) (t : Fin 3) :
    Vertical.nOutOf inputs t < 2 ^ 58 := by
  obtain ⟨tv, e, n, o, i', x, q, tp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, ht⟩ := env_m0 hpre
  obtain ⟨-, hm, -⟩ := (ht t).2.2.1
  unfold Vertical.nOutOf Vertical.Input.len
  cases hd : (inputs t).data with
  | rows v =>
    simp only [hd] at hm
    obtain ⟨-, p, -, -, ⟨hnw, -⟩, -⟩ := hm
    unfold NoWrap at hnw
    simp only [Array.length_toList] at hnw
    simp only
    omega
  | groups gs =>
    simp only [hd] at hm
    obtain ⟨-, p, -, -, hnw, -⟩ := hm
    unfold NoWrap at hnw
    simp only
    omega

/-- `vNOut` below `2 ^ 58`. -/
theorem vNOut_lt (hpre : VFoldPre rt S inputs r eq dst i inp m0) (t : Nat) : vNOut inputs t < 2 ^ 58 := by
  unfold vNOut
  split
  · exact nOut_lt hpre _
  · omega

/-- The output counts: tree `t`'s a `usize` at `8 t`. -/
theorem nout_usize (hpre : VFoldPre rt S inputs r eq dst i inp m0) (t : Fin 3) :
    UsizeAt m0.dmem (off (envW m0 2) (8 * t.val)) (Vertical.nOutOf inputs t) := by
  obtain ⟨tv, e, n, o, i', x, q, tp, -, -, h2, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, ht⟩ := env_m0 hpre
  rw [envW, word_of_usizeAt h2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact (ht t).1

/-- Task `i`'s first group: a `usize` 8 bytes into its entry. -/
theorem task_first (hpre : VFoldPre rt S inputs r eq dst i inp m0) :
    UsizeAt m0.dmem (off (off (tbuf m0) (16 * i)) 8) (task inputs i).2 ∧
      (task inputs i).2 < vNOut inputs (task inputs i).1 := by
  obtain ⟨tv, e, n, o, i', x, q, tp, h0, -, -, -, -, -, -, hvec, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht, -⟩ :=
    env_m0 hpre
  have hi := (pre_parts hpre).2.2.2.2.2.2.2.2.2.2.1
  have e0 : envW m0 0 = tv := by
    rw [envW, show off (reg m0 .rsi) (8 * 0) = reg m0 .rsi by simp [off], word_of_usizeAt h0,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨cap, -, hp, -⟩ := hvec
  have eb : tbuf m0 = tp := by
    rw [tbuf, e0, word_of_usizeAt hp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hti : task inputs i = (vfoldTasks (vNOut inputs))[i] := by
    rw [task, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  refine ⟨by rw [eb, off_off, hti]; exact (ht i hi).2, ?_⟩
  obtain ⟨-, kk, hk, he⟩ := vfoldTasks_mem.mp (show ((task inputs i).1, (task inputs i).2) ∈ _ by
    rw [hti]; exact List.getElem_mem hi)
  omega

/-- A constant's bytes, wherever `Mem` holds. -/
theorem const_now (hpre : VFoldPre rt S inputs r eq dst i inp m0) {d : MachineData}
    (hM : Mem S inputs dst i m0 d) {t : Label × List UInt8} (ht : t ∈ consts) {j : Nat}
    (hj : j < t.2.length) :
    d.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 j) =
      m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 j) := by
  obtain ⟨-, -, hnw, hap, hout, -⟩ := const_facts hpre ht
  have hsf := stack_facts hpre
  unfold NoWrap at hnw
  have hx : ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 j).toNat = (Kraken.label! t.1).toBitVec.toNat + j :=
    toNat_add_ofNat _ _ (by omega)
  refine hM _ fun hw => ?_
  rcases hw with hs | ⟨q, hq, hin⟩
  · unfold scratch at hs
    rw [inRange_iff (by rw [rsp_sub_toNat hpre le_rfl]; omega), rsp_sub_toNat hpre le_rfl, hx] at hs
    unfold Apart at hap
    rw [rsp_sub_toNat hpre le_rfl] at hap
    omega
  · obtain ⟨-, hqnw, -⟩ := (pre_parts hpre).2.2.2.2.2.2.1 q hq
    by_cases hq0 : q.2 = 0
    · unfold InRange at hin; omega
    have := hout q hq hqnw (by omega)
    unfold NoWrap at hqnw
    rw [inRange_iff hqnw, hx] at hin
    unfold Apart at this
    omega

/-- The `SplitEq` fits the task's tree: the shift below 64, the blocks of its groups below `hi`'s size. -/
theorem eq_fits (hpre : VFoldPre rt S inputs r eq dst i inp m0) :
    3 ≤ eq.loBits ∧ eq.loBits < 67 ∧
      (vNOut inputs (task inputs i).1 - 1) / 2 ^ (eq.loBits - 3) < eq.hi.size := by
  have ht := (task_facts hpre).2.2.2.2.2.2.1
  have hf := ((pre_parts hpre).2.2.2.2.2.2.2.2.2.2.2 ⟨_, ht⟩).2.1
  have e : vNOut inputs (task inputs i).1 = Vertical.nOutOf inputs ⟨_, ht⟩ := dite_eq_left ht
  rw [e]
  exact hf

/-- **A `w`-byte load of a `usize`** the task reads, below `2 ^ (8 w)`, wherever `Mem` holds. -/
theorem loadW_now (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 48 ≤ S) {env : Env} {d : MachineData}
    (hM : Mem S inputs dst i m0 d) (h0 : env.mem0 = d.dmem) {rg o n w : Nat} {a : BitVec 64}
    (hb : env.base rg = a) (hu : UsizeAt m0.dmem (off a o) n) (hw : Within inp (off a o) 8) (hw8 : w ≤ 8)
    (hn : n < 2 ^ (8 * w)) : env.load rg o w = BitVec.ofNat 64 n := by
  have hb' := ProverAsm.Bus.X64.bytes_of_usizeAt (usize_now hpre hS hM hu hw)
  have hbs : BytesAt env.mem0 (env.base rg + BitVec.ofNat 64 o)
      ((List.range w).map fun j => Sym.byteOf (BitVec.ofNat 64 n) (0 + j)) := fun j hj => by
    simp only [List.length_map, List.length_range] at hj
    rw [hb, h0]
    exact (hb' j (by omega)).trans (by simp)
  have en : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu.1]
  rw [Env.load_of_bytesAt (by simp) hbs, ofBytes_byteOf, BitVec.ofInt_natCast, en]
  congr 1
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  exact Nat.mod_eq_of_lt hn

/-- The `SplitEq`'s header at the environment's word 1, as the entry has it. -/
theorem eq8 (hpre : VFoldPre rt S inputs r eq dst i inp m0) : SplitEq8At inp m0.dmem (envW m0 1) eq := by
  obtain ⟨tv, e, n, o, i', x, q, tp, -, he, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, hsp, -, -⟩ := env_m0 hpre
  rw [show envW m0 1 = e by rw [envW, word_of_usizeAt he, BitVec.ofNat_toNat, BitVec.setWidth_eq]]
  exact hsp

omit [Host] in
/-- The shift count of the first group's block: `(61 + loBits) & 63`, `loBits - 3`. -/
theorem blk_sh : ∀ n < 67, 3 ≤ n →
    shiftCount .W64 (BinOp.apply .merge .W8 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n))
      (BinOp.apply .add .W8 (BitVec.ofNat 64 61) (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n)))) =
      shiftCount .W64 (BitVec.ofNat 64 (n - 3)) := by
  decide

omit [Host] in
/-- A right shift reads its count's low six bits. -/
theorem shr_cntV (x : BitVec 64) {y y' : BitVec 64} (h : shiftCount .W64 y = shiftCount .W64 y') :
    BinOp.apply .shr .W64 x y = BinOp.apply .shr .W64 x y' := by
  simp only [BinOp.apply, h]

omit [Host] in
theorem σH_msg : ∀ j < 60, σH.lookup (100 + j) = some (.lit 0) := by
  decide

/-- Where `ft`'s walk goes: the loop's head at the task's first group, the message `Message::new`:
its words zero, its block the first group's, the group (ghost 31) the first. -/
def FtOut (k S : Nat) (inputs : Fin 3 → Vertical.Input) (eq : SplitEq) (dst : Fin 3 → BitVec 64) (i : Nat)
    (m0 : MachineData) (st : MachineState) : Prop :=
  ∃ g, At2 k m0 48 (Out S m0) (Hv inputs dst i m0) h (Ph S inputs dst i m0) g st ∧
    (g 31).toNat = (task inputs i).2 ∧ (∀ j < 60, g (100 + j) = 0#64) ∧ (g 33).toNat = (task inputs i).2 / 2 ^ (eq.loBits - 3)

/-- **At the task's entry.** -/
theorem ft_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) ft (Pft S inputs dst i m0) g st) :
    Eventually C.tr (FtOut k S inputs eq dst i m0) st := by
  have hB := hA.p
  let env := ft.envAt k g st.data
  obtain ⟨hub, hwb, hnw, hwe, hmap, hu1, ht3, h16⟩ := task_facts hpre
  obtain ⟨hu2, hfN⟩ := task_first hpre
  have hb17 : env.base 17 = off (tbuf m0) (16 * i) :=
    (Env.base_eq (show env.regions[17]? = some (g 26, 16) from rfl)).trans hB.ent
  have hT : env.load 17 0 8 = BitVec.ofNat 64 (task inputs i).1 :=
    load_usize (by rw [hb17, BitVec.add_zero]; exact usize_now hpre (by omega) hB.mem hu1 fun j hj => hwe j (by omega))
  have hF : env.load 17 8 8 = BitVec.ofNat 64 (task inputs i).2 :=
    load_usize (show UsizeAt st.data.dmem (env.base 17 + BitVec.ofNat 64 8) _ by
      rw [hb17]; exact usize_now hpre (by omega) hB.mem hu2 (within_sub hwe (o := 8) (by omega)))
  have hb2 : env.base 2 = reg m0 .rsi :=
    (Env.base_eq (show env.regions[2]? = some (g 4, 56) from rfl)).trans (hA.fixed.regs .rsi)
  have hlw : ∀ j < 7, env.load 2 (8 * j) 8 = envW m0 j := fun j hj => load_envW hpre (by omega) hB.mem rfl hb2 hj
  have hN := vNOut_lt hpre (task inputs i).1
  have hNt : Vertical.nOutOf inputs ⟨_, ht3⟩ = vNOut inputs (task inputs i).1 := by
    simp only [vNOut, ht3, ↓reduceDIte]
  have hb12 : env.base 12 = envW m0 2 :=
    (Env.base_eq (show env.regions[12]? = some (g 28, 24) from rfl)).trans (hB.env 2 (by decide))
  have hn12 : env.load 12 (8 * (task inputs i).1) 8 = BitVec.ofNat 64 (vNOut inputs (task inputs i).1) := by
    obtain ⟨hnwN, -, hwN⟩ := env_objs hpre (j := 2) (by decide)
    rw [← hNt]
    exact load_usize (show UsizeAt st.data.dmem (env.base 12 + BitVec.ofNat 64 (8 * (task inputs i).1)) _ by
      rw [hb12]
      exact usize_now hpre (by omega) hB.mem (nout_usize hpre ⟨_, ht3⟩)
        (within_sub (n := 24) hwN (by omega)))
  have hE : endS.eval env = BitVec.ofNat 64 (min (vNOut inputs (task inputs i).1) ((task inputs i).2 + 32)) := by
    show (if CmpOp.apply .ult .W64 (env.load 12 (0 + (BinOp.apply .mul .W64 (env.load 17 0 8)
        (BitVec.ofNat 64 8)).toNat) 8) (BinOp.apply .add .W64 (env.load 17 8 8) (BitVec.ofNat 64 32)) = true
      then env.load 12 (0 + (BinOp.apply .mul .W64 (env.load 17 0 8) (BitVec.ofNat 64 8)).toNat) 8
      else BinOp.apply .add .W64 (env.load 17 8 8) (BitVec.ofNat 64 32)) = _
    rw [hT, hF, bmul, t8_eq ht3, Nat.zero_add, hn12]
    exact end_eval hN (by omega)
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.toBase) (cuts := cuts) (jt := jumpTargets) wFt ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the tree past the three: impossible
    have c := hc.1
    change (!(CmpOp.apply .ult .W64 (env.load 17 0 8) (BitVec.ofNat 64 2)) &&
      !(CmpOp.apply .eq .W64 (env.load 17 0 8) (BitVec.ofNat 64 2))) = true at c
    rw [hT] at c
    generalize (task inputs i).1 = t at c ht3
    interval_cases t <;> exact absurd c (by decide)
  · -- no group: impossible
    have c := hc.1
    change (!(CmpOp.apply .ult .W64 (env.load 17 8 8) (endS.eval env))) = true at c
    rw [hF, hE, ProverAsm.Bus.X64.ProductsInto.bult, toNat_small (by omega), toNat_small (by omega)] at c
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c
    omega
  · -- the loop's head at the task's first group
    have c := hc.1
    change (!(CmpOp.apply .ult .W64 (env.load 17 8 8) (endS.eval env))) = false at c
    rw [hF, hE, ProverAsm.Bus.X64.ProductsInto.bult, toNat_small (by omega), toNat_small (by omega)] at c
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hM' : Mem S inputs dst i m0 st'.data := mem_dirty hpre hS rfl hA hB.toBase hm (by decide +kernel)
    have h21 := g21_of hA rfl rfl
    let G := gOf σH env
    have G25 : G 25 = envW m0 1 := hlw 1 (by decide)
    have G26 : G 26 = envW m0 5 := hlw 5 (by decide)
    have G27 : G 27 = envW m0 6 := hlw 6 (by decide)
    have G28 : G 28 = off (envW m0 3) (24 * (task inputs i).1) := by
      show BinOp.apply .add .W64 (env.load 2 24 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (env.load 17 0 8) (BinOp.apply .mul .W64 (env.load 17 0 8) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [show env.load 2 24 8 = envW m0 3 from hlw 3 (by decide), hT]
      simp only [ProverAsm.Bus.X64.ProductsInto.badd, bmul]
      rw [t24_eq ht3]
    have G29 : G 29 = off (envW m0 4) (40 * (task inputs i).1) := by
      show BinOp.apply .add .W64 (env.load 2 32 8) (BinOp.apply .shl .W64 (BinOp.apply .add .W64
        (env.load 17 0 8) (BinOp.apply .mul .W64 (env.load 17 0 8) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 3)) = _
      rw [show env.load 2 32 8 = envW m0 4 from hlw 4 (by decide), hT]
      simp only [ProverAsm.Bus.X64.ProductsInto.badd, bmul]
      rw [ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide), t40_eq ht3]
    have G30 : G 30 = BitVec.ofNat 64 (task inputs i).1 := hT
    have G31 : G 31 = BitVec.ofNat 64 (task inputs i).2 := hF
    have G32 : G 32 = BitVec.ofNat 64 (min (vNOut inputs (task inputs i).1) ((task inputs i).2 + 32)) := hE
    have G34 : G 34 = BitVec.ofNat 64 (3072 * (task inputs i).2 + 1360) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 1360) (BinOp.apply .add .W64
        (BinOp.apply .shl .W64 (env.load 17 8 8) (BitVec.ofNat 64 10)) (BinOp.apply .mul .W64
          (BinOp.apply .shl .W64 (env.load 17 8 8) (BitVec.ofNat 64 10)) (BitVec.ofNat 64 2))) = _
      rw [hF, ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide)]
      simp only [ProverAsm.Bus.X64.ProductsInto.badd, bmul]
      rw [g34_eq]
    have G35 : G 35 = BitVec.ofNat 64 (3072 * (task inputs i).2 + 2896) := by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64
        (BinOp.apply .shl .W64 (env.load 17 8 8) (BitVec.ofNat 64 10)) (BinOp.apply .mul .W64
          (BinOp.apply .shl .W64 (env.load 17 8 8) (BitVec.ofNat 64 10)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 2896) = _
      rw [hF, ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide)]
      simp only [ProverAsm.Bus.X64.ProductsInto.badd, bmul]
      rw [g3k_eq]
    have G36 : G 36 = BitVec.ofNat 64 (3 * (task inputs i).1) := by
      show BinOp.apply .add .W64 (env.load 17 0 8) (BinOp.apply .mul .W64 (env.load 17 0 8) (BitVec.ofNat 64 2)) = _
      rw [hT]
      simp only [ProverAsm.Bus.X64.ProductsInto.badd, bmul]
      rw [t3_eq ht3]
    have G99 : G 99 = 1#64 := by
      show env.load 5 0 8 = _
      have hb5 : env.base 5 = (Kraken.label! ".LCPI400_0").toBitVec := hA.m.labels _ _ rfl
      have hc0 := const_facts hpre (t := (".LCPI400_0", wordsLE [1])) (by simp [consts])
      have hu : UsizeAt m0.dmem (Kraken.label! ".LCPI400_0").toBitVec 1 :=
        ⟨by decide, by simpa [wordsLE] using hc0.1⟩
      refine load_usize (show UsizeAt st.data.dmem (env.base 5 + BitVec.ofNat 64 0) 1 by
        rw [hb5, BitVec.add_zero]
        exact ProverAsm.Bus.X64.UsizeAt.of_eq hu fun j hj =>
          const_now hpre hB.mem (t := (".LCPI400_0", wordsLE [1])) (by simp [consts]) (lt_of_lt_of_eq hj (by decide)))
    have ht30 : (G 30).toNat = (task inputs i).1 := by rw [G30]; exact toNat_small (by omega)
    have ht31 : (G 31).toNat = (task inputs i).2 := by rw [G31]; exact toNat_small (by omega)
    have ht32 : (G 32).toNat = min (vNOut inputs (task inputs i).1) ((task inputs i).2 + 32) := by
      rw [G32]; exact toNat_small (by omega)
    -- the new regions' facts
    have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hA.fixed.base_eq
    have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
    have obj : ∀ j < 7, NoWrap (envW m0 j) envSz[j]! ∧ Mapped m0.dmem (envW m0 j) envSz[j]! ∧
        Within inp (envW m0 j) envSz[j]! := fun j hj => env_objs hpre hj
    refine .done _ ⟨_, (hA.next (B := h) hm hpc (σ := σH) (p := 10) (lim := dirtyB)
      (by decide +kernel) ?_ ?_ ?_
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨⟨hM', (hm.df).trans hB.df, hB.loc, hB.ret⟩, ht30, ht32,
        by show G 36 = _; rw [G36, ht30], G99, G25, G26, G27,
        by show G 28 = _; rw [G28, ht30], by show G 29 = _; rw [G29, ht30]⟩,
        by rw [ht31], by rw [ht31, ht32]; omega,
        by show G 34 = _; rw [G34, ht31], by show G 35 = _; rw [G35, ht31]⟩), ht31, fun j hj => ?_, ?_⟩
    · -- the new regions
      intro r hr b n hb
      have hr15 : r < 15 := by
        have := (List.getElem?_eq_some_iff.mp hb).1
        simpa [Cut.regions, h, mk, loopRs, baseRs] using this
      match r, hr15, hb with
      | 10, _, hb =>
        rw [show (h.regions G)[10]? = some (G 25, 80) from rfl, G25] at hb
        cases hb; exact fresh_ro (c := h) (G := G) hpre hS rfl rfl (by decide) hk hB.loc hB.ret h17 h5
          (rg := 10) le_rfl (by decide) (by decide) (obj 1 (by decide))
      | 11, _, hb =>
        rw [show (h.regions G)[11]? = some (G 26, 192) from rfl, G26] at hb
        cases hb; exact fresh_ro (c := h) (G := G) hpre hS rfl rfl (by decide) hk hB.loc hB.ret h17 h5
          (rg := 11) (by omega) (by decide) (by decide) (obj 5 (by decide))
      | 12, _, hb =>
        rw [show (h.regions G)[12]? = some (G 27, 24) from rfl, G27] at hb
        cases hb; exact fresh_ro (c := h) (G := G) hpre hS rfl rfl (by decide) hk hB.loc hB.ret h17 h5
          (rg := 12) (by omega) (by decide) (by decide) (obj 6 (by decide))
      | 13, _, hb =>
        rw [show (h.regions G)[13]? = some (G 28, 24) from rfl, G28] at hb
        cases hb; exact fresh_ro (c := h) (G := G) hpre hS rfl rfl (by decide) hk hB.loc hB.ret h17 h5
          (rg := 13) (by omega) (by decide) (by decide) (obj_sub (obj 3 (by decide)) (show 24 * (task inputs i).1 + 24 ≤ 72 by omega) (by decide))
      | 14, _, hb =>
        rw [show (h.regions G)[14]? = some (G 29, 40) from rfl, G29] at hb
        cases hb; exact fresh_ro (c := h) (G := G) hpre hS rfl rfl (by decide) hk hB.loc hB.ret h17 h5
          (rg := 14) (by omega) (by decide) (by decide) (obj_sub (obj 4 (by decide)) (show 40 * (task inputs i).1 + 40 ≤ 120 by omega) (by decide))
    · -- the return slot's alias
      intro q hq
      simp only [h, mk, List.mem_singleton] at hq
      subst hq
      exact alias_ret (k := k) (c := h) (g := G) rfl hB.ret st'.data
    · -- the bounds
      exact bounds_loop hpre (c := h) (k := k) (G := G) (d := st'.data) rfl rfl hB.loc h21
        (by rw [Env.base_eq (show (h.envAt k G st'.data).regions[11]? = some (G 26, 192) from rfl), G26])
        (by rw [ht30]; exact ht3)
    · -- the message's words zero
      show (sv σH (100 + j)).eval env = 0#64
      rw [sv, σH_msg j hj]
      rfl
    · -- the message's block
      obtain ⟨⟨⟨-, -, h72⟩, hw80, -⟩, -⟩ := eq8 hpre
      obtain ⟨h3, h67, -⟩ := eq_fits hpre
      have hb11 : env.base 11 = envW m0 1 :=
        (Env.base_eq (show env.regions[11]? = some (g 27, 80) from rfl)).trans (hB.env 1 (by decide))
      have LB : env.load 11 72 1 = BitVec.ofNat 64 eq.loBits :=
        loadW_now hpre (by omega) hB.mem rfl hb11 h72 (fun j hj => by
          have := hw80 (72 + j) (by omega); simpa only [off, addr_add] using this) (by decide)
          (Nat.lt_of_lt_of_le h67 (by decide))
      show (BinOp.apply .shr .W64 (env.load 17 8 8) (BinOp.apply .merge .W8
        (UnOp.apply (.zext .W8) .W32 (env.load 11 72 1))
        (BinOp.apply .add .W8 (BitVec.ofNat 64 61) (UnOp.apply (.zext .W8) .W32 (env.load 11 72 1))))).toNat = _
      rw [hF, LB, shr_cntV _ (blk_sh _ h67 h3), ProverAsm.Bus.X64.ProductsInto.bshr _ (by omega),
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_small (by omega)]

end

end

end ProverAsm.Bus.X64.VFold
