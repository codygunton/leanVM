module

public import ProverAsm.Bus.X64.VFold.Fk
public import ProverAsm.Bus.X64.VFold.Msg
public import ProverAsm.Bus.X64.Products.VMessage.Load.Test
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.VFold.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-!
# `vertical::fold`'s task: the message's block

At `fk` the code tests whether group `g`'s block (`g >> shift`, `shift = loBits - 3`) is the
message's (ghost 33). If it is, the walk (`wFk`) goes on to `mq` (directive 1057); if not it calls
`Message::flush` on the message at 3232 and returns at `fl` (directive 1055), where the new block
(ghost 49, R14) is not yet stored at 3712 (ghost 33 still the old one). `fk_step`: at `mq` the message
is `vpreM` (`Message::add`'s first step), at `fl` it is `vpreM` but its block, the old one. The task's
other facts ride along as `Y` (`YKeep`: ghost 31 and memory off the task's stack).
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverAsm.Bus.X64.ProductsInto (bshr beq64)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

sym_walk wFk := run code jumpTargets cuts fk.i fk.S

/-- The shift as the code computes it from the `SplitEq`'s header (region 10): `(61 + loBits) & 63`
in 32 bits. -/
def shSym : Sym := .bin .and .W32 (.bin .add .W32 (.lit 61) (.load 10 72 4)) (.lit 63)

/-- The edge from `fk` to `mq`: the shift (ghost 48). -/
def σMq : List (Nat × Sym) := [(48, shSym)]

/-- The edge from `fk` to `flush`'s return: the shift (ghost 48), the new block (49). -/
def σFl : List (Nat × Sym) := [(48, shSym), (49, .bin .shr .W64 (.var 31) shSym)]

/-- `flush`'s results: the message's words at 3232, ghosts 100 to 159. -/
def resFl : List (Nat × Nat × Nat) := (List.range 60).map fun q => (8, 3232 + 8 * q, 100 + q)

/-- The cut's word of the message's word `q` at 3232: its sums and totals, its block, its `SplitEq`. -/
def msgV (q : Nat) : Sym := if q < 60 then .var (100 + q) else if q = 60 then .var 33 else .ptr 10 0

/-- The task's facts but the message: they read ghost 31 and memory off the task's stack only. -/
def YKeep (S : Nat) (m0 : MachineData) (Y : (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ g g' d d', Y g d → g' 31 = g 31 → (∀ a, ¬Stk m0 S a → d'.dmem.get? a = d.dmem.get? a) → Y g' d'

/-- After `flush` (`fl`): `Pfk`, the shift (ghost 48), the flushed message with the old block at
3712 (ghost 33), the new block (ghost 49). -/
structure Pfl [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq)
    (dst : Fin 3 → BitVec 64) (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Pfk S inputs r dst i m0 g d where
  sh : (g 48).toNat = eq.loBits - 3
  msg : MsgQ { vpreM inputs r eq i (g 31).toNat with block := (vmsgAt inputs r eq i (g 31).toNat).block } g
  nb : (g 49).toNat = (vpreM inputs r eq i (g 31).toNat).block

/-- The message's block current (`mq`): `Pfk`, the shift (ghost 48), the message `vpreM`. -/
structure Pmq [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq)
    (dst : Fin 3 → BitVec 64) (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Pfk S inputs r dst i m0 g d where
  sh : (g 48).toNat = eq.loBits - 3
  msg : MsgQ (vpreM inputs r eq i (g 31).toNat) g

end

public section

theorem fk_mq : edgeOk2 σMq fk mq 15 wFk.S0 dirtyB = true ∧ (fk.dirty ++ dirtyB).all (covered σMq [] fk mq) = true := by
  decide +kernel

theorem fk_fl : callOk2 σFl [] resFl fk fl 15 wFk.S1 dirtyC [(8, 3232, 3232 + 480)] [] = true ∧
    (fk.dirty ++ dirtyB ++ [(8, 3232, 3232 + 480)]).all (covered σFl (exOf [] resFl) fk fl) = true := by
  decide +kernel

theorem fk_regs : wFk.S1.reg .rdi = some (.ptr 8 3232) ∧ wFk.S1.reg .rsp = some (.ptr 8 (-8)) := by
  decide +kernel

/-- The call to `flush` leaves the message's 496 bytes as `fk` has them. -/
theorem fk_free : ∀ q < 496, findWrite 8 (3232 + q) wFk.S1.mem = none := by
  decide +kernel

theorem msgV_mem : ∀ q < 62, (⟨8, 3232 + 8 * q, 8, msgV q⟩ : Write) ∈ fk.words := by
  decide

theorem σFl_none {j : Nat} (h1 : j ≠ 48) (h2 : j ≠ 49) : σFl.lookup j = none :=
  Products.VMessage.lookup_none_of_ne fun q hq e => by
    simp only [σFl, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp at e <;> omega

theorem σMq_none {j : Nat} (h : j ≠ 48) : σMq.lookup j = none :=
  Products.VMessage.lookup_none_of_ne fun q hq e => by
    simp only [σMq, List.mem_singleton] at hq
    subst hq; simp at e; omega

theorem resFl_find : ∀ q < 60, resFl.find? (fun x => x.2.2 == 100 + q) = some (8, 3232 + 8 * q, 100 + q) := by
  decide

theorem resFl_none {j : Nat} (h : j < 100 ∨ 160 ≤ j) : resFl.find? (fun x => x.2.2 == j) = none := by
  rw [List.find?_eq_none]
  intro x hx
  simp only [resFl, List.mem_map, List.mem_range] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  simp only [beq_iff_eq]
  omega

/-- The accumulators' ghosts: word `w` of coefficient `c` of accumulator `k` at `100 + 12 k + 4 c + w`. -/
theorem accGhostV : ∀ k < 4, ∀ c < 3, ∀ w < 4,
    ghostOf Add.accFacts (.acc k c w) = some (100 + 12 * k + 4 * c + w) := by
  decide

/-- **A `MsgQ` as `msg_words` reads it**: the ghosts renumbered as `vertical::message`'s block's test
has them (sums and totals from 300, the block 24, the `SplitEq`'s address 23). -/
def msgGh (g : Nat → BitVec 64) : Nat → BitVec 64 := fun j => if j = 24 then g 33 else if j = 23 then g 25 else g (j - 200)

theorem msgGh_acc {m : Vertical.Message} {g : Nat → BitVec 64} (h : MsgQ m g) :
    AccInv Products.VMessage.accFacts (msgGh g) (Products.VMessage.msgN m.sums) := by
  intro k hk c hc
  obtain ⟨j0, j1, j2, j3, e0, e1, e2, e3, hv⟩ := h.sums k hk c hc
  rw [accGhostV k hk c hc 0 (by decide), Option.some.injEq] at e0
  rw [accGhostV k hk c hc 1 (by decide), Option.some.injEq] at e1
  rw [accGhostV k hk c hc 2 (by decide), Option.some.injEq] at e2
  rw [accGhostV k hk c hc 3 (by decide), Option.some.injEq] at e3
  subst e0 e1 e2 e3
  refine ⟨_, _, _, _, Products.VMessage.accGhost k hk c hc 0 (by decide),
    Products.VMessage.accGhost k hk c hc 1 (by decide), Products.VMessage.accGhost k hk c hc 2 (by decide),
    Products.VMessage.accGhost k hk c hc 3 (by decide), ?_⟩
  have e : ∀ w < 4, msgGh g (300 + 12 * k + 4 * c + w) = g (100 + 12 * k + 4 * c + w) := fun w hw => by
    simp only [msgGh, show 300 + 12 * k + 4 * c + w ≠ 24 by omega, show 300 + 12 * k + 4 * c + w ≠ 23 by omega,
      ite_false, show 300 + 12 * k + 4 * c + w - 200 = 100 + 12 * k + 4 * c + w by omega]
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)]
  exact hv

/-- **The blocks the message's groups fall in**: each one of the tree's groups below `N`, shifted. -/
theorem foldl_block {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq} {t : Fin 3} {N : Nat} :
    ∀ (l : List Nat) (m : Vertical.Message), (∃ x < N, m.block = x / 2 ^ (eq.loBits - 3)) → (∀ x ∈ l, x < N) →
      ∃ x < N, (l.foldl (vstep inputs r eq t) m).block = x / 2 ^ (eq.loBits - 3)
  | [], _, h, _ => h
  | x :: l, m, h, hl => by
    refine foldl_block l _ ?_ fun y hy => hl y (List.mem_cons_of_mem _ hy)
    unfold vstep
    split
    · exact h
    · by_cases hc : x / 2 ^ (eq.loBits - 3) ≠ m.block
      · exact ⟨x, hl x List.mem_cons_self, by simp [Vertical.Message.add, hc]⟩
      · simp only [Vertical.Message.add, hc, ite_false]
        exact h

/-- A fact `YKeep` keeps, `XKeep` keeps. -/
theorem YKeep.x {S : Nat} {m0 : MachineData} {Y : (Nat → BitVec 64) → MachineData → Prop} (hY : YKeep S m0 Y) :
    XKeep S m0 Y :=
  fun g g' d d' hy h31 _ _ hm => hY g g' d d' hy h31 hm

/-- **The carried facts**: the message `vmsgAt g` and `Y` kept as `XKeep` asks. -/
theorem xkeep_msg {S : Nat} {m0 : MachineData} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq} {i : Nat}
    {Y : (Nat → BitVec 64) → MachineData → Prop} (hY : YKeep S m0 Y) :
    XKeep S m0 (fun g d => MsgQ (vmsgAt inputs r eq i (g 31).toNat) g ∧ Y g d) :=
  fun g g' d d' ⟨hq, hy⟩ h31 h33 hm hmem => ⟨by rw [h31]; exact hq.keep h33 hm, hY g g' d d' hy h31 hmem⟩

section
variable [Host] {R : LaneReps} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

/-- The `SplitEq` fits the task's tree: the shift below 64, the blocks of its groups below `hi`'s size. -/
theorem eq_fits (hpre : VFoldPre R S inputs r eq dst i inp m0) :
    3 ≤ eq.loBits ∧ eq.loBits < 67 ∧
      (vNOut inputs (task inputs i).1 - 1) / 2 ^ (eq.loBits - 3) < eq.hi.size := by
  have ht := (task_facts hpre).2.2.2.2.2.2.1
  have hf := ((pre_parts hpre).2.2.2.2.2.2.2.2.2.2.2 ⟨_, ht⟩).2.1
  have e : vNOut inputs (task inputs i).1 = Vertical.nOutOf inputs ⟨_, ht⟩ := dite_eq_left ht
  rw [e]
  exact hf

/-- **The message's block is below `hi`'s size**, at a cut with `Ph`. -/
theorem vmsgAt_block_lt (hpre : VFoldPre R S inputs r eq dst i inp m0) {g : Nat → BitVec 64} {d : MachineData}
    (hP : Ph S inputs dst i m0 g d) : (vmsgAt inputs r eq i (g 31).toNat).block < eq.hi.size := by
  obtain ⟨-, -, hfit⟩ := eq_fits hpre
  have hN : (g 31).toNat < vNOut inputs (task inputs i).1 := by
    have := hP.lt
    have : (g 32).toNat ≤ vNOut inputs (task inputs i).1 := by rw [hP.en]; exact Nat.min_le_left _ _
    omega
  have hfirst := (task_first hpre).2
  have h0 : ∃ x < vNOut inputs (task inputs i).1,
      (Vertical.Message.new eq (task inputs i).2).block = x / 2 ^ (eq.loBits - 3) := ⟨_, hfirst, rfl⟩
  obtain ⟨x, hx, e⟩ : ∃ x < vNOut inputs (task inputs i).1,
      (vmsgAt inputs r eq i (g 31).toNat).block = x / 2 ^ (eq.loBits - 3) := by
    unfold vmsgAt
    split
    · exact foldl_block _ _ h0 fun y hy => by
        have := List.mem_range'_1.mp hy
        omega
    · exact h0
  rw [e]
  exact Nat.lt_of_le_of_lt (Nat.div_le_div_right (by omega)) hfit

/-- **A `w`-byte load of a `usize`** the task reads, below `2 ^ (8 w)`, wherever `Mem` holds. -/
theorem loadW_now (hpre : VFoldPre R S inputs r eq dst i inp m0) (hS : 48 ≤ S) {env : Env} {d : MachineData}
    (hM : Mem S inputs dst i m0 d) (h0 : env.mem0 = d.dmem) {rg o n w : Nat} {a : BitVec 64}
    (hb : env.base rg = a) (hu : UsizeAt m0.dmem (off a o) n) (hw : Within inp (off a o) 8) (hw8 : w ≤ 8)
    (hn : n < 2 ^ (8 * w)) : env.load rg o w = BitVec.ofNat 64 n := by
  have hb' := ProverAsm.Bus.X64.bytes_of_usizeAt (usize_now hpre hS hM hu hw)
  have hbs : BytesAt env.mem0 (env.base rg + BitVec.ofNat 64 o)
      ((List.range w).map fun j => Sym.byteOf (BitVec.ofNat 64 n) (0 + j)) := fun j hj => by
    simp only [List.length_map, List.length_range] at hj
    rw [hb, h0]
    exact (hb' j (by omega)).trans (by simp)
  rw [Env.load_of_bytesAt (by simp) hbs, ofBytes_byteOf, BitVec.ofInt_natCast, toNat_of hu.1]
  congr 1
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  exact Nat.mod_eq_of_lt hn

/-- The `SplitEq`'s header at the environment's word 1, as the entry has it. -/
theorem eq8 (hpre : VFoldPre R S inputs r eq dst i inp m0) : SplitEq8At R inp m0.dmem (envW m0 1) eq := by
  obtain ⟨tv, e, n, o, i', x, q, tp, -, he, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, hsp, -, -⟩ := env_m0 hpre
  rw [show envW m0 1 = e from ProverAsm.Bus.X64.FoldWindow.ptr_word he]
  exact hsp

/-- **The shift** at a cut with the `SplitEq`'s header as region 10. -/
theorem shSym_eval (hpre : VFoldPre R S inputs r eq dst i inp m0) (hS : 48 ≤ S) {env : Env} {d : MachineData}
    (hM : Mem S inputs dst i m0 d) (h0 : env.mem0 = d.dmem) (hb : env.base 10 = envW m0 1) :
    shSym.eval env = BitVec.ofNat 64 (eq.loBits - 3) := by
  obtain ⟨⟨⟨-, -, h72⟩, hw80, -⟩, -⟩ := eq8 hpre
  obtain ⟨h3, h67, -⟩ := eq_fits hpre
  have L : env.load 10 72 4 = BitVec.ofNat 64 eq.loBits :=
    loadW_now hpre hS hM h0 hb h72 (fun j hj => by
      have := hw80 (72 + j) (by omega); simpa only [off, addr_add] using this) (by decide)
      (Nat.lt_of_lt_of_le h67 (by decide))
  show BinOp.apply .and .W32 (BinOp.apply .add .W32 (BitVec.ofNat 64 61) (env.load 10 72 4)) (BitVec.ofNat 64 63) = _
  rw [L, Products.VMessage.sh_val _ h67 h3]

/-- **The `SplitEq` for `flush`**, in any memory that agrees with the entry's on the inputs: at the
environment's word 1, its `hi` buffer among the inputs. -/
theorem splitEq_now (hpre : VFoldPre lanes S inputs r eq dst i inp m0) {d : DataMem}
    (hk : ∀ a, inp a → d.get? a = m0.dmem.get? a) :
    SplitEqAt d (envW m0 1) eq ∧ ∀ q p, VecEAt d (off (envW m0 1) 24) q eq.hi.toList →
      InRange q (24 * eq.hi.size) p → inp p := by
  obtain ⟨⟨⟨-, -, h72⟩, hw80, lp, hp, hlo, hhi, hwl, hwh⟩, -⟩ := eq8 hpre
  have w24 : Within inp (off (envW m0 1) 24) 24 := fun j hj => by
    have := hw80 (24 + j) (by omega); simpa only [off, addr_add] using this
  have hhi' := Products.VMessage.vecE_keep hk hhi w24 (by simpa using hwh)
  refine ⟨⟨⟨lp, Products.VMessage.vecE_keep hk hlo (fun j hj => hw80 j (by omega)) (by simpa using hwl)⟩,
    ⟨hp, hhi'⟩, ProverAsm.Bus.X64.UsizeAt.of_eq h72 fun j hj => hk _ (by
      have := hw80 (72 + j) (by omega); simpa only [off, addr_add] using this)⟩, fun q p hq hin => ?_⟩
  have eq' : q = hp := by
    obtain ⟨-, -, hq8, -⟩ := hq.1
    obtain ⟨-, -, hh8, -⟩ := hhi'.1
    have a := ProverAsm.Bus.X64.word_of_usizeAt hq8
    rw [ProverAsm.Bus.X64.word_of_usizeAt hh8] at a
    rw [ofNat_toNat64 q, ofNat_toNat64 hp, a]
  subst eq'
  have hnw := hq.2.1
  simp only [Array.length_toList] at hnw
  unfold NoWrap at hnw
  rw [inRange_iff (by omega)] at hin
  obtain ⟨j, hj, rfl⟩ := addr_of_range hin.1 hin.2
  exact hwh j (by simpa using hj)

/-- **The message's block** (`fk`): the group's block the message's, to `mq`; else `flush` of the
message at 3232, to `fl`, or a stop. The task's other facts `Y` carried. -/
theorem fk_step (hp : Placed code k) (hpre : VFoldPre lanes S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Sf : Nat} (hF : FlushSpec lanes Sf) (hSf : Sf + 8888 ≤ S)
    {Y : (Nat → BitVec 64) → MachineData → Prop} (hY : YKeep S m0 Y) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) fk
      (fun g d => Pfk S inputs r dst i m0 g d ∧ (MsgQ (vmsgAt inputs r eq i (g 31).toNat) g ∧ Y g d)) g st) :
    Eventually (step1 Host.exe) (fun st =>
      AtCX k S inputs dst i m0 Y fl (fun S inputs dst i m0 => Pfl S inputs r eq dst i m0) st ∨
        AtCX k S inputs dst i m0 Y mq (fun S inputs dst i m0 => Pmq S inputs r eq dst i m0) st ∨ AtStop st) st := by
  obtain ⟨hP, hQ, hy⟩ := hA.p
  obtain ⟨-, -, h21, -, -, h30, hM', -⟩ := stage_ctx hpre hS rfl rfl rfl hA hP.toPh
  obtain ⟨-, -, h8, h9⟩ := regions_base (k := k) (c := fk) rfl g st.data
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hP.loc
  obtain ⟨-, -, hl3⟩ := id hP.loc
  have hsf := stack_facts hpre
  obtain ⟨h3, h67, -⟩ := eq_fits hpre
  let env := fk.envAt k g st.data
  let m := vmsgAt inputs r eq i (g 31).toNat
  have hb10 : env.base 10 = envW m0 1 := by
    rw [Env.base_eq (show env.regions[10]? = some (g 25, 80) from rfl), hP.eqh]
  have eS : shSym.eval env = BitVec.ofNat 64 (eq.loBits - 3) := shSym_eval hpre (by omega) hP.mem rfl hb10
  have hsh : BinOp.apply .shr .W64 (g 31) (shSym.eval env) =
      BitVec.ofNat 64 ((g 31).toNat / 2 ^ (eq.loBits - 3)) := by
    rw [eS, bshr _ (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      toNat_of (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (g 31).isLt)]
  have hBlt : m.block < 2 ^ 64 := hQ.blk ▸ (g 33).isLt
  have ec : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (g 31) (shSym.eval env)) (g 33) =
      decide ((g 31).toNat / 2 ^ (eq.loBits - 3) = m.block) := by
    rw [hsh, beq64, ofNat_toNat64 (g 33), hQ.blk]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun e => ofNat_inj (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (g 31).isLt) hBlt e, fun e => by rw [e]⟩
  have e48 : ∀ G : Nat → BitVec 64, G 48 = shSym.eval env → (G 48).toNat = eq.loBits - 3 := fun G h => by
    rw [h, eS, toNat_of (by omega)]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wFk ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the group's block the message's
    have c := hc.1
    change CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (g 31) (shSym.eval env)) (g 33) = true at c
    rw [ec, decide_eq_true_eq] at c
    have hkeep : ∀ j, j ≠ 48 → gOf σMq env j = g j := fun j hj => sv_keep (σMq_none hj)
    refine .done _ (.inr (.inl (to_loop hpre hS rfl rfl rfl hA hP.toPh (σ := σMq) (fun j hj => σMq_none (by omega))
      (σMq_none (by decide)) (fun j hj => σMq_none (by omega)) rfl rfl rfl fk_mq.1 fk_mq.2 hm hpc hY.x hy
      (P' := Pmq S inputs r eq dst i m0) fun hPh => ⟨⟨hPh, ?_⟩, e48 _ rfl, ?_⟩)))
    · have e : stG (gOf σMq env) 200 = stG g 200 := funext fun v => funext fun kk => funext fun jj =>
        hkeep _ (by omega : 200 + (12 * v.val + 4 * kk.val + jj.val) ≠ 48)
      rw [hkeep 31 (by decide), e]
      exact hP.grp
    · rw [hkeep 31 (by decide)]
      have hpm : vpreM inputs r eq i (g 31).toNat = m := by simp [vpreM, m, c]
      rw [hpm]
      exact hQ.keep (hkeep 33 (by decide)) fun j _ => hkeep _ (by omega)
  · -- `flush`
    have c := hc.1
    change CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (g 31) (shSym.eval env)) (g 33) = false at c
    rw [ec, decide_eq_false_iff_not] at c
    obtain ⟨rdi, rsp⟩ := fk_regs
    have l8 : (g 23 - BitVec.ofNat 64 8).toNat = (g 23).toNat - 8 := toNat_sub_ofNat (by omega)
    have eo : (g 23 + BitVec.ofNat 64 3232).toNat = (g 23).toNat + 3232 := toNat_add_ofNat _ _ (by omega)
    have hrdi : reg st1.data .rdi = g 23 + BitVec.ofNat 64 3232 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdi]
      show env.base 8 + BitVec.ofInt 64 3232 = _
      rw [Env.base_eq h8]; rfl
    have hrsp : rspOf st1.data = g 23 - BitVec.ofNat 64 8 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ rsp, alias_ret (k := k) (c := fk) rfl hP.ret st.data,
        Env.base_eq h9, hP.ret, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hw : writesWithin wFk.S1 dirtyC = true := by
      have hok := fk_fl.1
      simp only [callOk2, Bool.and_eq_true] at hok
      exact hok.1.1.1.1.2
    have hM1 : Mem S inputs dst i m0 st1.data := mem_dirtyC hpre hS rfl hA hP.toBase hm nil_W hw
    -- the message's words at the call
    have hbyte : ∀ q < 62, ∀ t < 8, st1.data.dmem.get? (g 23 + BitVec.ofNat 64 3232 + BitVec.ofNat 64 (8 * q + t)) =
        some (Sym.byteOf ((msgV q).eval env) t) := by
      intro q hq t ht
      rw [addr_add, hm.mem 8 (g 23) 8768 h8 _ (by omega)]
      unfold memByte
      rw [fk_free _ (by omega), ← Env.base_eq h8, show 3232 + (8 * q + t) = 3232 + 8 * q + t by omega]
      exact hA.m.known _ (msgV_mem q hq) t ht
    have hv : ∀ q < 62, (msgV q).eval env = msgGh g (Products.VMessage.msgG q) := by
      intro q hq
      by_cases h60 : q < 60
      · rw [show msgV q = .var (100 + q) from ite_eq_left h60, show Products.VMessage.msgG q = 300 + q from ite_eq_left h60]
        show g (100 + q) = msgGh g (300 + q)
        simp only [msgGh, show 300 + q ≠ 24 by omega, show 300 + q ≠ 23 by omega, ite_false,
          show 300 + q - 200 = 100 + q by omega]
      · by_cases h61 : q = 60
        · subst h61
          rfl
        · obtain rfl : q = 61 := by omega
          show env.base 10 + BitVec.ofInt 64 0 = g 25
          rw [Env.base_eq (show env.regions[10]? = some (g 25, 80) from rfl), show BitVec.ofInt 64 0 = 0#64 from rfl,
            BitVec.add_zero]
    have hb' : ∀ q < 62, ∀ t < 8, st1.data.dmem.get? (g 23 + BitVec.ofNat 64 3232 + BitVec.ofNat 64 (8 * q + t)) =
        some (Sym.byteOf (msgGh g (Products.VMessage.msgG q)) t) := fun q hq t ht => by
      rw [hbyte q hq t ht, hv q hq]
    obtain ⟨hMA, hE⟩ := Products.VMessage.msg_words hb' (msgGh_acc hQ)
      (fun j hj => by
        simp only [msgGh, show 348 + j ≠ 24 by omega, show 348 + j ≠ 23 by omega, ite_false,
          show 348 + j - 200 = 148 + j by omega]
        exact hQ.tot j hj) hQ.blk (by rw [eo]; omega)
    have hk1 : ∀ a, inp a → st1.data.dmem.get? a = m0.dmem.get? a := fun a ha => byte_now hpre (by omega) hM1 ha
    have hlt := vmsgAt_block_lt hpre hP.toPh
    let P' : (Nat → BitVec 64) → MachineData → Prop := fun G d => Pfl S inputs r eq dst i m0 G d ∧ Y G d
    refine Eventually.mono (stop_call hpre hS (Sm := Sf) (l := flushLabel) (Pc := FlushPre lanes Sf eq m)
      (Qc := FlushPost lanes Sf eq m) (Stp := AtStop) (fun mm h => hF eq m mm h) hSf (A := fk) (B := fl) rfl rfl
      hA hP.toBase hm hpc (o := 3232) (n := 480) (N := 480) (by decide) le_rfl hrdi hrsp ?_ ?_ (σ := σFl) (res := [])
      (resM := resFl) (p := 15) (P' := P') nil_W fk_fl.1 fk_fl.2 ?_) fun st2 h => ?_
    · intro hstk _ _ _ _ _
      refine ⟨hstk, by rw [hrdi]; exact hMA, hlt, ⟨envW m0 1, ?_, (splitEq_now hpre hk1).1, ?_⟩, ?_, ?_⟩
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
      have low : ∀ j, j ≠ 48 → j ≠ 49 → (j < 100 ∨ 160 ≤ j) → gC σFl [] resFl env st2.data j = g j :=
        fun j h1 h2 h3 => Products.VMessage.gC_low (resFl_none h3) (σFl_none h1 h2)
      have hPh := hP.toPh.keep hM2 hdf2 (fun j hj => low j (by omega) (by omega) (by omega))
        (low 99 (by decide) (by decide) (by decide))
      obtain ⟨hfr, hal, hbd⟩ := loop_post hpre (B := fl) (k := k) rfl rfl rfl hPh
        (by rw [low 21 (by decide) (by decide) (by decide)]; exact h21)
        (by rw [low 30 (by decide) (by decide) (by decide)]; exact h30)
      have e31 : gC σFl [] resFl env st2.data 31 = g 31 := low 31 (by decide) (by decide) (by decide)
      have hres : ∀ q < 60, gC σFl [] resFl env st2.data (100 + q) =
          word st2.data.dmem (g 23 + BitVec.ofNat 64 3232 + BitVec.ofNat 64 (8 * q)) := fun q hq => by
        rw [Products.VMessage.gC_res (resFl_find q hq), Env.base_eq h8, addr_add]
      -- the flushed message
      have hfl : MsgQ (Vertical.Message.flush eq m) (gC σFl [] resFl env st2.data) := by
        refine ⟨by rw [low 33 (by decide) (by decide) (by decide)]; exact hQ.blk, fun kk hk cc hc => ?_, fun j hj => ?_⟩
        · obtain ⟨w, hw', hred⟩ := words_of_sum4 (hMA2.1 ⟨kk, hk⟩)
          have gw : ∀ q (hq : q < 4), gC σFl [] resFl env st2.data (100 + 12 * kk + 4 * cc + q) = w ⟨cc, hc⟩ ⟨q, hq⟩ :=
            fun q hq => by
              rw [show 100 + 12 * kk + 4 * cc + q = 100 + (12 * kk + 4 * cc + q) by omega, hres _ (by omega)]
              apply ProverAsm.Bus.X64.word_of_bytes
              intro t ht
              have := hw' ⟨cc, hc⟩ ⟨q, hq⟩ t ht
              simp only [off] at this
              rw [addr_add, addr_add, show 8 * (12 * kk + 4 * cc + q) + t = 96 * kk + (32 * cc + 8 * q + t) by omega,
                ← addr_add, ← addr_add]
              exact this
          refine ⟨_, _, _, _, accGhostV kk hk cc hc 0 (by decide), accGhostV kk hk cc hc 1 (by decide),
            accGhostV kk hk cc hc 2 (by decide), accGhostV kk hk cc hc 3 (by decide), ?_⟩
          rw [gw 0 (by decide), gw 1 (by decide), gw 2 (by decide), gw 3 (by decide)]
          simp only [Products.VMessage.msgN, hk, dite_true]
          exact hred ⟨cc, hc⟩
        · rw [show 148 + j = 100 + (48 + j) by omega, hres _ (by omega),
            show 8 * (48 + j) = 384 + (24 * (j / 3) + 8 * (j % 3)) by omega]
          have := Products.VMessage.word_of_esAt hMA2.2.1 (e := j / 3) (c := j % 3) (by simp; omega) (by omega)
          simp only [off] at this
          rw [addr_add (g 23 + BitVec.ofNat 64 3232) 384] at this
          rw [this, List.getElem_ofFn]
      have hpm : { vpreM inputs r eq i (g 31).toNat with block := m.block } = Vertical.Message.flush eq m := by
        simp [vpreM, m, c, Vertical.Message.flush]
      refine ⟨hfr, hal, hbd, ⟨⟨⟨hPh, ?_⟩, e48 _ rfl, ?_, ?_⟩, ?_⟩⟩
      · have e : stG (gC σFl [] resFl env st2.data) 200 = stG g 200 := funext fun v => funext fun kk => funext fun jj =>
          low (200 + (12 * v.val + 4 * kk.val + jj.val)) (by omega) (by omega) (by omega)
        rw [e31, e]
        exact hP.grp
      · rw [e31]
        show MsgQ { vpreM inputs r eq i (g 31).toNat with block := m.block } _
        rw [hpm]
        exact hfl
      · rw [e31, Products.VMessage.gC_sym (resFl_none (by decide)) (rfl : σFl.lookup 49 = _)]
        show (BinOp.apply .shr .W64 (g 31) (shSym.eval env)).toNat = _
        rw [hsh, toNat_of (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (g 31).isLt)]
        simp [vpreM, m, c]
      · exact hY _ _ _ _ hy e31 (stk_call hpre hS rfl hA hP.toBase hm hw (o := 3232) (n := 480) (by decide) hout)
    · rcases h with h | h
      · exact .inl ⟨_, h⟩
      · exact .inr (.inr h)

end

end

end ProverAsm.Bus.X64.VFold
