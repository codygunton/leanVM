module

public import ProverAsm.Bus.X64.VFold.Fl
public import ProverAsm.Bus.X64.VFold.Done
public import ProverAsm.Bus.X64.Products.VMessage.Load.Add
public import ProverAsm.Witness.X64.Tramp.Run.Kit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.VFold.Add.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4
import ProverAsm.Heavy

/-!
# `vertical::fold`'s task: from the message's block to the `add_message` block

`fl_step`: after `flush` (`fl`) the code stores the new block (ghost 49) at 3712, to `mq`.
`mq_step`: at `mq` the `eq` factors' index `g mod 2 ^ shift` (`bzhi`) goes to the block's entry
`Add.k0`, the `eq` factors' `F192x8` new read-only region 15. It is in range (`lo8_idx_lt`, from
`LoFits`), so the `panic_bounds_check` is not reached.
At `k0` the block's facts (`Qk`): `Ph`, the frame's ghosts, the group `n`, the shift, the message's
block and total `vpreM n`'s, the folded group, the task's other facts `Y`, region 15 the `eq` factors
of `n`. `VY`: those facts, the groups below `g 31` written and the group not covered.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverAsm.Bus.X64.ProductsInto (badd bmul bshl bult band)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk lwk_eq)
open ProverAsm.Bus.X64.Products.VMessage (At arith gv lane8 bzhi_eq)
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

sym_walk wFl := run code jumpTargets cuts fl.i fl.S

/-- `mq` with the reduction table's words (`Add.tabW`), which the block's cuts know. -/
def mqT : Cut2 := { mq with words := mq.words ++ Add.tabW }

sym_walk wMq := run code jumpTargets cuts mqT.i mqT.S

/-- The `eq` factors' index, `g mod 2 ^ shift`. -/
def loS : Sym := .bin .bzhi .W64 (.var 31) (.var 48)

/-- The index's offset into `lo8`, `192 (g mod 2 ^ shift)`. -/
def offS : Sym := .bin .shl .W64 (.bin .add .W64 loS (.bin .mul .W64 loS (.lit 2))) (.lit 6)

/-- The edge from `mq` to `k0`: `lo8`'s buffer (ghost 54), the offset (52), the entry (50). -/
def σK : List (Nat × Sym) := [(54, .load 10 56 8), (52, offS), (50, .bin .add .W64 (.load 10 56 8) offS)]

/-- `lo8`'s buffer. -/
def veqP (m0 : MachineData) : BitVec 64 := word m0.dmem (off (envW m0 1) 56)

/-- The shift. -/
abbrev shOf (eq : SplitEq) : Nat := eq.loBits - 3

/-- The task's facts carried over the loop from the group not covered: the groups below `g 31`
written, the group not covered. -/
def VY (inputs : Fin 3 → Vertical.Input) (r : E) (dst : Fin 3 → BitVec 64) (i : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  VDone inputs r dst i (g 31).toNat d.dmem ∧
    Vertical.covered (vRuns inputs (task inputs i).1) (16 * (g 31).toNat) (16 * (g 31).toNat + 16) = false

/-- The block's facts at group `n`. -/
def Qk [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq)
    (dst : Fin 3 → BitVec 64) (i : Nat) (m0 : MachineData) (n : Nat)
    (Y : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Ph S inputs dst i m0 g d ∧ Fixed m0 48 g ∧ (g 31).toNat = n ∧ (g 48).toNat = shOf eq ∧
    (g 33).toNat = (vpreM inputs r eq i n).block ∧
    (∀ j (h : j < 12), g (148 + j) = lwk (j % 3) ((vpreM inputs r eq i n).total ⟨j / 3, by omega⟩)) ∧
    groupOf (stG g 200) = vFold inputs r (task inputs i).1 n ∧ Y g d ∧
    n % 2 ^ shOf eq < eq.lo.size / 8 ∧ g 50 = veqP m0 + BitVec.ofNat 64 (192 * (n % 2 ^ shOf eq))

end

public section

theorem fl_mq : edgeOk2 [(33, .var 49)] fl mq 15 wFl.S0 dirtyB = true ∧
    (fl.dirty ++ dirtyB).all (covered [(33, .var 49)] [] fl mq) = true := by
  heavy_decide

theorem mq_k0 : edgeOk2 σK mqT Add.k0 15 wMq.S1 dirtyB = true ∧
    (mqT.dirty ++ dirtyB).all (covered σK [] mqT Add.k0) = true := by
  heavy_decide

/-- The reduction table's words: `.LCPI400_1`'s bytes. -/
theorem tabW_bytes : ∀ w ∈ Add.tabW, w.r = 6 ∧ w.n = 8 ∧ w.off + 8 ≤ 32 ∧ ∃ v, w.v = .lit v ∧
    ∀ t < 8, (reduceNibbles ++ reduceNibbles)[w.off + t]? = some (Sym.byteOf (BitVec.ofNat 64 v) t) := by
  intro w hw
  simp only [Add.tabW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, by decide, _, rfl, by decide +kernel⟩

theorem σK_none {j : Nat} (h50 : j ≠ 50) (h52 : j ≠ 52) (h54 : j ≠ 54) : σK.lookup j = none := by
  simp [σK, List.lookup, beq_false_of_ne h50, beq_false_of_ne h52, beq_false_of_ne h54]

/-- The folded group's slots: lane `i` of slot `s` (ghost `200 + 4 s + i`) is limb `s % 3` of lane
`i` of half `s % 6 / 3` of vector `s / 6`. -/
theorem slots_of_grp {g : Nat → BitVec 64} {G : Vertical.Group} (h : groupOf (stG g 200) = G) {s i : Nat}
    (hs : s < 48) (hi : i < 4) : g (200 + 4 * s + i) = lwk (s % 3) (gv G (s / 6) (s % 6 / 3) i) := by
  subst h
  have e1 : gv (groupOf (stG g 200)) (s / 6) (s % 6 / 3) i =
      laneOf (stG g 200 ⟨2 * (s / 6) + s % 6 / 3, by omega⟩) ⟨i, hi⟩ := by
    simp only [gv, lane8, show s / 6 < 8 by omega, show 4 * (s % 6 / 3) + i < 8 by omega, dite_true, groupOf]
    congr 2 <;> (try apply Fin.ext) <;> (try simp only) <;> omega
  rw [e1, lwk_eq (by omega), limbW_laneOf]
  simp only [stG]
  congr 1
  omega

/-- The block's entry's facts: the group's slots, the accumulators. -/
theorem factsHold_F0 {G : Vertical.Group} {e : Fin 8 → E} {g : Nat → BitVec 64} (h : groupOf (stG g 200) = G) :
    FactsHold (arith 15 G e) Add.F0 g := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · simp only [Add.grpFacts, List.mem_flatMap, List.mem_map, List.mem_range] at hq
    obtain ⟨s, hs48, i, hi, rfl⟩ := hq
    show g (200 + 4 * s + i) = xsD _ (lims (arith 15 G e) [.grp (s / 6) (s % 6 / 3)] (s % 3) i)
    rw [slots_of_grp h hs48 hi]
    simp [lims, xsD, Lf.val, arith, Products.VMessage.atVal]
  · simp only [Add.accFacts, List.mem_map, List.mem_range] at hq
    obtain ⟨n, -, rfl⟩ := hq
    trivial

/-- The accumulators at the block's entry. -/
theorem accInv_F0 {g : Nat → BitVec 64} {S : Nat → E} (h : AccInv Add.accFacts g S) : AccInv Add.F0 g S := by
  intro k hk c hc
  have e : ∀ q, ghostOf Add.F0 (.acc k c q) = ghostOf Add.accFacts (.acc k c q) := fun q => by
    unfold ghostOf Add.F0
    rw [List.find?_append]
    have : Add.grpFacts.find? (·.2 == .acc k c q) = none := by
      rw [List.find?_eq_none]
      intro x hx
      simp only [Add.grpFacts, List.mem_flatMap, List.mem_map, List.mem_range] at hx
      obtain ⟨s, -, i, -, rfl⟩ := hx
      simp
    rw [this, Option.none_or]
  obtain ⟨j0, j1, j2, j3, e0, e1, e2, e3, hv⟩ := h k hk c hc
  exact ⟨j0, j1, j2, j3, (e 0).trans e0, (e 1).trans e1, (e 2).trans e2, (e 3).trans e3, hv⟩

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- **`lo8`**: its buffer and length at the `SplitEq`'s header, the buffer not wrapping, 32-aligned,
within the bytes the task reads, its `F192x8`s `lo`'s. -/
theorem lo8_facts (hpre : VFoldPre rt S inputs r eq dst i inp m0) :
    UsizeAt m0.dmem (off (envW m0 1) 56) (veqP m0).toNat ∧ UsizeAt m0.dmem (off (envW m0 1) 64) (eq.lo.size / 8) ∧
      Within inp (envW m0 1) 80 ∧ NoWrap (veqP m0) (192 * (eq.lo.size / 8)) ∧ (veqP m0).toNat % 32 = 0 ∧
      Within inp (veqP m0) (192 * (eq.lo.size / 8)) ∧
      ∀ j < eq.lo.size / 8, X8At m0.dmem (off (veqP m0) (192 * j)) fun q ↦ eq.lo.getD (8 * j + q) 0 := by
  obtain ⟨⟨-, hw80, -⟩, -, p, ⟨cap, -, h56, h64, -⟩, hnw, hal, hw, hx⟩ := eq8 hpre
  have e56 : off (off (envW m0 1) 48) 8 = off (envW m0 1) 56 := off_off _ _ _
  have e64 : off (off (envW m0 1) 48) 16 = off (envW m0 1) 64 := off_off _ _ _
  rw [e56] at h56
  rw [e64] at h64
  have hp : veqP m0 = p := ProverAsm.Bus.X64.FoldWindow.ptr_word h56
  rw [hp]
  exact ⟨h56, h64, hw80, hnw, hal, hw, hx⟩

/-- **`VY` reads ghost 31 and memory off the task's stack only.** -/
theorem vy_keep (hpre : VFoldPre rt S inputs r eq dst i inp m0) : YKeep S m0 (VY inputs r dst i) := by
  rintro g g' d d' ⟨hd, hnc⟩ h31 hmem
  refine ⟨?_, by rw [h31]; exact hnc⟩
  rw [h31]
  refine hd.keep fun j hj _ x hx => hmem _ fun ⟨h1, h2⟩ => ?_
  obtain ⟨-, -, -, hap, -⟩ := out_facts hpre hj
  have hsf := stack_facts hpre
  unfold Apart at hap
  rw [rsp_sub_toNat hpre le_rfl] at hap
  rw [out_addr hpre hj hx] at h1 h2
  omega

/-- `Ph` at ghosts that keep its ghosts but 33. -/
theorem ph_keep33 {g G : Nat → BitVec 64} {d d' : MachineData} (hP : Ph S inputs dst i m0 g d)
    (hM : Mem S inputs dst i m0 d') (hdf : d'.df = false) (hG : ∀ j < 37, j ≠ 33 → G j = g j)
    (h99 : G 99 = g 99) : Ph S inputs dst i m0 G d' := by
  have hP' : Ph S inputs dst i m0 (fun j => if j = 33 then g 33 else G j) d' :=
    hP.keep hM hdf (fun j hj => by by_cases e : j = 33 <;> simp [e, hG j hj]) (by simp [h99])
  exact ⟨⟨⟨hP'.mem, hP'.df, hP'.loc, hP'.ret⟩, hP'.t, hP'.en, hP'.t3, hP'.one, hP'.eqh, hP'.chal, hP'.outs,
    hP'.runs, hP'.inpt⟩, hP'.first, hP'.lt, hP'.r34, hP'.r35⟩

/-- **After `flush`**: the new block stored at 3712, to `mq`. -/
theorem fl_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Y : (Nat → BitVec 64) → MachineData → Prop} (hY : YKeep S m0 Y) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) fl
      (fun g d => Pfl S inputs r eq dst i m0 g d ∧ Y g d) g st) :
    Eventually C.tr (AtCX k S inputs dst i m0 Y mq fun S inputs dst i m0 => Pmq S inputs r eq dst i m0)
      st := by
  obtain ⟨hP, hy⟩ := hA.p
  have h21 := g21_of hA rfl rfl
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wFl ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := fl.envAt k g st.data
  let G := gOf [(33, .var 49)] env
  have hkeep : ∀ j, j ≠ 33 → G j = g j := fun j hj => sv_keep (by simp [List.lookup, beq_false_of_ne hj])
  have G33 : G 33 = g 49 := rfl
  have hM' : Mem S inputs dst i m0 st'.data := mem_dirty hpre hS rfl hA hP.toBase hm (edgeOk2_within fl_mq.1)
  have hdf : st'.data.df = false := (hm.df).trans hP.df
  have hPh : Ph S inputs dst i m0 G st'.data :=
    ph_keep33 hP.toPh hM' hdf (fun j _ hj => hkeep j hj) (hkeep 99 (by decide))
  have h31 := hkeep 31 (by decide)
  refine .done _ ⟨G, hA.next (B := mq) hm hpc (σ := [(33, .var 49)]) (p := 15) (lim := dirtyB) fl_mq.1
    (fresh2_none (by decide))
    (fun q hq => by simp only [mq, mk, List.mem_singleton] at hq; subst hq; exact alias_ret rfl hPh.ret _)
    (bounds_loop hpre (c := mq) rfl rfl hPh.loc ((hkeep 21 (by decide)).trans h21)
      (by rw [Env.base_eq (show (mq.envAt k G st'.data).regions[11]? = some (G 26, 192) from rfl)]
          exact hPh.chal)
      (by rw [hPh.t]; exact (task_facts hpre).2.2.2.2.2.2.1))
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) fl_mq.2 h)) .inr)
    ⟨⟨⟨hPh, ?_⟩, by show (G 48).toNat = _; rw [hkeep 48 (by decide)]; exact hP.sh, ?_⟩,
      hY _ _ _ _ hy h31 (stk_leaf hpre hS rfl hA hP.loc hm (edgeOk2_within fl_mq.1))⟩⟩
  · show groupOf (stG G 200) = vFold inputs r (task inputs i).1 (G 31).toNat
    have e : stG G 200 = stG g 200 := funext fun v => funext fun kk => funext fun jj =>
      hkeep _ (by omega : 200 + (12 * v.val + 4 * kk.val + jj.val) ≠ 33)
    rw [h31, e]
    exact hP.grp
  · show MsgQ (vpreM inputs r eq i (G 31).toNat) G
    rw [h31]
    exact hP.msg.keepB (by rw [G33]; exact hP.nb) rfl rfl fun j _ => hkeep _ (by omega)

/-- **The group's index in `lo8` is in range**: below both the tree's groups and `2 ^ (loBits - 3)`,
which `LoFits` bounds. -/
theorem lo8_idx_lt (hpre : VFoldPre rt S inputs r eq dst i inp m0) {g : Nat → BitVec 64} {d : MachineData}
    (hP : Ph S inputs dst i m0 g d) : (g 31).toNat % 2 ^ shOf eq < eq.lo.size / 8 := by
  have ht := (task_facts hpre).2.2.2.2.2.2.1
  have hlo := ((pre_parts hpre).2.2.2.2.2.2.2.2.2.2.2 ⟨_, ht⟩).2.2.2
  have e : vNOut inputs (task inputs i).1 = Vertical.nOutOf inputs ⟨_, ht⟩ := dite_eq_left ht
  have hN : (g 31).toNat < Vertical.nOutOf inputs ⟨_, ht⟩ := by
    have := hP.lt
    have : (g 32).toNat ≤ vNOut inputs (task inputs i).1 := by rw [hP.en]; exact Nat.min_le_left _ _
    omega
  unfold LoFits at hlo
  have h1 : (g 31).toNat % 2 ^ shOf eq < 2 ^ shOf eq := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 : (g 31).toNat % 2 ^ shOf eq ≤ (g 31).toNat := Nat.mod_le _ _
  generalize (g 31).toNat % 2 ^ shOf eq = a at h1 h2 ⊢
  generalize 2 ^ shOf eq = P at h1 hlo
  generalize Vertical.nOutOf inputs ⟨_, ht⟩ = N at hN hlo
  rcases Nat.le_total N P with h | h
  · rw [Nat.min_eq_left h] at hlo
    omega
  · rw [Nat.min_eq_right h] at hlo
    omega

/-- **The `eq` factors' index**: in range (`lo8_idx_lt`), to the block's entry `k0` with `Qk`. -/
theorem mq_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Y : (Nat → BitVec 64) → MachineData → Prop} (hY : YKeep S m0 Y) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) mq
      (fun g d => Pmq S inputs r eq dst i m0 g d ∧ Y g d) g st) :
    Eventually C.tr (fun st' =>
      ∃ g', At2 k m0 48 (Out S m0) (Hv inputs dst i m0) Add.k0
        (PBk (Qk S inputs r eq dst i m0 (g 31).toNat Y) Add.BlkG
          (arith 15 (vFold inputs r (task inputs i).1 (g 31).toNat) (eq.lo8 ((g 31).toNat % 2 ^ shOf eq)))
          Add.F0 (Products.VMessage.msgN (vpreM inputs r eq i (g 31).toNat).sums)) g' st') st := by
  obtain ⟨hP, hy⟩ := hA.p
  have h21 := g21_of hA rfl rfl
  obtain ⟨u56, u64, hw80, hnwP, halP, hwP, hxP⟩ := lo8_facts hpre
  obtain ⟨h3, h67, -⟩ := eq_fits hpre
  have hsf := stack_facts hpre
  have ht3 := (task_facts hpre).2.2.2.2.2.2.1
  let n := (g 31).toNat
  let jx := n % 2 ^ shOf eq
  -- `mq` with the reduction table's words
  have hT : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) mqT
      (fun g d => Pmq S inputs r eq dst i m0 g d ∧ Y g d) g st := by
    refine hA.reshape (fun w hw t ht => ?_) (fun q hq => ?_) ⟨hP, hy⟩
    · rcases List.mem_append.mp hw with hw | hw
      · exact hA.m.known w hw t ht
      · obtain ⟨hr, hn, ho, v, hv, hb⟩ := tabW_bytes w hw
        have hb6 : (mq.envAt k g st.data).base 6 = (Kraken.label! ".LCPI400_1").toBitVec := by
          rw [Env.base_eq (show (mq.envAt k g st.data).regions[6]? = some (g 21, 32) from rfl), h21]
        have hc := const_facts hpre (t := (".LCPI400_1", reduceNibbles ++ reduceNibbles)) (by simp [consts])
        rw [hn] at ht
        have hrl : reduceNibbles.length = 16 := rfl
        rw [hr, hb6, const_now hpre hP.mem (t := (".LCPI400_1", reduceNibbles ++ reduceNibbles))
          (by simp [consts]) (by simp; omega), ProverAsm.Bus.X64.ProductsInto.BytesAt.get? hc.1 (by simp; omega),
          hb t ht, hv]
        rfl
    · simp only [mq, mk, List.mem_singleton] at hq
      subst hq
      exact alias_ret rfl hP.ret _
  let env := mqT.envAt k g st.data
  have hb10 : env.base 10 = envW m0 1 := by
    rw [Env.base_eq (show env.regions[10]? = some (g 25, 80) from rfl), hP.eqh]
  have L64 : env.load 10 64 8 = BitVec.ofNat 64 (eq.lo.size / 8) :=
    load_now hpre (by omega) hP.mem rfl hb10 u64 (within_sub hw80 (by omega))
  have hn64 : n < 2 ^ 64 := (g 31).isLt
  have hlo : BinOp.apply .bzhi .W64 (g 31) (g 48) = BitVec.ofNat 64 jx := by
    rw [show g 48 = BitVec.ofNat 64 (shOf eq) by rw [ofNat_toNat64 (g 48), hP.sh],
      bzhi_eq _ (show eq.loBits - 3 < 64 by omega)]
  have hjle : jx ≤ n := Nat.mod_le _ _
  have hlen : eq.lo.size / 8 < 2 ^ 64 := by
    unfold NoWrap at hnwP; omega
  have hlt : jx < eq.lo.size / 8 := lo8_idx_lt hpre hP.toPh
  refine At2.walkWr hp hT (wr_at hpre.1.2.1 hS hA.fixed hP.toBase) (cuts := cuts) (jt := jumpTargets) wMq ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- `panic_bounds_check`: the index in range, so not reached
    have c := hc.1
    change (!CmpOp.apply .ult .W64 (BinOp.apply .bzhi .W64 (g 31) (g 48)) (env.load 10 64 8)) = true at c
    rw [hlo, L64, bult, toNat_of (by omega), toNat_of hlen] at c
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c
    exact absurd hlt c
  · -- the block's entry
    have L56 : env.load 10 56 8 = veqP m0 := by
      rw [load_now hpre (by omega) hP.mem rfl hb10 u56 (within_sub hw80 (by omega))]
      exact (ofNat_toNat64 _).symm
    have E52 : offS.eval env = BitVec.ofNat 64 (192 * jx) := by
      show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BinOp.apply .bzhi .W64 (g 31) (g 48))
        (BinOp.apply .mul .W64 (BinOp.apply .bzhi .W64 (g 31) (g 48)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 6) = _
      rw [hlo, bmul, badd, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, bshl _ (by decide)]
      apply BitVec.eq_of_toNat_eq
      unfold NoWrap at hnwP
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_of (by omega), toNat_of (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    let G := gOf σK env
    have hkeep : ∀ j, j ≠ 50 → j ≠ 52 → j ≠ 54 → G j = g j := fun j a b c => sv_keep (σK_none a b c)
    have G54 : G 54 = veqP m0 := L56
    have G52 : G 52 = BitVec.ofNat 64 (192 * jx) := E52
    have G50 : G 50 = veqP m0 + BitVec.ofNat 64 (192 * jx) := by
      show BinOp.apply .add .W64 (env.load 10 56 8) (offS.eval env) = _
      rw [badd, L56, E52]
    have t50 : (G 50).toNat = (veqP m0).toNat + 192 * jx := by
      unfold NoWrap at hnwP
      rw [G50, toNat_add_ofNat _ _ (by omega)]
    have hM' : Mem S inputs dst i m0 st'.data := mem_dirty hpre hS rfl hT hP.toBase hm (edgeOk2_within mq_k0.1)
    have hdf : st'.data.df = false := (hm.df).trans hP.df
    have hPh : Ph S inputs dst i m0 G st'.data :=
      hP.toPh.keep hM' hdf (fun j hj => hkeep j (by omega) (by omega) (by omega)) (hkeep 99 (by omega) (by omega) (by omega))
    have hk : Kept m0.dmem st'.data.dmem := hT.kept.trans (hm.kept_ro hT.wf)
    have hx := hxP jx hlt
    have hmapE : Mapped m0.dmem (off (veqP m0) (192 * jx)) 192 := fun t ht => by
      by_cases h96 : t < 96
      · exact X4At.mapped hx.1 t h96
      · have := X4At.mapped hx.2 (t - 96) (by omega)
        have e1 : off (off (veqP m0) (192 * jx)) 96 + BitVec.ofNat 64 (t - 96) =
            off (veqP m0) (192 * jx) + BitVec.ofNat 64 t := by
          simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]
          rw [show 192 * jx + 96 + (t - 96) = 192 * jx + t by omega]
        rwa [e1] at this
    have hBlk : Add.BlkG G := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hkeep 24 (by omega) (by omega) (by omega), hkeep 23 (by omega) (by omega) (by omega)]; exact hP.ret
      · rw [G50, G54, G52]
      · rw [hkeep 23 (by omega) (by omega) (by omega)]; exact hP.loc.1
      · rw [hkeep 21 (by omega) (by omega) (by omega), h21]; exact lcpi1_align hpre
      · rw [hkeep 26 (by omega) (by omega) (by omega), hP.chal]; exact chal_align hpre
      · rw [hkeep 30 (by omega) (by omega) (by omega), hP.t]; exact ht3
      · rw [t50]; omega
    refine .done _ ⟨G, hT.next (B := Add.k0) hm hpc (σ := σK) (p := 15) (lim := dirtyB) mq_k0.1
      (fresh_one hpre hS (c := Add.k0) (G := G) rfl rfl (by decide) (rg := 15) rfl (by decide) (by decide) hk hPh.loc
        hPh.ret ((hkeep 17 (by omega) (by omega) (by omega)).trans hA.fixed.base_eq)
        ((hkeep 5 (by omega) (by omega) (by omega)).trans (hA.fixed.regs .rdi))
        (show (Add.k0.regions G)[15]? = some (G 50, 192) from rfl) (by decide)
        ⟨by rw [G50]; unfold NoWrap at hnwP ⊢; rw [toNat_add_ofNat _ _ (by omega)]; omega,
          by rw [G50]; exact hmapE,
          by rw [G50]; exact within_sub (n := 192 * (eq.lo.size / 8)) hwP (by omega)⟩)
      (Add.blk_alias (c := Add.k0) rfl rfl hBlk st'.data)
      (Add.blk_bounds (c := Add.k0) rfl rfl hBlk.2.2.1 hBlk.2.2.2.1 hBlk.2.2.2.2.1 hBlk.2.2.2.2.2.1
        hBlk.2.2.2.2.2.2 st'.data)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) mq_k0.2 h)) .inr)
      ⟨⟨hPh, hA.fixed.of_low fun j hj => hkeep j (by omega) (by omega) (by omega),
        by show (G 31).toNat = _; rw [hkeep 31 (by omega) (by omega) (by omega)],
        by show (G 48).toNat = _; rw [hkeep 48 (by omega) (by omega) (by omega)]; exact hP.sh,
        by show (G 33).toNat = _; rw [hkeep 33 (by omega) (by omega) (by omega)]; exact hP.msg.blk,
        fun j hj => by show G (148 + j) = _; rw [hkeep (148 + j) (by omega) (by omega) (by omega)]; exact hP.msg.tot j hj,
        ?_, hY _ _ _ _ hy (hkeep 31 (by omega) (by omega) (by omega))
          (stk_leaf hpre hS rfl hT hP.loc hm (edgeOk2_within mq_k0.1)), hlt, G50⟩,
        hBlk, factsHold_F0 ?_, accInv_F0 ?_⟩⟩
    all_goals first
      | exact (hP.msg.keep (hkeep 33 (by omega) (by omega) (by omega))
          fun j _ => hkeep (100 + j) (by omega) (by omega) (by omega)).sums
      | have e : stG G 200 = stG g 200 := funext fun v => funext fun kk => funext fun jj =>
          hkeep _ (by omega) (by omega) (by omega)
        exact (congrArg groupOf e).trans hP.grp

end

end

end ProverAsm.Bus.X64.VFold
