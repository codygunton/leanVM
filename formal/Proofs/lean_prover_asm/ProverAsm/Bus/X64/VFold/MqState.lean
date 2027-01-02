module

public import ProverAsm.Bus.X64.VFold.FlState
public import ProverAsm.Bus.X64.VFold.Done
public import ProverAsm.Witness.X64.Tramp.Run.Kit
public meta import ProverAsm.Bus.X64.VFold.Add.Cuts

/-!
# `vertical::fold`'s task: from the message's block to the `add_message` block: what its walks start from

The definitions and facts of `Mq` that do not mention its walks, so that the modules after it need
not wait for them.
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

/-- `mq` with the reduction table's words (`Add.tabW`), which the block's cuts know. -/
def mqT : Cut2 := { mq with words := mq.words ++ Add.tabW }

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
def Qk [Host] (S : Nat) (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq)
    (dst : Fin 3 → BitVec 64) (i : Nat) (m0 : MachineData) (n : Nat)
    (Y : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Ph S inputs dst i m0 g d ∧ Fixed m0 48 g ∧ (g 31).toNat = n ∧ (g 48).toNat = shOf eq ∧
    (g 33).toNat = (vpreM inputs r eq i n).block ∧
    (∀ j (h : j < 12), g (148 + j) = lwk (j % 3) ((vpreM inputs r eq i n).total ⟨j / 3, by omega⟩)) ∧
    groupOf (stG g 200) = vFold inputs r (task inputs i).1 n ∧ Y g d ∧
    n % 2 ^ shOf eq < eq.lo.size / 8 ∧ g 50 = veqP m0 + BitVec.ofNat 64 (192 * (n % 2 ^ shOf eq))

end

public section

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

end

end

end ProverAsm.Bus.X64.VFold
