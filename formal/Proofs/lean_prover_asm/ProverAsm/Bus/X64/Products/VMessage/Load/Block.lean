module

public import ProverAsm.Bus.X64.Products.VMessage.Load.StepsState
public meta import ProverAsm.Bus.X64.Products.VMessage.Load.WalksState
import ProverAsm.Heavy

/-!
# `vertical::message`'s task: the block current, to the `add_message` block

`k_step`: from `bk` (the block current, the message `m`) the `eq` factors' index `j mod 2^shift` in
range goes to the block's entry `k0` with `Qk` (the `eq` factors at RAX + RCX, `LoadsOk`);
`panic_bounds_check` never (`LoFits`). `QKeep` of `Qk` lets the block run (`block_spec`).
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.ProductsInto (badd)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk lwk_eq)
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

@[expose] public section

/-- The `eq` factors' `F192x8`s' buffer, from the `SplitEq`'s header. -/
def eqP (m0 : MachineData) : BitVec 64 := word m0.dmem (off (envW m0 1) 56)

/-- The shift, `loBits - 3`. -/
def shiftOf (eq : SplitEq) : Nat := eq.loBits - 3

/-- The `eq` factors of group `j`. -/
def eqF (eq : SplitEq) (j : Nat) : Fin 8 → E := eq.lo8 (j % 2 ^ shiftOf eq)

/-- The facts at the block's entry: `Bs`, the frame's ghosts, `LoopQ` of group `j` and message `m`,
the shift (ghost 32), the `eq` factors at RAX + RCX (ghost 35). -/
def Qk [Host] (S : Nat) (values : Array E) (ones : List (Nat × Nat)) (eq : SplitEq) (task : Nat)
    (m0 : MachineData) (j : Nat) (m : Vertical.Message) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Bs S m0 g d ∧ Fixed m0 48 g ∧ LoopQ values ones eq task m0 j m g ∧ (g 32).toNat = shiftOf eq ∧
    j % 2 ^ shiftOf eq < eq.lo.size / 8 ∧ g 35 = eqP m0 + BitVec.ofNat 64 (192 * (j % 2 ^ shiftOf eq))

end

sym_walk wKk := run code jt gcuts bk.i bk.S

public section

theorem eK : edgeOk2 σK bk k0 8 wKk.S1 dirtyB = true ∧ (bk.dirty ++ dirtyB).all (covered σK [] bk k0) = true := by
  heavy_decide

theorem accFacts_F0 (f : Fact At) (hf : ∀ as m i, f ≠ .lim as m i) : ghostOf F0 f = ghostOf accFacts f := by
  unfold ghostOf F0
  rw [List.find?_append]
  have : grpFacts.find? (·.2 == f) = none := by
    rw [List.find?_eq_none]
    intro q hq
    simp only [grpFacts, List.mem_flatMap, List.mem_map, List.mem_range] at hq
    obtain ⟨s, -, i, -, rfl⟩ := hq
    simp only [beq_iff_eq]
    exact fun e => hf _ _ _ e.symm
  rw [this, Option.none_or]

theorem accInv_F0 {g : Nat → BitVec 64} {S : Nat → E} (h : AccInv accFacts g S) : AccInv F0 g S := by
  intro k hk c hc
  have e : ∀ q, ghostOf F0 (.acc k c q) = ghostOf accFacts (.acc k c q) := fun q =>
    accFacts_F0 _ (fun _ _ _ e => by cases e)
  obtain ⟨j0, j1, j2, j3, e0, e1, e2, e3, hv⟩ := h k hk c hc
  exact ⟨j0, j1, j2, j3, (e 0).trans e0, (e 1).trans e1, (e 2).trans e2, (e 3).trans e3, hv⟩

theorem factsHold_F0 {G : Vertical.Group} {e : Fin 8 → E} {g : Nat → BitVec 64} (hs : Slots G g) :
    FactsHold (arith 8 G e) F0 g := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · simp only [grpFacts, List.mem_flatMap, List.mem_map, List.mem_range] at hq
    obtain ⟨s, hs48, i, hi, rfl⟩ := hq
    show g (100 + 4 * s + i) = xsD _ (lims (arith 8 G e) [.grp (s / 6) (s % 6 / 3)] (s % 3) i)
    rw [hs s hs48 i hi]
    simp [lims, xsD, Lf.val, arith, atVal]
  · simp only [accFacts, List.mem_map, List.mem_range] at hq
    obtain ⟨n, -, rfl⟩ := hq
    trivial

section
variable [Host] {rt : Runtime} {S : Nat} {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq}
  {task : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

/-- **The `SplitEq`'s `eq` factors** at the entry. -/
theorem eq8_facts (hpre : VMessagePre rt S values ones eq task inp m0) :
    PtrAt m0.dmem (off (envW m0 1) 56) (eqP m0) ∧ UsizeAt m0.dmem (off (envW m0 1) 64) (eq.lo.size / 8) ∧
      UsizeAt m0.dmem (off (envW m0 1) 72) eq.loBits ∧
      NoWrap (eqP m0) (192 * (eq.lo.size / 8)) ∧ (eqP m0).toNat % 32 = 0 ∧
      Within inp (eqP m0) (192 * (eq.lo.size / 8)) ∧
      ∀ i < eq.lo.size / 8, X8At m0.dmem (off (eqP m0) (192 * i)) fun q ↦ eq.lo.getD (8 * i + q) 0 := by
  obtain ⟨g, e, op, vp, -, he, -, -, -, -, -, -, -, hsp, -, -, -, -, -, -⟩ := env_m0 hpre
  have h1 : envW m0 1 = e := ProverAsm.Bus.X64.FoldWindow.ptr_word he
  obtain ⟨⟨⟨-, -, h72⟩, -, -⟩, -, p, ⟨cap, -, h56, h64, -⟩, hnw, hal, hw, hx⟩ := hsp
  have hp : eqP m0 = p := by
    rw [eqP, h1, show off e 56 = off (off e 48) 8 by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact ProverAsm.Bus.X64.FoldWindow.ptr_word h56
  rw [hp, h1]
  refine ⟨by rw [show off e 56 = off (off e 48) 8 by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]]; exact h56,
    by rw [show off e 64 = off (off e 48) 16 by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]]; exact h64,
    h72, hnw, hal, hw, hx⟩

/-- **`Qk` survives a step of the block.** -/
theorem qkeep (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S) {j : Nat}
    {m : Vertical.Message} : QKeep k (Qk S values ones eq task m0 j m) := by
  rintro g g' d d' hl hso hdf ⟨hB, hf, hQ, h32, hlt, h35⟩
  have hf' : Fixed m0 48 g' := hf.of_low fun i hi => hl i (by omega)
  refine ⟨⟨by rw [hdf]; exact hB.df, hB.mem.trans hso |>.mono fun a h => h.elim id fun h =>
      lim_wr hpre hS (A := k0) rfl hB hf (lim := dirtyB) (by decide) h,
    by rw [hl 21 (by omega)]; exact hB.loc, by rw [hl 22 (by omega), hl 21 (by omega)]; exact hB.ret,
    by rw [hl 18 (by omega)]; exact hB.got, by rw [hl 19 (by omega)]; exact hB.tab,
    by rw [hl 20 (by omega)]; exact hB.one⟩, hf',
    hQ.keep (fun i hi => hl i (by omega)) (fun i hi => hl _ (by omega)),
    by rw [hl 32 (by omega)]; exact h32, hlt, by rw [hl 35 (by omega)]; exact h35⟩

/-- **The `eq` factors' words** at the block's entry are `eqF`'s limbs. -/
theorem loadsOk (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 48 ≤ S) {j : Nat}
    {m : Vertical.Message} {G : Vertical.Group} : LoadsOk k (Qk S values ones eq task m0 j m) G (eqF eq j) := by
  rintro g d ⟨hB, -, -, -, hlt, h35⟩ r o q hq
  obtain ⟨-, -, -, hnw, -, hw, hx⟩ := eq8_facts hpre
  simp only [arith] at hq
  split at hq
  · rename_i hc
    obtain ⟨rfl, ho, h8⟩ := hc
    cases hq
    obtain ⟨h0, h1⟩ := hx (j % 2 ^ shiftOf eq) hlt
    have hb8 : (k0.envAt k g d).base 8 = g 35 :=
      Env.base_eq (show (k0.envAt k g d).regions[8]? = some (g 35, 192) from rfl)
    have hm : o % 96 / 32 < 3 := by omega
    have hi : o % 32 / 8 < 4 := by omega
    have hv : (arith 8 G (eqF eq j)).val (.eq (o / 96)) (o % 32 / 8) =
        eq.lo.getD (8 * (j % 2 ^ shiftOf eq) + (4 * (o / 96) + o % 32 / 8)) 0 := by
      show lane8 (eqF eq j) (o / 96) (o % 32 / 8) = _
      simp only [lane8, show 4 * (o / 96) + o % 32 / 8 < 8 by omega, dite_true, eqF, SplitEq.lo8]
    rw [hv]
    apply ProverAsm.Bus.X64.ProductsInto.Kernel.load_of_byteOf
    intro t ht
    have hin : inp (g 35 + BitVec.ofNat 64 (o + t)) := by
      have := hw (192 * (j % 2 ^ shiftOf eq) + (o + t)) (by omega)
      simp only [off] at this
      rwa [h35, addr_add]
    rw [show (k0.envAt k g d).mem0 = d.dmem from rfl, hb8, hB.mem _ (inp_not_wr hpre hS hin), h35, addr_add]
    rcases (show o / 96 = 0 ∨ o / 96 = 1 by omega) with e | e
    · have := x4At_byte h0 hm hi ht
      simp only [off] at this
      rw [addr_add, show 192 * (j % 2 ^ shiftOf eq) + (32 * (o % 96 / 32) + 8 * (o % 32 / 8) + t) =
        192 * (j % 2 ^ shiftOf eq) + (o + t) by omega] at this
      rw [this, e, Nat.mul_zero, Nat.zero_add]
    · have := x4At_byte h1 hm hi ht
      simp only [off] at this
      rw [addr_add, addr_add, show 192 * (j % 2 ^ shiftOf eq) + (96 + (32 * (o % 96 / 32) + 8 * (o % 32 / 8) + t)) =
        192 * (j % 2 ^ shiftOf eq) + (o + t) by omega] at this
      rw [this, e, Nat.mul_one]
  · cases hq

end

end

end ProverAsm.Bus.X64.Products.VMessage
