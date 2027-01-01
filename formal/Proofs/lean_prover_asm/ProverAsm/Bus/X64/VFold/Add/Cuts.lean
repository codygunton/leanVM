module

public import ProverAsm.Bus.X64.VFold.Cuts
public import ProverAsm.Bus.X64.VFold.Local
public import ProverAsm.Bus.X64.Products.VMessage.Cuts
public import ProverAsm.Bus.X64.Products.Closure.KitBlock

/-!
# `vertical::fold`'s task: the `add_message` block's frame

From `k0` (directive 1065, `lo8`'s entry at RAX + RCX) to the message added (`ms`, directive 2863),
the task adds the folded group (`outW`, ghosts `200 + 4 s + i` its slot `s`'s lane `i`) to the
message at 3232 (ghosts `100 + n`, accumulator word `n`) under the `eq` factors (region 15): the
two halves of `Message::add`, as in `vertical::message`'s block (`VMessage.formula`). The block's
cuts (`mkB`) share the loop's regions with the `eq` factors, its registers but RAX + RCX the
factors' address, the loop's words but the message, the group's indices and the reduction table's
words (`tabW`); the message's accumulators are the block's.

`blkCtx`: the block's frame for the kit's steps (`Closure.bstepKG`, `Closure.bstepNG`), its ghosts
below 400 the same at each cut, their relations `BlkG`.
-/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith arith_ok)
open ProverAsm.Bus.X64.ProductsInto.Kernel (add64)

@[expose] public section

/-- The reduction table `.LCPI400_1`'s words (region 6). -/
def tabW : List Write :=
  [⟨6, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨6, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩,
    ⟨6, 16, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨6, 24, 8, .lit ProverAsm.Field.Lanes.tab1⟩]

/-- The block's registers: the shift (ghost 48), the group (31), the `eq` factors' buffer (54) and
offset (52). -/
def blkRegs : List (Reg64 × Sym) := [(.rbx, .var 48), (.r12, .var 31), (.rax, .var 54), (.rcx, .var 52)]

/-- The block's regions: the loop's, the `eq` factors (region 15, ghost 50, 192 bytes). -/
def blkRs : List (Nat × Nat) := loopRs ++ [(50, 192)]

/-- The block's aliases: the return slot, the `eq` factors at RAX + RCX. -/
def blkAl : List (Sym × Nat × Int) := [(.ptr 8 (-8), 9, 0), (.bin .add .W64 (.var 54) (.var 52), 15, 0)]

/-- The block's bounds: the loop's, the `eq` factors 32-aligned. -/
def blkBd : List (Sym × Nat) := alignB ++ [alignFact 11 32, alignFact 11 16, (.var 30, 3)] ++ [alignFact 15 32]

/-- A cut of the block at `i`: the vector registers `vr` and the words `ws` of the local area. -/
def mkB (i : Nat) (vr : List (RegMm × List Sym)) (ws : List Write) : Cut2 :=
  { mk i [(50, 192)] blkRegs [] [(.bin .add .W64 (.var 54) (.var 52), 15, 0)] 0 true [alignFact 15 32] with
    vregs := vr, words := loopW0 ++ grpW ++ tabW ++ ws }

/-- **The block's entry** (directive 1065): the folded group at 1664, the message at 3232. -/
def k0 : Cut2 := mkB 1065 [] (outW ++ msgW)

/-- A vector register whose lanes are ghosts `g` to `g + 3`. -/
def vg (r : RegMm) (g : Nat) : RegMm × List Sym := (r, (List.range 4).map fun j => .var (g + j))

/-- The checks' arithmetic: `add_message`'s with the `eq` factors at region 15, its values zero. -/
def Rz : Arith At := arith 15 (fun _ _ => 0) (fun _ => 0)

/-- The group's facts: lane `i` of slot `s` (ghost `200 + 4 s + i`) is limb `s % 3` of lane `i` of
vector `s / 6` of half `s % 6 / 3`. -/
def grpFacts : List (Nat × Fact At) := (List.range 48).flatMap fun s => (List.range 4).map fun i =>
  (200 + 4 * s + i, .lim [.grp (s / 6) (s % 6 / 3)] (s % 3) i)

/-- The accumulators' facts: word `n` (ghost `100 + n`) is word `n % 4` of coefficient `n % 12 / 4`
of `n / 12`. -/
def accFacts : List (Nat × Fact At) :=
  (List.range 48).map fun n => (100 + n, .acc (n / 12) (n % 12 / 4) (n % 4))

/-- The block's entry's facts. -/
def F0 : List (Nat × Fact At) := grpFacts ++ accFacts

/-- The ghosts' relations at the block's cuts: the return slot below the local area, the `eq`
factors at RAX + RCX; the local area 64-aligned, the table, the challenge and the `eq` factors
32-aligned; the tree below 3. -/
def BlkG (g : Nat → BitVec 64) : Prop :=
  g 24 = g 23 - BitVec.ofNat 64 8 ∧ g 50 = g 54 + g 52 ∧ (g 23).toNat % 64 = 0 ∧ (g 21).toNat % 32 = 0 ∧
    (g 26).toNat % 32 = 0 ∧ (g 30).toNat < 3 ∧ (g 50).toNat % 32 = 0

end

public section

theorem mkB_rs (i : Nat) (vr : List (RegMm × List Sym)) (ws : List Write) : (mkB i vr ws).rs = blkRs := rfl
theorem mkB_al (i : Nat) (vr : List (RegMm × List Sym)) (ws : List Write) : (mkB i vr ws).aliases = blkAl := rfl
theorem mkB_bd (i : Nat) (vr : List (RegMm × List Sym)) (ws : List Write) : (mkB i vr ws).bounds = blkBd := rfl
theorem mkB_dirty (i : Nat) (vr : List (RegMm × List Sym)) (ws : List Write) :
    (mkB i vr ws).dirty = dirtyB := rfl

/-- The checks read no value of the arithmetic. -/
theorem factsOk_arith (G : ProverAsm.Model.Gkr.Vertical.Group) (e : Fin 8 → E)
    (σ : List (Nat × Sym)) (F F' : List (Nat × Fact At)) (spec : Nat → Nat → Nat → List (TermD (Lf At))) :
    factsOk (arith 15 G e) σ F F' spec = factsOk Rz σ F F' spec := rfl

/-- The accumulators' terms read no value of the arithmetic. -/
theorem mulSumSpec_arith (G : ProverAsm.Model.Gkr.Vertical.Group) (e : Fin 8 → E)
    (f : Nat → List (List At × List At)) : mulSumSpec (arith 15 G e) f = mulSumSpec Rz f := rfl

section
variable [Host] {k : Nat}

/-- Region `r` of a cut whose regions' ghosts are the block's (their sizes any). -/
theorem blk_base {c : Cut2} (hc : c.rs.map Prod.fst = blkRs.map Prod.fst) (g : Nat → BitVec 64)
    (d : MachineData) {r : Nat} {p : Nat × Nat} (hr : blkRs[r]? = some p) :
    (c.envAt k g d).base r = g p.1 := by
  have h1 : (c.rs.map Prod.fst)[r]? = some p.1 := by rw [hc, List.getElem?_map, hr]; rfl
  rw [List.getElem?_map] at h1
  cases hq : c.rs[r]? with
  | none => simp [hq] at h1
  | some q =>
    have e : q.1 = p.1 := by simpa [hq] using h1
    rw [← e]
    exact Env.base_eq (show (c.regions g)[r]? = some (g q.1, q.2) by rw [Cut.regions_get, hq]; rfl)

/-- The block cuts' aliases. -/
theorem blk_alias {c : Cut2} (hc' : c.rs = blkRs) (ha : c.aliases = blkAl) {g : Nat → BitVec 64}
    (hg : BlkG g) (d : MachineData) :
    ∀ q ∈ c.aliases, q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hc : c.rs.map Prod.fst = blkRs.map Prod.fst := by rw [hc']
  obtain ⟨h24, h50, -⟩ := hg
  intro q hq
  rw [ha] at hq
  simp only [blkAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show (c.envAt k g d).base 8 + BitVec.ofInt 64 (-8) = (c.envAt k g d).base 9 + BitVec.ofInt 64 0
    rw [blk_base hc g d (p := (23, 8768)) rfl, blk_base hc g d (p := (24, 8)) rfl, h24,
      show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide, BitVec.sub_eq_add_neg,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show BinOp.apply .add .W64 (g 54) (g 52) = (c.envAt k g d).base 15 + BitVec.ofInt 64 0
    rw [add64, blk_base hc g d (p := (50, 192)) rfl, h50, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]

/-- The bounds `blkBd` at a cut whose regions' ghosts are the block's: the local area 64-aligned,
the table, the challenge and region 15 32-aligned, the tree below 3. -/
theorem blk_bounds {c : Cut2} (hc : c.rs.map Prod.fst = blkRs.map Prod.fst) (hb : c.bounds = blkBd)
    {g : Nat → BitVec 64} (h23 : (g 23).toNat % 64 = 0) (h21 : (g 21).toNat % 32 = 0)
    (h26 : (g 26).toNat % 32 = 0) (h30 : (g 30).toNat < 3) (h50 : (g 50).toNat % 32 = 0) (d : MachineData) :
    ∀ q ∈ c.bounds, (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  have hal : ∀ (r j sz n : Nat), blkRs[r]? = some (j, sz) → (g j).toNat % 2 ^ n = 0 → n ≤ 6 →
      ((Sym.bin .and .W64 (.ptr r 0) (.lit (2 ^ n - 1))).eval (c.envAt k g d)).toNat < 1 :=
    fun r j sz n hr hbn hn => by
      show (BinOp.apply .and .W64 ((c.envAt k g d).base r + BitVec.ofInt 64 0)
        (BitVec.ofNat 64 (2 ^ n - 1))).toNat < 1
      rw [blk_base hc g d hr]
      simp only [BinOp.apply, low, ext, BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.setWidth_eq]
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        have : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega); omega),
        Nat.and_two_pow_sub_one_eq_mod]
      omega
  intro q hq
  rw [hb] at hq
  simp only [blkBd, alignB, alignFact, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hal 8 23 8768 6 rfl h23 le_rfl
  · exact hal 8 23 8768 5 rfl (by omega) (by omega)
  · exact hal 8 23 8768 4 rfl (by omega) (by omega)
  · exact hal 6 21 32 5 rfl h21 (by omega)
  · exact hal 6 21 32 4 rfl (by omega) (by omega)
  · exact hal 11 26 192 5 rfl h26 (by omega)
  · exact hal 11 26 192 4 rfl (by omega) (by omega)
  · exact h30
  · exact hal 15 50 192 5 rfl h50 (by omega)

/-- **The block's frame.** -/
@[expose] def blkCtx : BlkCtx k where
  rs := blkRs
  dirty := dirtyB
  al := blkAl
  bd := blkBd
  low := 400
  Gh := BlkG
  c0 := k0
  c0_rs := rfl
  rs_low := by decide
  gh_keep := fun g g' h hg => by
    obtain ⟨a, b, c, d, e, f, i⟩ := hg
    simp only [BlkG, h 24 (by decide), h 23 (by decide), h 50 (by decide), h 54 (by decide),
      h 52 (by decide), h 21 (by decide), h 26 (by decide), h 30 (by decide)]
    exact ⟨a, b, c, d, e, f, i⟩
  al_ok := fun _ hc ha g d hg => blk_alias hc ha hg d
  bd_ok := fun _ hc hb g d hg => blk_bounds (by rw [hc]) hb hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1
    hg.2.2.2.2.2.1 hg.2.2.2.2.2.2 d

end

end

end ProverAsm.Bus.X64.VFold.Add
