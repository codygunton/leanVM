module

public import ProverAsm.Bus.X64.Balance.Runs.BuiltBase
import ProverAsm.Bus.X64.Balance.Runs.CapSyms
import ProverAsm.Bus.X64.Balance.LayoutsPre
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.FoldWindow.Facts
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A side's blocks as `leaf::prove_balance` reads them, and the values of the sum of their sizes

- `side_blocks`, `blocks_inputs`, `blk_words`: side `l`'s blocks in memory; their bytes are inputs; the words of one of them.
- `pwB_eval` and its like: a block's size, as each of the three loops of the sum computes it. `remS_eval`: the rest that a vector loop leaves. `add4_eval`: the sum of four lanes.
- `lsum`, `Lan4`, `Lits`: the sum of a vector register's first four lanes, the others zero, a constant vector.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Bus.X64.Balance.Decompose (push pull sideBlks sideLay sideBeta)
open ProverAsm.Model.Bus.Balance (Block)
open ProverAsm.Whir.Rec.Kit

@[expose] public section

/-- The sum of the first four lanes. -/
def lsum (x : BitVec 512) : BitVec 64 := lane64 x 0 + lane64 x 1 + lane64 x 2 + lane64 x 3
/-- The lanes after the first four are zero. -/
def Lan4 (x : BitVec 512) : Prop := ∀ j, 4 ≤ j → 64 * j < 512 → lane64 x j = 0
/-- The vector is the constant `ns`, zero after it. -/
def Lits (ns : List Nat) (x : BitVec 512) : Prop := ∀ j, 64 * j < 512 → lane64 x j = BitVec.ofNat 64 (ns.getD j 0)
/-- What a vector loop that takes `q` blocks a round leaves of `n` blocks: at least one, and at most `q`. -/
def rm (n q : Nat) : Nat := if n % q = 0 then q else n % q

end

public section

/-! ## Values -/

section
variable [Kraken.Labels] {env : Env} {v : Sym} {i n : Nat}

theorem pwB_eval (h : env.vars i = BitVec.ofNat 64 n) (hn : n ≤ 30) : (pwB i).eval env = BitVec.ofNat 64 (2 ^ n) := by
  simp only [pwB, pwS, ltC, Sym.eval, SBool.eval, h]
  obtain ⟨k, rfl⟩ : ∃ k : Fin 31, n = k := ⟨⟨n, by omega⟩, rfl⟩
  clear h hn
  revert k
  decide +kernel

theorem pwC_eval (h : env.vars i = BitVec.ofNat 64 n) (hn : n ≤ 30) : (pwC i).eval env = BitVec.ofNat 64 (2 ^ n) := by
  simp only [pwC, pwS, ltC, Sym.eval, SBool.eval, h]
  obtain ⟨k, rfl⟩ : ∃ k : Fin 31, n = k := ⟨⟨n, by omega⟩, rfl⟩
  clear h hn
  revert k
  decide +kernel

theorem pwD_eval (h : env.vars i = BitVec.ofNat 64 n) (hn : n ≤ 30) : (pwD i).eval env = BitVec.ofNat 64 (2 ^ n) := by
  simp only [pwD, b1, Sym.eval, h]
  obtain ⟨k, rfl⟩ : ∃ k : Fin 31, n = k := ⟨⟨n, by omega⟩, rfl⟩
  clear h hn
  revert k
  decide +kernel

theorem remS_eval {m : Nat} (hm : m = 15 ∨ m = 3) (h : v.eval env = BitVec.ofNat 64 n) (hn : n < 68) : (remS v m).eval env = BitVec.ofNat 64 (rm n (m + 1)) := by
  simp only [remS, Sym.eval, SBool.eval, h]
  obtain ⟨k, rfl⟩ : ∃ k : Fin 68, n = k := ⟨⟨n, hn⟩, rfl⟩
  clear h hn
  obtain rfl | rfl := hm
  all_goals
    revert k
    decide +kernel

theorem halves_eval : (halves v).eval env = v.eval env := by
  have h := capV_eval (env := { env with vars := fun _ ↦ v.eval env }) (i := 0)
  rw [capV, ite_eq_right (by decide)] at h
  simp only [Sym.eval] at h
  simp only [halves, Sym.eval]
  exact h

theorem add4_eval {f : Nat → Sym} : (add4 f).eval env = (f 0).eval env + (f 1).eval env + (f 2).eval env + (f 3).eval env := by
  simp only [add4, plus, Sym.eval, halves_eval, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq]
  generalize (f 0).eval env = a
  generalize (f 1).eval env = b
  generalize (f 2).eval env = c
  generalize (f 3).eval env = d
  bv_omega

theorem lits_ok {ns : List Nat} {x : BitVec 512} : Lits ns x ↔ VecOk env (ns.map Sym.lit) x := by
  refine forall_congr' fun j ↦ forall_congr' fun _ ↦ ?_
  have e : (vlaneAt (ns.map Sym.lit) j).eval env = BitVec.ofNat 64 (ns.getD j 0) := by
    unfold vlaneAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases ns[j]? <;> simp only [Option.map, Option.getD, Sym.eval]
  rw [e]

/-- Four lanes: their sum, and the others are zero. -/
theorem lan4_of {f : Nat → Sym} {x : BitVec 512} (h : VecOk env (lst4 f) x) : Lan4 x ∧ lsum x = (f 0).eval env + (f 1).eval env + (f 2).eval env + (f 3).eval env := by
  refine ⟨fun j hj h8 ↦ ?_, ?_⟩
  · rw [h j h8]
    unfold vlaneAt lst4
    rw [List.getD_eq_default _ _ (by simpa using hj)]
    simp only [Sym.eval]
    rfl
  · unfold lsum
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
    rfl

/-- The lanes of a register as four ghosts. -/
theorem vecOk_lanes {x : BitVec 512} (h : Lan4 x) (hg : ∀ j < 4, env.vars (i + j) = lane64 x j) : VecOk env (laneVars i) x := fun j hj ↦ by
  by_cases h4 : j < 4
  · rw [← hg j h4]
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals exact var_eval.symm
  · rw [h j (by omega) hj]
    unfold vlaneAt laneVars
    rw [List.getD_eq_default _ _ (by simpa using h4)]
    simp only [Sym.eval]
    rfl

end

/-! ## The blocks of a side -/

section
variable [Kraken.Labels] {c : Call} {l b : Nat} {d : DataMem}

omit [Kraken.Labels] in
theorem side_blocks (hd : c.a.InputsAt c.m0 d) (hl : l < 3) : BlocksAt d (sidePtr c l) (sideBlks c.a l) := match l, hl with
  | 0, _ => hd.1
  | 1, _ => hd.2.2.1
  | 2, _ => hd.2.2.2.2.1

omit [Kraken.Labels] in
theorem blk_at (hd : c.a.InputsAt c.m0 d) (hl : l < 3) (hb : b < (sideBlks c.a l).length) : BlockAt d (off (sidePtr c l) (40 * b)) (blkAt c.a l b) := by
  rw [blkAt, List.getD_eq_getElem _ _ hb]
  exact side_blocks hd hl b hb

omit [Kraken.Labels] in
/-- The five words of a block are data memory. -/
theorem blockAt_some {a : BitVec 64} {x : Block} (h : BlockAt d a x) {j : Nat} (hj : j < 40) : (d.get? (a + BitVec.ofNat 64 j)).isSome := by
  obtain ⟨⟨p, ⟨cap, h0, h1, h2, -⟩, -⟩, h3, h4⟩ := h
  have key : ∀ {o v : Nat}, UsizeAt d (off a o) v → o ≤ j → j < o + 8 → (d.get? (a + BitVec.ofNat 64 j)).isSome := fun {o v} h ho h8 ↦ by
    have := ProverAsm.Bus.X64.FoldWindow.usize_some h (i := j - o) (by omega)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show o + (j - o) = j by omega] at this
  obtain h | h | h | h | h : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) ∨ (24 ≤ j ∧ j < 32) ∨ 32 ≤ j := by omega
  · exact key (o := 0) (by rw [off_zero]; exact h0) (Nat.zero_le _) h
  · exact key h1 h.1 h.2
  · exact key h2 h.1 h.2
  · exact key h3 h.1 h.2
  · exact key h4 h hj

/-- **The blocks' bytes are inputs.** -/
theorem blk_inputs (hE : AtEntry c) (hl : l < 3) {j : Nat} (hj : j < 40 * (sideBlks c.a l).length) : c.a.inputs (sidePtr c l + BitVec.ofNat 64 j) :=
  inputs_mem hE.call.inputs.stable fun d hd ↦ by
    have := blockAt_some (blk_at hd hl (b := j / 40) (by omega)) (j := j % 40) (by omega)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 40 * (j / 40) + j % 40 = j by omega] at this

theorem side_wrap (hE : AtEntry c) (hl : l < 3) : NoWrap (sidePtr c l) (40 * (sideBlks c.a l).length) := by
  have := ProverAsm.Bus.X64.Balance.side_nw hE.call.inputs hl
  match l, hl with
  | 0, _ => exact this
  | 1, _ => exact this
  | 2, _ => exact this

/-- **Some bytes of the blocks**, as a walk reads them. -/
theorem blk_seen {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {m : MachineData} {δ : Nat} (hE : AtEntry c) (hb : Body c σ' lines own δ m) (hS : 2456 + δ ≤ c.S) (hl : l < 3) {o n : Nat} (h0 : 0 < n) (hn : o + n ≤ 40 * (sideBlks c.a l).length) :
    RoSeen c σ' own m (off (sidePtr c l) o, n) := by
  have hw := side_wrap hE hl
  unfold NoWrap at hw
  have e : (off (sidePtr c l) o).toNat = (sidePtr c l).toNat + o := toNat_add_ofNat _ _ (by omega)
  refine hb.inp hE hS h0 (by unfold NoWrap; show (off (sidePtr c l) o).toNat + n ≤ _; omega) fun q hq ↦ ?_
  obtain ⟨i, hi, rfl⟩ := exists_off hq
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact blk_inputs hE hl (by simp only at hi; omega)

/-- Where the coordinates of block `b` of side `l` are. -/
@[expose] def coordPtr (c : Call) (l b : Nat) : BitVec 64 := BitVec.ofNat 64 (wordOf c.m0.dmem (off (off (sidePtr c l) (40 * b)) 8) 8)

/-- **A block's words and its coordinates**, where the inputs are as at the entry. -/
theorem blk_data (hE : AtEntry c) (hl : l < 3) (hb : b < (sideBlks c.a l).length) (ha : ∀ q, c.a.inputs q → d.get? q = c.m0.dmem.get? q) :
    UsizeAt d (off (off (sidePtr c l) (40 * b)) 8) (coordPtr c l b).toNat ∧ UsizeAt d (off (off (sidePtr c l) (40 * b)) 16) (blkAt c.a l b).coords.length ∧ UsizeAt d (off (off (sidePtr c l) (40 * b)) 24) (blkAt c.a l b).kappa ∧
      UsizeAt d (off (off (sidePtr c l) (40 * b)) 32) (blkAt c.a l b).rows ∧ NoWrap (coordPtr c l b) (32 * (blkAt c.a l b).coords.length) ∧ CoordsAt d (coordPtr c l b) (blkAt c.a l b).coords := by
  obtain ⟨⟨p, ⟨cap, h0, h1, h2, -⟩, hw, hc⟩, h3, h4⟩ := blk_at (hE.call.inputs.stable d ha) hl hb
  have e : p = coordPtr c l b := by
    have e1 : Eqs d c.m0.dmem (off (off (sidePtr c l) (40 * b)) 8) 8 := fun i hi ↦ by
      rw [off_add, off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (ha _ (blk_inputs hE hl (by omega))).symm
    have := (ProverAsm.Bus.X64.wordAt_of_usizeAt (e1.usize h1)).2
    rw [coordPtr, this, ofNat_ptr]
  subst e
  exact ⟨h1, h2, h3, h4, hw, hc⟩

omit [Kraken.Labels] in
/-- Coordinate `i` of a list of them. -/
theorem blk_coords_get : ∀ {cs : List ProverAsm.Model.Bus.Balance.Coord} {p : BitVec 64} {i : Nat} (h : i < cs.length), CoordsAt d p cs → CoordAt d (off p (32 * i)) cs[i]
  | _ :: _, p, 0, _, h => by rw [Nat.mul_zero, off_zero]; exact h.1
  | _ :: cs, p, i + 1, hi, h => by
    have := blk_coords_get (cs := cs) (i := i) (Nat.lt_of_succ_lt_succ hi) h.2
    rwa [off_add, show 32 + 32 * i = 32 * (i + 1) by omega] at this

end

end

end ProverAsm.Bus.X64.Balance.CutState
