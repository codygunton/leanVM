module

public import ProverAsm.Layout.FillJob.Keccak.BlockWalks
public import Elf.X64.Sym.Cfg.EdgeFast

/-!
# `KECCAK`'s block closure: what the groups' leaves are

`GrOk q`, `M1Ok q` and `AOk q` say what the leaves of the walks from the group's cuts `cGr q`, `cM1 q` and `cA q` are
(`Keccak.BlockWalksK0`, `BlockWalksK1`). `AOkF` is `AOk` for the kernel: each lane written back by one search
(`overlapK`), in place of one a byte, and the edges by `edgeOkF 18`; `chkA_of_F` gives `AOk` back.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf svKeep svIs)

set_option Elab.async false

@[expose] public section

/-- The ghosts past the gather that every cut keeps: `keepL` and `PostW`'s. -/
def postKeep : List Nat := keepL ++ [1006, 1007, 1040, 1043, 1117, 107]

/-- The groups' count, as `cC1` computes it in RBX: `n & 60`, 32 bits. -/
def grSym : Sym := .bin .and .W32 (.un .trunc .W32 (.var 1006)) (.lit 60)

/-- The ghosts the groups keep: `postKeep` and R14's, the groups' states `4 ⌊n/4⌋`. -/
def grKeep : List Nat := postKeep ++ [114]

/-- **`cGr q`'s leaf**: the call of `memset` on the 4-way lanes (`1760(%rsp)`, 800 bytes) to `cM1 q`, RBX and R14
kept. -/
def GrOk (q : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf =>
    lf.stop == .callAt (.load 4 0 8) 418 &&
      callOk2 (cσ cRes (cGr q) (cM1 q) lf.S) cRes [] (cGr q) (cM1 q) (pOf edgeCap (cGr q) (cM1 q)) lf.S dirtyAll
        [(0, 1768, 2568)] [] &&
      decide ((cM1 q).rs.length ≤ pOf edgeCap (cGr q) (cM1 q)) &&
      svKeep (cσ cRes (cGr q) (cM1 q) lf.S) (grKeep ++ [101]) &&
      lf.S.reg .rdi == some (.ptr 0 1768) && lf.S.reg .rsi == some (.lit 0) && lf.S.reg .rdx == some (.lit 800) &&
      lf.S.reg .rsp == some (.ptr 0 0) && writesWithin lf.S [(0, 0, 8)] && shape.frameOkF true lf.S

/-! ## The groups: the gather into the 4-way lanes, and the scatter back -/

/-- Lane `i` of state `j` of group `q`: its word in the permuted states, region 0's `10000 + 800 q + 200 j + 8 i`. -/
def grLane (q j i : Nat) : Sym := .load 0 (10000 + 800 * q + 200 * j + 8 * i) 8

/-- The parity of column `x` of state `j` of group `q`, as the gather computes it. -/
def grPar (q j x : Nat) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (grLane q j (x + 5)) (grLane q j x))
    (.bin .xor .W64 (grLane q j (x + 10)) (grLane q j (x + 15)))) (grLane q j (x + 20))

/-- Lane `j` of location `L` in a walk's state is `v`: its frame slot's word (region 0's `o + 8 + 8 j`, the slot
`o(%rsp)`) or its register's lane. -/
def locHas (S : SState) (L : ProverAsm.Keccak.X64.Loc) (j : Nat) (v : Sym) : Bool :=
  match L with
  | .slot o => (List.range 8).all fun u => findWrite 0 (o + 8 + 8 * j + u) S.mem == some (v, u)
  | .reg r => vlaneAt ((S.vreg r).getD []) j == v

/-- **`cM1 q`'s leaf**: at the 4-way Keccak-f's head (`permOff`), RAX `8`, RCX the round constants, RSP the frame's
`8`, RBX and R14 kept, R12 the group's states; lane `i` of state `j` at `inLoc[i]`, the column parities in `parReg`;
the
gather writes the loop's slots and the 4-way lanes. -/
def M1Ok (q : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf => lf.stop == .at 502 &&
    lf.S.reg .rax == some (.lit 8) && lf.S.reg .rcx == some (.label ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.142") &&
    lf.S.reg .rsp == some (.ptr 0 8) && lf.S.reg .rbx == some (.var 101) && lf.S.reg .rbp == some (.var 107) &&
    lf.S.reg .r14 == some (.var 114) &&
    lf.S.reg .r12 == some (.ptr 0 (10000 + 800 * q)) &&
    (List.finRange 25).all (fun i => (List.range 4).all fun j => locHas lf.S inLoc[i] j (grLane q j i)) &&
    (List.finRange 5).all (fun x => (List.range 4).all fun j =>
      vlaneAt ((lf.S.vreg parReg[x]).getD []) j == grPar q j x) &&
    writesWithin lf.S [(0, 72, 296), (0, 360, 552), (0, 680, 904), (0, 1768, 2568)] && shape.frameOkF true lf.S

/-- Lane `j` of location `L` at `cA`: its slot's word, or its register's lane. -/
def aSym (L : ProverAsm.Keccak.X64.Loc) (j : Nat) : Sym :=
  match L with
  | .slot o => .load 0 (o + 8 + 8 * j) 8
  | .reg r => .vreg r j

/-- `cA`'s test: RBX less four is not zero (another group). -/
def aCond : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551612) (.var 101)) (.lit 0))

/-- **`cA q`'s leaves**: each writes lane `i` of state `4 q + j` back from `inLoc[i]` (and the 4-way lanes), RBX less
four, R14 kept; to the next group's head (none from group 7) or to `cR`. -/
def AOk (q : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf =>
    (List.finRange 25).all (fun i => (List.range 4).all fun j => (List.range 8).all fun u =>
      findWrite 0 (10000 + 800 * q + 200 * j + 8 * i + u) lf.S.mem == some (aSym inLoc[i] j, u)) &&
    (writesWithin lf.S [(0, 1768, 2568), (0, 10000 + 800 * q, 10800 + 800 * q)] && shape.frameOkF true lf.S) &&
    ((lf.stop == .at 412 && lf.conds == [(aCond, true)] &&
      (decide (q = 7) ||
        edgeOk2 (kσ (cA q) (cGr (q + 1)) lf.S) (cA q) (cGr (q + 1)) (pOf edgeCap (cA q) (cGr (q + 1))) lf.S dirtyAll &&
        svKeep (kσ (cA q) (cGr (q + 1)) lf.S) grKeep &&
        svIs (kσ (cA q) (cGr (q + 1)) lf.S) [(101, .bin .add .W64 (.lit 18446744073709551612) (.var 101))])) ||
     (lf.stop == .at 1003 && lf.conds == [(aCond, false)] &&
        edgeOk2 (kσ (cA q) cR lf.S) (cA q) cR (pOf edgeCap (cA q) cR) lf.S dirtyAll && svKeep (kσ
            (cA q) cR lf.S) grKeep))

/-- `AOk` with one search a lane and the edges by `edgeOkF 18`. -/
noncomputable def AOkF (q : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf =>
    (List.finRange 25).all (fun i => (List.range 4).all fun j =>
      match overlapK 0 (10000 + 800 * q + 200 * j + 8 * i) 8 lf.S.mem with
      | some w => Nat.beq w.off (10000 + 800 * q + 200 * j + 8 * i) && Nat.ble 8 w.n && w.v == aSym inLoc[i] j
      | none => false) &&
    (writesWithin lf.S [(0, 1768, 2568), (0, 10000 + 800 * q, 10800 + 800 * q)] && shape.frameOkF true lf.S) &&
    ((lf.stop == .at 412 && lf.conds == [(aCond, true)] &&
      (decide (q = 7) ||
        edgeOkF 18 (kσ (cA q) (cGr (q + 1)) lf.S) (cA q) (cGr (q + 1)) (pOf edgeCap (cA q) (cGr
            (q + 1))) lf.S dirtyAll &&
        svKeep (kσ (cA q) (cGr (q + 1)) lf.S) grKeep &&
        svIs (kσ (cA q) (cGr (q + 1)) lf.S) [(101, .bin .add .W64 (.lit 18446744073709551612) (.var 101))])) ||
     (lf.stop == .at 1003 && lf.conds == [(aCond, false)] &&
        edgeOkF 18 (kσ (cA q) cR lf.S) (cA q) cR (pOf edgeCap (cA q) cR) lf.S dirtyAll && svKeep (kσ
            (cA q) cR lf.S) grKeep))

theorem chkA_of_F {q : Nat} {lv : List Leaf} (h : AOkF q lv = true) : AOk q lv = true := by
  unfold AOkF at h
  unfold AOk
  refine List.all_eq_true.mpr fun lf hl => ?_
  have h := List.all_eq_true.mp h lf hl
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨List.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun j hj => List.all_eq_true.mpr fun u hu => ?_, h2⟩,
      ?_⟩
  · have hw := List.all_eq_true.mp (List.all_eq_true.mp h1 i hi) j hj
    rw [List.mem_range] at hu
    split at hw
    · rename_i w hq
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, beq_iff_eq] at hw
      obtain ⟨⟨hoff, hn⟩, hv⟩ := hw
      rw [overlapK_eq] at hq
      rw [findWrite_some hq (by omega) (by omega) (by omega), hv, hoff, Nat.add_sub_cancel_left]
      exact beq_self_eq_true _
    · cases hw
  · rcases h3 with ⟨hs, h7 | ⟨⟨he, hk⟩, hi⟩⟩ | ⟨⟨hs, he⟩, hk⟩
    · exact .inl ⟨hs, .inl h7⟩
    · exact .inl ⟨hs, .inr ⟨⟨edgeOk2_of_edgeOkF he, hk⟩, hi⟩⟩
    · exact .inr ⟨⟨hs, edgeOk2_of_edgeOkF he⟩, hk⟩

end

end ProverAsm.Layout.FillJob.Keccak
