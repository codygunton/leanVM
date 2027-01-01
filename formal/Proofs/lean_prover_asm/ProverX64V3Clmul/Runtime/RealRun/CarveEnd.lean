module

public import ProverX64V3Clmul.Runtime.RealRun.CutState
public import ProverAsm.Model.Orch.Model

/-!
# The build's state at directive 1038 of `prove_execution`

There the placements' loop ends: the stack and the columns' blocks are allocated, and each column's window is written. `s0` is the build's start (118), `s` the later stop of the same thread.

- `endGhost s`: the ghosts of `XEnd`, each read where the cut `c1038` has it: registers, words of the frame, and the pointers in the two arrays of `Vec`s (`72(%rsp)` the output words', `896(%rsp)` the input words').
- `ownBlocks`: the blocks of `LU a g 27` and the windows' `3360` bytes. `newBlocksB`: `Blks` of them.
- `endParts`: **`XEnd`** by its parts (`xEnd_of`, `CarveEndOf.lean`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit (off)
open ProverAsm.Model.Layout (LayoutRs)
open ProverAsm.Model.Witness.Columns (Win Buf carve placedOrder)
open LeanVM.Protocol.Verifier (opKeccak)

@[expose] public section

section
variable [Kraken.Labels]

/-- **The ghosts at 1038**; `0` for those that `XEnd` does not read. -/
def endGhost (s : Stop) (i : Nat) : BitVec 64 :=
  let w := fun o ↦ ptrOf s (off (s.reg .rsp) o)
  if 101 ≤ i ∧ i < 137 then ptrOf s (off (w 72) (24 * (i - 101) + 8))
  else if 137 ≤ i ∧ i < 164 then ptrOf s (off (w 896) (24 * (i - 137) + 8))
  else match i with
    | 22 => w 1272 | 24 => w 456 | 26 => w 1264 | 42 => w 576 | 43 => w 584 | 93 => w 104 | 94 => w 904 | 95 => w 448
    | 96 => s.reg .r13 | 97 => 8#64 * s.reg .r13 | 98 => w 72 | 99 => w 896 | 100 => w 2144
    | 165 => addrOf ".LCPI325_1" | 173 => w 80 | 182 => s.reg .rbx | 183 => s.reg .r14
    | _ => 0

/-- `LU a g 27` and the windows' block, `steps` the slots of a column's block. -/
def ownBlocks (g : Nat → BitVec 64) (steps : Nat) : List (BitVec 64 × Nat) :=
  [(g 95, 8 * (g 94).toNat), (g 98, 864)] ++ (List.range 36).map (fun w ↦ (g (101 + w), 8 * steps)) ++ [(g 99, 648)] ++
    (List.range 27).map (fun v ↦ (g (137 + v), 8 * steps)) ++ [(g 173, 3360)]

/-- `Blks` of the blocks `bs`, `gb` the powers' block: each is live now and was not at `s0`, its bytes were the runtime's or no data memory. -/
def newBlocksB (R : Rec) (s0 s : Stop) (gb : BitVec 64 × Nat) (bs : List (BitVec 64 × Nat)) : Bool :=
  let live0 := s0.liveBV.getD []; let live := s.liveBV.getD []; let tls := s0.tlsRanges
  fits s0.dataRegions && bs.all (fun b ↦ b.2 == 0 || (live.contains b && !live0.contains b && mappedAtB s b.1 b.2 && noWrapB b.1 b.2 && runtimeOrFreshB R s0 b &&
      regionsApartB [b] (live0 ++ tls) && regionsApartB [b] [gb] && (decide (b.2 < 8) || decide (b.1.toNat % 8 = 0)))) &&
    decide (bs.Pairwise fun a b ↦ regionsApartB [a] [b] = true)

/-- `WinsAt` of the windows `wins` at `wa`, the stack at `q`. -/
def winsAtB (s : Stop) (wa q : BitVec 64) (wins : Array Win) : Bool :=
  decide (wins.size = 210) && (List.range 210).all fun c ↦ let w := wins.getD c Win.empty
    usizeAtB s (off wa (16 * c + 8)) w.len &&
      (w.len == 0 || usizeAtB s (off wa (16 * c)) ((match w.buf with | .stack => q | _ => 0) + BitVec.ofNat 64 (8 * w.off)).toNat)

/-- The stack's blocks carved by the layout `L`. -/
def endCarve (g : Nat → BitVec 64) (L : LayoutRs) : Option (Array Win × Nat) := carve (g 94).toNat (placedOrder L.placements) (Array.replicate 210 Win.empty) 0

/-- **`XEnd σs m0 a g σ d`** by its parts, `L` the layout of `a`. -/
def endParts (R : Rec) (s0 s : Stop) (L : LayoutRs) : Parts :=
  let g := endGhost s; let k := L.taus.toList.getD opKeccak 0; let gb := (g 22, 8 * (g 26).toNat)
  [("X829: the stack's length", fun _ ↦ decide (g 94 = BinOp.apply .shl .W64 (g 43) (BinOp.apply .merge .W8 (g 42) (BinOp.apply .add .W8 (BitVec.ofNat 64 58) (g 42)))) &&
      decide ((g 94).toNat < 2 ^ 61) && decide (5 < (g 42).toNat) && (decide (g 94 ≠ 0) || decide (g 95 = 8))),
    ("X829: the steps", fun _ ↦ decide (g 93 = BitVec.ofNat 64 k) && decide (g 96 = BitVec.ofNat 64 (2 ^ k)) && decide (g 97 = BitVec.ofNat 64 (8 * 2 ^ k)) && decide (k < 61) &&
      decide (g 100 = UnOp.apply .ctz .W64 (g 24))),
    ("Blks", fun _ ↦ newBlocksB R s0 s gb (ownBlocks g (2 ^ k))),
    ("Or", fun _ ↦ decide (g 26 = 0) || decide ((g 173, 3360) ≠ gb)),
    ("exists", fun _ ↦ match endCarve g L with
      | none => false
      | some (wins, placed) => decide (g 182 = g 95 + BitVec.ofNat 64 (8 * placed)) && decide (g 183 = BitVec.ofNat 64 ((g 94).toNat - placed)) && winsAtB s (g 173) (g 95) wins)]

/-- The window of `q_keccak`: placed, with 64 slots a rounded row. -/
def keccakWindowB (L : LayoutRs) (blocks : Nat) : Bool :=
  (L.placements.getD LeanVM.Protocol.Verifier.qkeccak none).any fun p ↦ decide (p.variableCount = (ProverAsm.Model.Orch.shape blocks).nLog + 6)

/-- The ghosts' values. -/
def endText (s : Stop) (L : LayoutRs) : String :=
  let g := endGhost s
  s!"g read at the places of the cut c1038: the stack's {(g 94).toNat} words at {(g 95).toNat}, 63 columns of 2^{L.taus.toList.getD opKeccak 0} words, the windows at {(g 173).toNat}, {(endCarve g L).map (·.2)} words placed"

end

/-- **The parts of `XEnd` that `sel` takes**; `id0` the build's start, `id` the stop at 1038. -/
def endPremise (key id0 id : String) (sel : String → Bool) : Premise :=
  { name := key, stops := [id0, id], check := fun c ↦ c.at id0 fun s0 ↦ c.at id fun s ↦ c.onHost fun h ↦ letI : Host := h
      match layoutOf s0 s0.layoutPtr with
      | none => (.fails s!"no Layout at {s0.layoutPtr.toNat}", "")
      | some L => match (endParts c.rcd s0 s L).filter fun p ↦ sel p.1 && !p.2 () with
        | [] => (.holds, endText s L)
        | bad => (.fails (", ".intercalate (bad.map (·.1))), endText s L) }

/-- A premise on the layout that the build's start has. -/
def layoutPremise (key id : String) (f : Stop → LayoutRs → Bool) (text : Stop → LayoutRs → String) : Premise :=
  { name := key, stops := [id], check := fun c ↦ c.at id fun s ↦ match layoutOf s s.layoutPtr with
      | none => (.fails s!"no Layout at {s.layoutPtr.toNat}", "")
      | some L => (verdictOf (f s L) (text s L), text s L) }

end

end ProverX64V3Clmul.Runtime.RealRun
