module

public import ProverX64V3Clmul.Runtime.RealRun.CutState
public import Elf.X64.Sym.Cfg.At2

/-!
# A symbolic cut (`At2`) on a record

`s0` is a function's entry, `s` a later stop of the same call, at a cut `A : Cut2`.

- `symV`: the value of a symbolic value that reads no register, flag or memory: a cut's own values over its ghosts and its regions' bases.
- `fixG s0 fsz g`: the ghosts `g` with the fixed ones (`Fixed`) from the entry: 0 to 15 the registers, 16 the return address, 17 the frame's base.
- `cutParts`: `At2` for these ghosts, by its fields, but for the place of the code and the cut's own facts `P`. `out`: the regions of `Out` besides the runtime's memory; `rel`: those that the run may have released besides it.

The lemma is `at2_of` (`CutAtOf.lean`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

/-- The base of the region `r`. -/
def baseAt (rs : List (BitVec 64 × Nat)) (r : Nat) : BitVec 64 := ((rs[r]?).map (·.1)).getD 0

/-- The value of `x` over the regions `rs` and the ghosts `g`, if it reads nothing else. -/
def symV [Kraken.Labels] (rs : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) : Sym → Option (BitVec 64)
  | .lit n => some (BitVec.ofNat 64 n)
  | .var i => some (g i)
  | .ptr r off => some (baseAt rs r + BitVec.ofInt 64 off)
  | .label l => some (Kraken.Labels.label! l).toBitVec
  | .bin op w a b => match symV rs g a, symV rs g b with
    | some x, some y => some (op.apply w x y)
    | _, _ => none
  | _ => none

/-- The ghosts `g` with the entry's fixed ones. -/
def fixG (s0 : Stop) (fsz : Nat) (g : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 16 then BitVec.ofNat 64 (wordVal s0 (s0.reg .rsp) 8) else if j = 17 then s0.reg .rsp - BitVec.ofNat 64 fsz
  else match allRegs.find? (fun r ↦ r.idx == j) with
    | some r => s0.reg r
    | none => g j

/-- The cut's dirty ranges. -/
def dirtyR (rs : List (BitVec 64 × Nat)) (lim : List (Nat × Nat × Nat)) : List (BitVec 64 × Nat) := lim.map fun q ↦ (baseAt rs q.1 + BitVec.ofNat 64 q.2.1, q.2.2 - q.2.1)

/-- Each dirty range lies in its region. -/
def dirtyOkB (rs : List (BitVec 64 × Nat)) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ (rs[q.1]?).any fun b ↦ decide (q.2.1 < q.2.2 ∧ q.2.2 ≤ b.2) && noWrapB b.1 b.2

section
variable [Kraken.Labels]

/-- Each byte of `s0` outside the runtime's memory there and the regions `free` is the same at `s`. -/
def sameOutB (R : Rec) (s0 s : Stop) (free : List (BitVec 64 × Nat)) : Bool :=
  (s0.dataRegions.all fun g ↦ (s0.ownRanges R).contains (BitVec.ofNat 64 g.base, g.size) || sameOffB s0 s free (BitVec.ofNat 64 g.base) g.size) &&
    ((s0.liveBV.getD []).all fun b ↦ sameOffB s0 s free b.1 b.2) && s0.tlsRanges.all fun b ↦ sameOffB s0 s free b.1 b.2

/-- Each byte of `s0` outside the runtime's memory there and the regions `rel` is data memory at `s`. -/
def keptOutB (R : Rec) (s0 s : Stop) (rel : List (BitVec 64 × Nat)) : Bool :=
  (s0.dataRegions.all fun g ↦ (s0.ownRanges R).contains (BitVec.ofNat 64 g.base, g.size) || mappedAtB s (BitVec.ofNat 64 g.base) g.size) &&
    ((goneOf (s0.liveBV.getD []) (s.liveBV.getD [])).all rel.contains) && liveMappedB s (s.liveBV.getD []) && s0.tlsRanges.all fun r ↦ mappedAtB s r.1 r.2

/-- The cut's registers, words, labels, bounds and aliases at the stop. -/
def cutMatchB (s : Stop) (A : Cut2) (g : Nat → BitVec 64) : Bool :=
  let rs := A.regions g
  A.regs.all (fun p ↦ symV rs g p.2 == some (s.reg p.1)) &&
    A.words.all (fun w ↦ (symV rs g w.v).any fun v ↦ bytesB s (baseAt rs w.r + BitVec.ofNat 64 w.off) ((List.range w.n).map (Sym.byteOf v))) &&
    A.labels.all (fun p ↦ baseAt rs p.2 == (Kraken.Labels.label! p.1).toBitVec) &&
    A.aliases.all (fun p ↦ symV rs g p.1 == some (baseAt rs p.2.1 + BitVec.ofInt 64 p.2.2)) && A.vregs.isEmpty &&
    A.bounds.all fun p ↦ (symV rs g p.1).any fun v ↦ decide (v.toNat < p.2)

/-- The registers and words that are not as the cut says. -/
def cutMatchWhy (s : Stop) (A : Cut2) (g : Nat → BitVec 64) : String :=
  let rs := A.regions g; let sh := fun (x : Option (BitVec 64)) ↦ x.elim "no value" toString
  s!"registers {(A.regs.filter fun p ↦ symV rs g p.2 != some (s.reg p.1)).map fun p ↦ (p.1.idx, sh (symV rs g p.2), toString (s.reg p.1))}, \
    words {(A.words.filter fun w ↦ !(symV rs g w.v).any fun v ↦ bytesB s (baseAt rs w.r + BitVec.ofNat 64 w.off) ((List.range w.n).map (Sym.byteOf v))).map fun w ↦ (w.r, w.off, w.n, sh (symV rs g w.v), wordVal s (baseAt rs w.r + BitVec.ofNat 64 w.off) w.n)}, \
    {(A.labels.filter fun p ↦ baseAt rs p.2 != (Kraken.Labels.label! p.1).toBitVec).length} labels, {A.aliases.length} aliases, {A.vregs.length} vector registers, {(A.bounds.filter fun p ↦ !(symV rs g p.1).any fun v ↦ decide (v.toNat < p.2)).length} bounds"

/-- The cut's regions: no wrap, data memory, and the ones that are not read-only apart from all others. -/
def cutWfB (s : Stop) (A : Cut2) (g : Nat → BitVec 64) : Bool :=
  let rs := A.regions g
  rs.all (fun r ↦ noWrapB r.1 r.2 && mappedAtB s r.1 r.2) &&
    (List.range rs.length).all fun i ↦ A.ro.contains i || (List.range rs.length).all fun j ↦ i == j || match rs[i]?, rs[j]? with
      | some a, some b => apartB a.1 a.2 b.1 b.2
      | _, _ => true

/-- **`At2`** with the ghosts `fixG s0 fsz g`, by its fields. -/
def cutParts (R : Rec) (s0 s : Stop) (fsz : Nat) (A : Cut2) (g : Nat → BitVec 64) (out rel : List (BitVec 64 × Nat)) : Parts :=
  let g := fixG s0 fsz g; let rs := A.regions g
  [("fixed", fun _ ↦ mappedAtB s0 (s0.reg .rsp) 8), ("wf", fun _ ↦ cutWfB s A g), ("m", fun _ ↦ cutMatchB s A g), ("kept", fun _ ↦ keptOutB R s0 s rel),
    ("frame", fun _ ↦ dirtyOkB rs A.dirty && sameOutB R s0 s (dirtyR rs A.dirty ++ out)),
    ("outer", fun _ ↦ rs.all fun r ↦ offOwnB R s0 r && regionsApartB [r] out), ("born", fun _ ↦ A.born.isEmpty)]

end

end

end ProverX64V3Clmul.Runtime.RealRun
