module

public import Elf.X64.Sym.Cfg.Call2

/-!
# `segments::run`'s serial part (x86-64): the edges between part a1's templates

Every template of part a1 (`Serial.Base`'s `sc`) has the same thirteen regions first (the frame,
the objects, the plan, the label regions) and then windows, which are new at every edge into their
cut. An edge's ghosts come from its leaf: a register's, a frame word's, a window's base (its alias
less its offset). `walkEdge` and `callEdge` are `edgeOk2` and `callOk2` with those ghosts; the
results of a call are `B`'s `.var` registers among RAX (`resRegs`) and its 8-byte `.var` words in
what the callee writes (`resWords`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The regions every template has (`Serial.baseRs`): the windows start here. -/
abbrev nBase : Nat := 13

/-- The ghosts of `B`'s registers, as the leaf `S` has them. -/
def σRegs (B : Cut2) (S : SState) : List (Nat × Sym) :=
  B.regs.filterMap fun p ↦ match p.2 with
    | .var j => if 18 ≤ j then (S.reg p.1).map (j, ·) else none
    | _ => none

/-- The ghosts of `B`'s vector registers' lanes, as the leaf `S` has them. -/
def σVregs (B : Cut2) (S : SState) : List (Nat × Sym) :=
  B.vregs.flatMap fun p ↦ match S.vreg p.1 with
    | some ls => (p.2.zipIdx).filterMap fun q ↦ match q.1 with
      | .var j => if 18 ≤ j then some (j, vlaneAt ls q.2) else none
      | _ => none
    | none => []

/-- The ghosts of `B`'s frame words, as the leaf `S` has them. -/
def σWords (B : Cut2) (S : SState) : List (Nat × Sym) :=
  B.words.filterMap fun w ↦ match w.r, w.v with
    | 0, .var j => if 18 ≤ j then match findWrite 0 w.off (S.mem ++ S.known) with
        | some (v, 0) => some (j, v)
        | _ => none else none
    | _, _ => none

/-- The windows' bases, from their aliases under `σ`. -/
def σWin (σ : List (Nat × Sym)) (A B : Cut2) : List (Nat × Sym) :=
  B.aliases.filterMap fun q ↦ if nBase ≤ q.2.1 then
    match B.rs[q.2.1]?, tsub σ [] A.toCut B.toCut q.1 with
    | some (g, _), some e => some (g, if q.2.2 = 0 then e
        else .bin .add .W64 e (.lit (Int.toNat ((-q.2.2) % 2 ^ 64))))
    | _, _ => none else none

/-- The ghosts at the edge from `A` to `B` by the leaf `S`. -/
def σOf (A B : Cut2) (S : SState) : List (Nat × Sym) :=
  let σ := σRegs B S ++ σVregs B S ++ σWords B S
  σ ++ σWin σ A B

/-- The base regions' bytes a walk may write: the frame below the pushed registers (`2400`), the
result, the `Mem`, the `Run`, the steps' `Vec` (`Top.BaseLim`). -/
def baseLim : List (Nat × Nat × Nat) :=
  [(0, 0, 2400), (1, 0, 104), (3, 0, 768), (4, 0, 288), (5, 0, 24)]

/-- What a walk from `A` may write: `baseLim` and its writable windows, whole. -/
def limOf (A : Cut2) : List (Nat × Nat × Nat) :=
  baseLim ++ ((A.rs.drop nBase).zipIdx nBase).filterMap fun p ↦
    if A.ro.contains p.2 then none else some (p.2, 0, p.1.2)

/-- The edge from `A` to `B` by the leaf `S`: `edgeOk2` with the ghosts `σOf`, the windows new,
`A`'s dirty ranges in `B`'s. -/
def walkEdge (A B : Cut2) (S : SState) : Bool :=
  edgeOk2 (σOf A B S) A B nBase S (limOf A) && A.dirty.all (covered (σOf A B S) [] A B)

/-- A call's register result: `B`'s RAX, if a ghost. -/
def resRegs (B : Cut2) : List (Reg64 × Nat) :=
  match B.regs.lookup .rax with
  | some (.var j) => [(.rax, j)]
  | _ => []

/-- A call's memory results: `B`'s 8-byte `.var` words in the callee's writes `clim`. -/
def resWords (B : Cut2) (clim : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  B.words.filterMap fun w ↦ match w.v with
    | .var j => if w.n = 8 ∧ clim.any (fun q ↦ q.1 == w.r && decide (q.2.1 ≤ w.off) &&
        decide (w.off + 8 ≤ q.2.2)) then some (w.r, w.off, j) else none
    | _ => none

/-- The ghosts at a call edge: `σOf`'s registers and words but the results. -/
def σCall (B : Cut2) (S : SState) (clim : List (Nat × Nat × Nat)) : List (Nat × Sym) :=
  (σRegs B S ++ σWords B S).filter fun q ↦
    !(exOf (resRegs B) (resWords B clim)).contains q.1

/-- A call leaf's edge from `A` to `B`: `callOk2` with the ghosts `σCall`, the callee's writes
`clim`, `A`'s dirty ranges in `B`'s. -/
def callEdge (A B : Cut2) (S : SState) (clim : List (Nat × Nat × Nat)) : Bool :=
  callOk2 (σCall B S clim) (resRegs B) (resWords B clim) A B nBase S (limOf A) clim [] &&
    A.dirty.all (covered (σCall B S clim) (exOf (resRegs B) (resWords B clim)) A B)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
