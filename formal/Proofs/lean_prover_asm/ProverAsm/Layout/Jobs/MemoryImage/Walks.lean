module

public import ProverAsm.Layout.Jobs.MemoryImage.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverAsm.Layout.Jobs.MemoryImage.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Witness.Closure5Closure2

/-!
# The memory image's closure: the walks between its cuts

Each walk from a cut (`ProverAsm.Layout.Jobs.MemoryImage.Cuts`) to the next cuts, the calls of
`memcpy` and the stop calls (`panic_bounds_check`), checked by the kernel. The walks run on the
closure's jump table written as a literal (`jt`), so no check searches the code for a label.
-/

namespace ProverAsm.Layout.Jobs.MemoryImage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.Closure5Closure2

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The closure's jump table (`jumpTable code`): each branch's directive and its target's. -/
def jt : List (Nat × Nat) :=
  [(10, 519), (36, 50), (49, 519), (60, 67), (64, 38), (65, 71), (70, 38), (81, 113), (112, 38),
    (126, 136), (133, 533), (140, 529), (152, 162), (159, 533), (166, 529), (178, 188), (185, 533),
    (192, 529), (204, 214), (211, 533), (218, 529), (230, 240), (237, 533), (244, 529), (256, 266),
    (263, 533), (270, 529), (282, 292), (289, 533), (296, 529), (308, 317), (314, 533), (321, 529),
    (357, 369), (409, 420), (458, 469), (507, 83), (518, 83), (532, 536)]

/-- The value of the newest write of the leaf `S` that starts at byte `o` of region `r` and overlaps 8 bytes
there. -/
def memAt (S : SState) (r o : Nat) : Option Sym :=
  match firstOverlap r o 8 (S.mem ++ S.known) with
  | some u => if u.off = o then some u.v else none
  | none => none

/-- A leaf's value as a ghost of `B`: a pointer to the start of one of `A`'s regions is that region's base
ghost. -/
def ghostVal (A : Cut2) (v : Sym) : Sym :=
  match v with
  | .ptr r 0 => match A.rs[r]? with
    | some (u, _) => .var u
    | none => v
  | _ => v

/-- The substitution of an edge from `A` by the leaf `S` to `B`. -/
def σOf (A B : Cut2) (S : SState) : List (Nat × Sym) :=
  let reg : List (Nat × Sym) := B.regs.filterMap fun q ↦ match q.2 with
    | .var j => if 18 ≤ j then (S.reg q.1).map fun v ↦ (j, ghostVal A v) else none
    | .ptr r 0 => match B.rs[r]? with
      | some (j, _) => if 18 ≤ j then (S.reg q.1).map fun v ↦ (j, ghostVal A v) else none
      | none => none
    | _ => none
  let word : List (Nat × Sym) := B.words.filterMap fun w ↦ match w.v with
    | .var j => if 18 ≤ j ∧ w.r = 0 then (memAt S 0 w.off).map fun v ↦ (j, v) else none
    | _ => none
  let al : List (Nat × Sym) := B.aliases.filterMap fun q ↦ match B.rs[q.2.1]? with
    | some (j, _) => if 18 ≤ j ∧ q.2.2 = 0 ∧ (A.rs.all (·.1 != j)) then some (j, q.1) else none
    | none => none
  let all := reg ++ word ++ al
  -- The first value of each ghost, none the leaf does not know (`.reg`), none the ghost itself.
  (all.zipIdx.filter fun (q, i) ↦ (all.take i).all (·.1 != q.1)).filterMap fun (q, _) ↦
    match q.2 with
    | .reg _ => none
    | v => if v == .var q.1 then none else some q

/-- The regions `B` inherits from `A` under `σ`: those before the first it cannot map. -/
def pOf (σ : List (Nat × Sym)) (A B : Cut2) : Nat :=
  ((List.range B.rs.length).find? fun r ↦ (rmap σ [] A.toCut B.toCut r).isNone).getD B.rs.length

/-- The leaf's writes, each its own range. -/
def limOf (S : SState) : List (Nat × Nat × Nat) := S.mem.map fun w ↦ (w.r, w.off, w.off + w.n)

theorem writesWithin_limOf (S : SState) : writesWithin S (limOf S) = true := by
  unfold writesWithin limOf
  refine List.all_eq_true.mpr fun w hw ↦ List.any_eq_true.mpr ⟨_, List.mem_map_of_mem hw, ?_⟩
  simp


sym_walk wEntry := run code jt cuts entry.i entry.S
sym_walk w50 := run code jt cuts c50.i c50.S
sym_walk w61 := run code jt cuts c61.i c61.S
sym_walk wLH := run code jt cuts cLH.i cLH.S
sym_walk wL0 := run code jt cuts (cL 0).i (cL 0).S
sym_walk wL1 := run code jt cuts (cL 1).i (cL 1).S
sym_walk wL2 := run code jt cuts (cL 2).i (cL 2).S
sym_walk wL3 := run code jt cuts (cL 3).i (cL 3).S
sym_walk wL4 := run code jt cuts (cL 4).i (cL 4).S
sym_walk wL5 := run code jt cuts (cL 5).i (cL 5).S
sym_walk wL6 := run code jt cuts (cL 6).i (cL 6).S
sym_walk wL7 := run code jt cuts (cL 7).i (cL 7).S
sym_walk wM0 := run code jt cuts (cM 0).i (cM 0).S
sym_walk wM1 := run code jt cuts (cM 1).i (cM 1).S
sym_walk wM2 := run code jt cuts (cM 2).i (cM 2).S
sym_walk wM3 := run code jt cuts (cM 3).i (cM 3).S
sym_walk wM4 := run code jt cuts (cM 4).i (cM 4).S
sym_walk wM5 := run code jt cuts (cM 5).i (cM 5).S
sym_walk wM6 := run code jt cuts (cM 6).i (cM 6).S
sym_walk wM7 := run code jt cuts (cM 7).i (cM 7).S
sym_walk wR1_0 := run code jt cuts (cR1 0).i (cR1 0).S
sym_walk wR1_1 := run code jt cuts (cR1 1).i (cR1 1).S
sym_walk wR1_2 := run code jt cuts (cR1 2).i (cR1 2).S
sym_walk wR1_3 := run code jt cuts (cR1 3).i (cR1 3).S
sym_walk wN0 := run code jt cuts (cN 0).i (cN 0).S
sym_walk wN1 := run code jt cuts (cN 1).i (cN 1).S
sym_walk wN2 := run code jt cuts (cN 2).i (cN 2).S
sym_walk wN3 := run code jt cuts (cN 3).i (cN 3).S
sym_walk wT0 := run code jt cuts (cT 0).i (cT 0).S
sym_walk wT1 := run code jt cuts (cT 1).i (cT 1).S
sym_walk wT2 := run code jt cuts (cT 2).i (cT 2).S
sym_walk wT3 := run code jt cuts (cT 3).i (cT 3).S
sym_walk wR2_0 := run code jt cuts (cR2 0).i (cR2 0).S
sym_walk wR2_1 := run code jt cuts (cR2 1).i (cR2 1).S
sym_walk wR2_2 := run code jt cuts (cR2 2).i (cR2 2).S
sym_walk wR2_3 := run code jt cuts (cR2 3).i (cR2 3).S
sym_walk w38 := run code jt cuts c38.i c38.S
sym_walk w519 := run code jt cuts c519.i c519.S

/-! ## An empty claim

From the entry, with `50` the only cut: the emptiness test `start ≥ stop` (`zc`) to the epilogue
and the return, or to the first block's head. -/

sym_walk wZ := run code jt [50] entry.i entry.S

/-- The emptiness test: `¬ (start < stop)`, RSI and RDX at the entry. -/
def zc : SBool := .not (.cmp .ult .W64 (.var 4) (.var 3))

theorem wZ_leaves : run code jt [50] entry.i entry.S =
    some [⟨[(zc, true)], wZ.S0, .ret (.var 16)⟩, ⟨[(zc, false)], wZ.S1, .at 50⟩] := wZ

theorem wZ_within : writesWithin wZ.S0 [(0, 0, 480)] = true := by decide +kernel

theorem wZ_exit : exitOk 480 entry.toCut wZ.S0 (.var 16) [(0, 0, 480)] = true := by decide +kernel

/-! ## The edges

Each leaf that reaches a cut is an edge to it (`edgeOkF`), under the substitution `σOf A B S`: each ghost
of the target that one of its registers or frame words holds is the leaf's value there, a region's base
ghost the region's base when the leaf points into one of `A`'s, a region new at the edge that the target
reaches through an alias the alias's value. The target inherits `A`'s regions up to `pOf`; the leaf's writes are `limOf`. -/

theorem e_entry_50 : edgeOkF 18 (σOf entry c50 wEntry.S1) entry c50 (pOf (σOf entry c50 wEntry.S1) entry c50) wEntry.S1
    (limOf wEntry.S1) = true := by decide +kernel

theorem e50_38 : edgeOkF 18 (σOf c50 c38 w50.S0) c50 c38 (pOf (σOf c50 c38 w50.S0) c50 c38) w50.S0
    (limOf w50.S0) = true := by decide +kernel

theorem e50_LH : edgeOkF 18 (σOf c50 cLH w50.S1) c50 cLH (pOf (σOf c50 cLH w50.S1) c50 cLH) w50.S1
    (limOf w50.S1) = true := by decide +kernel

theorem e50_61 : edgeOkF 18 (σOf c50 c61 w50.S2) c50 c61 (pOf (σOf c50 c61 w50.S2) c50 c61) w50.S2
    (limOf w50.S2) = true := by decide +kernel

theorem e61_38 : edgeOkF 18 (σOf c61 c38 w61.S0) c61 c38 (pOf (σOf c61 c38 w61.S0) c61 c38) w61.S0
    (limOf w61.S0) = true := by decide +kernel

theorem e61_LH : edgeOkF 18 (σOf c61 cLH w61.S1) c61 cLH (pOf (σOf c61 cLH w61.S1) c61 cLH) w61.S1
    (limOf w61.S1) = true := by decide +kernel

theorem eLH_L0a : edgeOkF 18 (σOf cLH (cL 0) wLH.S0) cLH (cL 0) (pOf (σOf cLH (cL 0) wLH.S0) cLH (cL 0)) wLH.S0
    (limOf wLH.S0) = true := by decide +kernel

theorem eLH_L0b : edgeOkF 18 (σOf cLH (cL 0) wLH.S2) cLH (cL 0) (pOf (σOf cLH (cL 0) wLH.S2) cLH (cL 0)) wLH.S2
    (limOf wLH.S2) = true := by decide +kernel

theorem eL0_M : edgeOkF 18 (σOf (cL 0) (cM 0) wL0.S1) (cL 0) (cM 0) (pOf (σOf (cL 0) (cM 0) wL0.S1) (cL 0) (cM 0)) wL0.S1
    (limOf wL0.S1) = true := by decide +kernel

theorem eL1_M : edgeOkF 18 (σOf (cL 1) (cM 1) wL1.S1) (cL 1) (cM 1) (pOf (σOf (cL 1) (cM 1) wL1.S1) (cL 1) (cM 1)) wL1.S1
    (limOf wL1.S1) = true := by decide +kernel

theorem eL2_M : edgeOkF 18 (σOf (cL 2) (cM 2) wL2.S1) (cL 2) (cM 2) (pOf (σOf (cL 2) (cM 2) wL2.S1) (cL 2) (cM 2)) wL2.S1
    (limOf wL2.S1) = true := by decide +kernel

theorem eL3_M : edgeOkF 18 (σOf (cL 3) (cM 3) wL3.S1) (cL 3) (cM 3) (pOf (σOf (cL 3) (cM 3) wL3.S1) (cL 3) (cM 3)) wL3.S1
    (limOf wL3.S1) = true := by decide +kernel

theorem eL4_M : edgeOkF 18 (σOf (cL 4) (cM 4) wL4.S1) (cL 4) (cM 4) (pOf (σOf (cL 4) (cM 4) wL4.S1) (cL 4) (cM 4)) wL4.S1
    (limOf wL4.S1) = true := by decide +kernel

theorem eL5_M : edgeOkF 18 (σOf (cL 5) (cM 5) wL5.S1) (cL 5) (cM 5) (pOf (σOf (cL 5) (cM 5) wL5.S1) (cL 5) (cM 5)) wL5.S1
    (limOf wL5.S1) = true := by decide +kernel

theorem eL6_M : edgeOkF 18 (σOf (cL 6) (cM 6) wL6.S1) (cL 6) (cM 6) (pOf (σOf (cL 6) (cM 6) wL6.S1) (cL 6) (cM 6)) wL6.S1
    (limOf wL6.S1) = true := by decide +kernel

theorem eL7_M : edgeOkF 18 (σOf (cL 7) (cM 7) wL7.S1) (cL 7) (cM 7) (pOf (σOf (cL 7) (cM 7) wL7.S1) (cL 7) (cM 7)) wL7.S1
    (limOf wL7.S1) = true := by decide +kernel

theorem eM0_La : edgeOkF 18 (σOf (cM 0) (cL 1) wM0.S0) (cM 0) (cL 1) (pOf (σOf (cM 0) (cL 1) wM0.S0) (cM 0) (cL 1)) wM0.S0
    (limOf wM0.S0) = true := by decide +kernel

theorem eM0_Lb : edgeOkF 18 (σOf (cM 0) (cL 1) wM0.S2) (cM 0) (cL 1) (pOf (σOf (cM 0) (cL 1) wM0.S2) (cM 0) (cL 1)) wM0.S2
    (limOf wM0.S2) = true := by decide +kernel

theorem eM1_La : edgeOkF 18 (σOf (cM 1) (cL 2) wM1.S0) (cM 1) (cL 2) (pOf (σOf (cM 1) (cL 2) wM1.S0) (cM 1) (cL 2)) wM1.S0
    (limOf wM1.S0) = true := by decide +kernel

theorem eM1_Lb : edgeOkF 18 (σOf (cM 1) (cL 2) wM1.S2) (cM 1) (cL 2) (pOf (σOf (cM 1) (cL 2) wM1.S2) (cM 1) (cL 2)) wM1.S2
    (limOf wM1.S2) = true := by decide +kernel

theorem eM2_La : edgeOkF 18 (σOf (cM 2) (cL 3) wM2.S0) (cM 2) (cL 3) (pOf (σOf (cM 2) (cL 3) wM2.S0) (cM 2) (cL 3)) wM2.S0
    (limOf wM2.S0) = true := by decide +kernel

theorem eM2_Lb : edgeOkF 18 (σOf (cM 2) (cL 3) wM2.S2) (cM 2) (cL 3) (pOf (σOf (cM 2) (cL 3) wM2.S2) (cM 2) (cL 3)) wM2.S2
    (limOf wM2.S2) = true := by decide +kernel

theorem eM3_La : edgeOkF 18 (σOf (cM 3) (cL 4) wM3.S0) (cM 3) (cL 4) (pOf (σOf (cM 3) (cL 4) wM3.S0) (cM 3) (cL 4)) wM3.S0
    (limOf wM3.S0) = true := by decide +kernel

theorem eM3_Lb : edgeOkF 18 (σOf (cM 3) (cL 4) wM3.S2) (cM 3) (cL 4) (pOf (σOf (cM 3) (cL 4) wM3.S2) (cM 3) (cL 4)) wM3.S2
    (limOf wM3.S2) = true := by decide +kernel

theorem eM4_La : edgeOkF 18 (σOf (cM 4) (cL 5) wM4.S0) (cM 4) (cL 5) (pOf (σOf (cM 4) (cL 5) wM4.S0) (cM 4) (cL 5)) wM4.S0
    (limOf wM4.S0) = true := by decide +kernel

theorem eM4_Lb : edgeOkF 18 (σOf (cM 4) (cL 5) wM4.S2) (cM 4) (cL 5) (pOf (σOf (cM 4) (cL 5) wM4.S2) (cM 4) (cL 5)) wM4.S2
    (limOf wM4.S2) = true := by decide +kernel

theorem eM5_La : edgeOkF 18 (σOf (cM 5) (cL 6) wM5.S0) (cM 5) (cL 6) (pOf (σOf (cM 5) (cL 6) wM5.S0) (cM 5) (cL 6)) wM5.S0
    (limOf wM5.S0) = true := by decide +kernel

theorem eM5_Lb : edgeOkF 18 (σOf (cM 5) (cL 6) wM5.S2) (cM 5) (cL 6) (pOf (σOf (cM 5) (cL 6) wM5.S2) (cM 5) (cL 6)) wM5.S2
    (limOf wM5.S2) = true := by decide +kernel

theorem eM6_La : edgeOkF 18 (σOf (cM 6) (cL 7) wM6.S0) (cM 6) (cL 7) (pOf (σOf (cM 6) (cL 7) wM6.S0) (cM 6) (cL 7)) wM6.S0
    (limOf wM6.S0) = true := by decide +kernel

theorem eM6_Lb : edgeOkF 18 (σOf (cM 6) (cL 7) wM6.S2) (cM 6) (cL 7) (pOf (σOf (cM 6) (cL 7) wM6.S2) (cM 6) (cL 7)) wM6.S2
    (limOf wM6.S2) = true := by decide +kernel

theorem eR1_0_T : edgeOkF 18 (σOf (cR1 0) (cT 0) wR1_0.S0) (cR1 0) (cT 0) (pOf (σOf (cR1 0) (cT 0) wR1_0.S0) (cR1 0) (cT 0)) wR1_0.S0
    (limOf wR1_0.S0) = true := by decide +kernel

theorem eR1_0_N : edgeOkF 18 (σOf (cR1 0) (cN 0) wR1_0.S1) (cR1 0) (cN 0) (pOf (σOf (cR1 0) (cN 0) wR1_0.S1) (cR1 0) (cN 0)) wR1_0.S1
    (limOf wR1_0.S1) = true := by decide +kernel

theorem eN0_T : edgeOkF 18 (σOf (cN 0) (cT 0) wN0.S0) (cN 0) (cT 0) (pOf (σOf (cN 0) (cT 0) wN0.S0) (cN 0) (cT 0)) wN0.S0
    (limOf wN0.S0) = true := by decide +kernel

theorem eR1_1_T : edgeOkF 18 (σOf (cR1 1) (cT 1) wR1_1.S0) (cR1 1) (cT 1) (pOf (σOf (cR1 1) (cT 1) wR1_1.S0) (cR1 1) (cT 1)) wR1_1.S0
    (limOf wR1_1.S0) = true := by decide +kernel

theorem eR1_1_N : edgeOkF 18 (σOf (cR1 1) (cN 1) wR1_1.S1) (cR1 1) (cN 1) (pOf (σOf (cR1 1) (cN 1) wR1_1.S1) (cR1 1) (cN 1)) wR1_1.S1
    (limOf wR1_1.S1) = true := by decide +kernel

theorem eN1_T : edgeOkF 18 (σOf (cN 1) (cT 1) wN1.S0) (cN 1) (cT 1) (pOf (σOf (cN 1) (cT 1) wN1.S0) (cN 1) (cT 1)) wN1.S0
    (limOf wN1.S0) = true := by decide +kernel

theorem eR1_2_T : edgeOkF 18 (σOf (cR1 2) (cT 2) wR1_2.S0) (cR1 2) (cT 2) (pOf (σOf (cR1 2) (cT 2) wR1_2.S0) (cR1 2) (cT 2)) wR1_2.S0
    (limOf wR1_2.S0) = true := by decide +kernel

theorem eR1_2_N : edgeOkF 18 (σOf (cR1 2) (cN 2) wR1_2.S1) (cR1 2) (cN 2) (pOf (σOf (cR1 2) (cN 2) wR1_2.S1) (cR1 2) (cN 2)) wR1_2.S1
    (limOf wR1_2.S1) = true := by decide +kernel

theorem eN2_T : edgeOkF 18 (σOf (cN 2) (cT 2) wN2.S0) (cN 2) (cT 2) (pOf (σOf (cN 2) (cT 2) wN2.S0) (cN 2) (cT 2)) wN2.S0
    (limOf wN2.S0) = true := by decide +kernel

theorem eR1_3_T : edgeOkF 18 (σOf (cR1 3) (cT 3) wR1_3.S0) (cR1 3) (cT 3) (pOf (σOf (cR1 3) (cT 3) wR1_3.S0) (cR1 3) (cT 3)) wR1_3.S0
    (limOf wR1_3.S0) = true := by decide +kernel

theorem eR1_3_N : edgeOkF 18 (σOf (cR1 3) (cN 3) wR1_3.S1) (cR1 3) (cN 3) (pOf (σOf (cR1 3) (cN 3) wR1_3.S1) (cR1 3) (cN 3)) wR1_3.S1
    (limOf wR1_3.S1) = true := by decide +kernel

theorem eN3_T : edgeOkF 18 (σOf (cN 3) (cT 3) wN3.S0) (cN 3) (cT 3) (pOf (σOf (cN 3) (cT 3) wN3.S0) (cN 3) (cT 3)) wN3.S0
    (limOf wN3.S0) = true := by decide +kernel

theorem eR2_3_38 : edgeOkF 18 (σOf (cR2 3) c38 wR2_3.S0) (cR2 3) c38 (pOf (σOf (cR2 3) c38 wR2_3.S0) (cR2 3) c38) wR2_3.S0
    (limOf wR2_3.S0) = true := by decide +kernel

theorem eR2_3_LH : edgeOkF 18 (σOf (cR2 3) cLH wR2_3.S0) (cR2 3) cLH (pOf (σOf (cR2 3) cLH wR2_3.S0) (cR2 3) cLH) wR2_3.S0
    (limOf wR2_3.S0) = true := by decide +kernel

theorem e38_519 : edgeOkF 18 (σOf c38 c519 w38.S0) c38 c519 (pOf (σOf c38 c519 w38.S0) c38 c519) w38.S0
    (limOf w38.S0) = true := by decide +kernel

theorem e38_50 : edgeOkF 18 (σOf c38 c50 w38.S0) c38 c50 (pOf (σOf c38 c50 w38.S0) c38 c50) w38.S0
    (limOf w38.S0) = true := by decide +kernel

/-! The calls of `memcpy`: from `cM 7` and each `cT c` directly, from `cR2 c` through RBX (`44`), which
holds `memcpy`'s address. -/

theorem cM7_R1 : callOk2 (σOf (cM 7) (cR1 0) wM7.S0) [] [] (cM 7) (cR1 0) (pOf (σOf (cM 7) (cR1 0) wM7.S0) (cM 7) (cR1 0)) wM7.S0
    (limOf wM7.S0) [] [] = true := by decide +kernel

theorem cT0_R2 : callOk2 (σOf (cT 0) (cR2 0) wT0.S0) [] [] (cT 0) (cR2 0) (pOf (σOf (cT 0) (cR2 0) wT0.S0) (cT 0) (cR2 0)) wT0.S0
    (limOf wT0.S0) [] [] = true := by decide +kernel

theorem cT1_R2 : callOk2 (σOf (cT 1) (cR2 1) wT1.S0) [] [] (cT 1) (cR2 1) (pOf (σOf (cT 1) (cR2 1) wT1.S0) (cT 1) (cR2 1)) wT1.S0
    (limOf wT1.S0) [] [] = true := by decide +kernel

theorem cT2_R2 : callOk2 (σOf (cT 2) (cR2 2) wT2.S0) [] [] (cT 2) (cR2 2) (pOf (σOf (cT 2) (cR2 2) wT2.S0) (cT 2) (cR2 2)) wT2.S0
    (limOf wT2.S0) [] [] = true := by decide +kernel

theorem cT3_R2 : callOk2 (σOf (cT 3) (cR2 3) wT3.S0) [] [] (cT 3) (cR2 3) (pOf (σOf (cT 3) (cR2 3) wT3.S0) (cT 3) (cR2 3)) wT3.S0
    (limOf wT3.S0) [] [] = true := by decide +kernel

theorem cR2_0_R1 : callOk2 (σOf (cR2 0) (cR1 1) wR2_0.S0) [] [] (cR2 0) (cR1 1) (pOf (σOf (cR2 0) (cR1 1) wR2_0.S0) (cR2 0) (cR1 1)) wR2_0.S0
    (limOf wR2_0.S0) [] [] = true := by decide +kernel

theorem cR2_1_R1 : callOk2 (σOf (cR2 1) (cR1 2) wR2_1.S0) [] [] (cR2 1) (cR1 2) (pOf (σOf (cR2 1) (cR1 2) wR2_1.S0) (cR2 1) (cR1 2)) wR2_1.S0
    (limOf wR2_1.S0) [] [] = true := by decide +kernel

theorem cR2_2_R1 : callOk2 (σOf (cR2 2) (cR1 3) wR2_2.S0) [] [] (cR2 2) (cR1 3) (pOf (σOf (cR2 2) (cR1 3) wR2_2.S0) (cR2 2) (cR1 3)) wR2_2.S0
    (limOf wR2_2.S0) [] [] = true := by decide +kernel

end

end ProverAsm.Layout.Jobs.MemoryImage
