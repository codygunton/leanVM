module

public import ProverAsm.Bus.X64.Sort.QsU.Small.Cuts
public import ProverAsm.Bus.X64.Sort.QsL.Edges
public import ProverAsm.Bus.X64.Sort.NetSym
public import ProverAsm.Commit.X64.Finish.Kit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.QsU.Small.Cuts

/-!
# `small_sort_network`'s walks and their checks: the presort

Each cut's walk (`sym_walk`), and, by the kernel on the walks' states, each edge's check (`edgeOk2` under the ghosts
`QsL.σOf` reads from the target cut, the leaf's writes within the source's writable bytes `QsL.limOf`), the frame's
dirty range carried (`covered`), the return's (`exitOk`). A network's values (`netOk`): each ghost of the next cut
the stage's min/max term (`NetSym.isMM`) over the cut's values, the first the region's words; its stores (`outOk`)
the last stage's.
-/

namespace ProverAsm.Bus.X64.Sort.QsU.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Std.UsizeLt4
open ProverAsm.Bus.X64.Sort.QsU (jt sm F)
open ProverAsm.Bus.X64.Sort.QsL (σOf limOf)
open ProverAsm.Bus.X64.Sort.NetSym (isMM)
open ProverAsm.Model.Sort.Net (MM)


set_option Elab.async false

@[expose] public section

sym_walk wSm := run code jt cutsN sm.i sm.S
sym_walk wN6 := run code jt cutsN n6.i n6.S
sym_walk wS13 := run code jt cutsN s13.i s13.S
sym_walk wC13a := run code jt cutsN (c13 0).i (c13 0).S
sym_walk wC13b := run code jt cutsN (c13 1).i (c13 1).S
sym_walk wC13c := run code jt cutsN (c13 2).i (c13 2).S
sym_walk wS9 := run code jt cutsN s9.i s9.S
sym_walk wC9a := run code jt cutsN (c9 0).i (c9 0).S
sym_walk wC9b := run code jt cutsN (c9 1).i (c9 1).S
sym_walk wC9c := run code jt cutsN (c9 2).i (c9 2).S

/-! ## The networks -/

/-- A network's inputs: the region's first `n` words. -/
def inW (n : Nat) : List Sym := (List.range n).map fun i => .load 2 (8 * i) 8

/-- A cut's values: ghosts `26` on. -/
def vals (n : Nat) : List Sym := (List.range n).map fun i => .var (26 + i)

/-- The next cut's values (ghosts `26` on, under `σ`), the stage `st` over `atoms`. -/
def netOk (σ : List (Nat × Sym)) (atoms : List Sym) (st : List MM) : Bool :=
  st.zipIdx.all fun (m, i) => isMM atoms m (sv σ (26 + i))

/-- The leaf's stores into the region's words, the stage `st` over the cut's values. -/
def outOk (S : SState) (st : List MM) : Bool :=
  st.zipIdx.all fun (m, i) => match findWrite 2 (8 * i) S.mem with
    | some (v, 0) => isMM (vals st.length) m v && (List.range 8).all fun b => findWrite 2 (8 * i + b) S.mem == some (v, b)
    | _ => false

theorem netS13 : netOk (σOf (c13 0) wS13.S0) (inW 13) (net13[0]!) = true := by decide +kernel
theorem netC13a : netOk (σOf (c13 1) wC13a.S0) (vals 13) (net13[1]!) = true := by decide +kernel
theorem netC13b : netOk (σOf (c13 2) wC13b.S0) (vals 13) (net13[2]!) = true := by decide +kernel
theorem outC13c : outOk wC13c.S0 (net13[3]!) = true := by decide +kernel
theorem netS9 : netOk (σOf (c9 0) wS9.S0) (inW 9) (net9[0]!) = true := by decide +kernel
theorem netC9a : netOk (σOf (c9 1) wC9a.S0) (vals 9) (net9[1]!) = true := by decide +kernel
theorem netC9b : netOk (σOf (c9 2) wC9b.S0) (vals 9) (net9[2]!) = true := by decide +kernel
theorem outC9c : outOk wC9c.S0 (net9[3]!) = true := by decide +kernel

/-! ## The edges -/

theorem okSmRet : exitOk F sm.toCut wSm.S0 (.var 16) (limOf sm) = true := by decide +kernel
theorem okSmN6 : edgeOk2 (σOf n6 wSm.S1) sm n6 2 wSm.S1 (limOf sm) = true := by decide +kernel
theorem covSmN6 : sm.dirty.all (covered (σOf n6 wSm.S1) [] sm n6) = true := by decide +kernel
theorem okN6N9 : edgeOk2 (σOf n9 wN6.S0) n6 n9 2 wN6.S0 (limOf n6) = true := by decide +kernel
theorem covN6N9 : n6.dirty.all (covered (σOf n9 wN6.S0) [] n6 n9) = true := by decide +kernel
theorem okN6S9 : edgeOk2 (σOf s9 wN6.S1) n6 s9 2 wN6.S1 (limOf n6) = true := by decide +kernel
theorem covN6S9 : n6.dirty.all (covered (σOf s9 wN6.S1) [] n6 s9) = true := by decide +kernel
theorem okN6S13 : edgeOk2 (σOf s13 wN6.S1) n6 s13 2 wN6.S1 (limOf n6) = true := by decide +kernel
theorem covN6S13 : n6.dirty.all (covered (σOf s13 wN6.S1) [] n6 s13) = true := by decide +kernel
theorem okS13C : edgeOk2 (σOf (c13 0) wS13.S0) s13 (c13 0) 3 wS13.S0 (limOf s13) = true := by decide +kernel
theorem covS13C : s13.dirty.all (covered (σOf (c13 0) wS13.S0) [] s13 (c13 0)) = true := by decide +kernel
theorem okC13ab : edgeOk2 (σOf (c13 1) wC13a.S0) (c13 0) (c13 1) 3 wC13a.S0 (limOf (c13 0)) = true := by
  decide +kernel
theorem covC13ab : (c13 0).dirty.all (covered (σOf (c13 1) wC13a.S0) [] (c13 0) (c13 1)) = true := by decide +kernel
theorem okC13bc : edgeOk2 (σOf (c13 2) wC13b.S0) (c13 1) (c13 2) 3 wC13b.S0 (limOf (c13 1)) = true := by
  decide +kernel
theorem covC13bc : (c13 1).dirty.all (covered (σOf (c13 2) wC13b.S0) [] (c13 1) (c13 2)) = true := by decide +kernel
theorem okC13N9 : edgeOk2 (σOf n9 wC13c.S0) (c13 2) n9 2 wC13c.S0 (limOf (c13 2)) = true := by decide +kernel
theorem covC13N9 : (c13 2).dirty.all (covered (σOf n9 wC13c.S0) [] (c13 2) n9) = true := by decide +kernel
theorem okS9C : edgeOk2 (σOf (c9 0) wS9.S0) s9 (c9 0) 3 wS9.S0 (limOf s9) = true := by decide +kernel
theorem covS9C : s9.dirty.all (covered (σOf (c9 0) wS9.S0) [] s9 (c9 0)) = true := by decide +kernel
theorem okC9ab : edgeOk2 (σOf (c9 1) wC9a.S0) (c9 0) (c9 1) 3 wC9a.S0 (limOf (c9 0)) = true := by decide +kernel
theorem covC9ab : (c9 0).dirty.all (covered (σOf (c9 1) wC9a.S0) [] (c9 0) (c9 1)) = true := by decide +kernel
theorem okC9bc : edgeOk2 (σOf (c9 2) wC9b.S0) (c9 1) (c9 2) 3 wC9b.S0 (limOf (c9 1)) = true := by decide +kernel
theorem covC9bc : (c9 1).dirty.all (covered (σOf (c9 2) wC9b.S0) [] (c9 1) (c9 2)) = true := by decide +kernel
theorem okC9N9 : edgeOk2 (σOf n9 wC9c.S0) (c9 2) n9 2 wC9c.S0 (limOf (c9 2)) = true := by decide +kernel
theorem covC9N9 : (c9 2).dirty.all (covered (σOf n9 wC9c.S0) [] (c9 2) n9) = true := by decide +kernel

end

end ProverAsm.Bus.X64.Sort.QsU.Small
