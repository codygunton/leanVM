module

public import ProverAsm.Bus.X64.Sort.QsU.Small.Cuts
public import ProverAsm.Bus.X64.Sort.QsL.Edges
public import ProverAsm.Bus.X64.Sort.NetSym
public import ProverAsm.Commit.X64.Finish.Kit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.QsU.Small.Cuts

/-!
# `small_sort_network`'s walks and their checks

Each cut's walk (`sym_walk`), and, by the kernel on the walks' states, each edge's check (`edgeOk2` under the ghosts
`QsL.σOf` reads from the target cut, the leaf's writes within the source's writable bytes `QsL.limOf`), the frame's
dirty range carried (`covered`), the call of `memcpy` (`callOk2`), the return (`exitOk`) and the cuts `Qs.AtQ.shrink`
takes (`ShrinkOk`). A network's values (`netOk`): each ghost of the next cut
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
sym_walk wN9 := run code jt cutsN n9.i n9.S
sym_walk wIa := run code jt cutsN ia.i ia.S
sym_walk wIb := run code jt cutsN ib.i ib.S
sym_walk wIc := run code jt cutsN ic.i ic.S
sym_walk wIe := run code jt cutsN ie.i ie.S
sym_walk wN20 := run code jt cutsN n20.i n20.S
sym_walk wM653 := run code jt cutsN m653.i m653.S
sym_walk wMg := run code jt cutsN mg.i mg.S
sym_walk wOd := run code jt cutsN od.i od.S
sym_walk wCpF := run code jt cutsN cpF.i cpF.S
sym_walk wCr := run code jt cutsN cr.i cr.S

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

theorem okSmCr : edgeOk2 (σOf cr wSm.S0) sm cr 2 wSm.S0 (limOf sm) = true := by decide +kernel
theorem covSmCr : sm.dirty.all (covered (σOf cr wSm.S0) [] sm cr) = true := by decide +kernel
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


/-! ## The insertion's edges -/

theorem okN9N20 : edgeOk2 (σOf n20 wN9.S0) n9 n20 2 wN9.S0 (limOf n9) = true := by decide +kernel
theorem covN9N20 : n9.dirty.all (covered (σOf n20 wN9.S0) [] n9 n20) = true := by decide +kernel
theorem okN9Ia : edgeOk2 (σOf ia wN9.S1) n9 ia 2 wN9.S1 (limOf n9) = true := by decide +kernel
theorem covN9Ia : n9.dirty.all (covered (σOf ia wN9.S1) [] n9 ia) = true := by decide +kernel
theorem okIaN20 : edgeOk2 (σOf n20 wIa.S0) ia n20 2 wIa.S0 (limOf ia) = true := by decide +kernel
theorem covIaN20 : ia.dirty.all (covered (σOf n20 wIa.S0) [] ia n20) = true := by decide +kernel
theorem okIaIa : edgeOk2 (σOf ia wIa.S0) ia ia 2 wIa.S0 (limOf ia) = true := by decide +kernel
theorem covIaIa : ia.dirty.all (covered (σOf ia wIa.S0) [] ia ia) = true := by decide +kernel
theorem okIaIb : edgeOk2 (σOf ib wIa.S1) ia ib 2 wIa.S1 (limOf ia) = true := by decide +kernel
theorem covIaIb : ia.dirty.all (covered (σOf ib wIa.S1) [] ia ib) = true := by decide +kernel
theorem okIbIe : edgeOk2 (σOf ie wIb.S0) ib ie 2 wIb.S0 (limOf ib) = true := by decide +kernel
theorem covIbIe : ib.dirty.all (covered (σOf ie wIb.S0) [] ib ie) = true := by decide +kernel
theorem okIbIc : edgeOk2 (σOf ic wIb.S1) ib ic 2 wIb.S1 (limOf ib) = true := by decide +kernel
theorem covIbIc : ib.dirty.all (covered (σOf ic wIb.S1) [] ib ic) = true := by decide +kernel
theorem okIcIb : edgeOk2 (σOf ib wIc.S0) ic ib 2 wIc.S0 (limOf ic) = true := by decide +kernel
theorem covIcIb : ic.dirty.all (covered (σOf ib wIc.S0) [] ic ib) = true := by decide +kernel
theorem okIcIe : edgeOk2 (σOf ie wIc.S1) ic ie 2 wIc.S1 (limOf ic) = true := by decide +kernel
theorem covIcIe : ic.dirty.all (covered (σOf ie wIc.S1) [] ic ie) = true := by decide +kernel
theorem okIeN20 : edgeOk2 (σOf n20 wIe.S0) ie n20 2 wIe.S0 (limOf ie) = true := by decide +kernel
theorem covIeN20 : ie.dirty.all (covered (σOf n20 wIe.S0) [] ie n20) = true := by decide +kernel
theorem okIeIa : edgeOk2 (σOf ia wIe.S0) ie ia 2 wIe.S0 (limOf ie) = true := by decide +kernel
theorem covIeIa : ie.dirty.all (covered (σOf ia wIe.S0) [] ie ia) = true := by decide +kernel
theorem okN20N6 : edgeOk2 (σOf n6 wN20.S1) n20 n6 2 wN20.S1 (limOf n20) = true := by decide +kernel
theorem covN20N6 : n20.dirty.all (covered (σOf n6 wN20.S1) [] n20 n6) = true := by decide +kernel
theorem okN20Cr : edgeOk2 (σOf cr wN20.S0) n20 cr 2 wN20.S0 (limOf n20) = true := by decide +kernel
theorem covN20Cr : n20.dirty.all (covered (σOf cr wN20.S0) [] n20 cr) = true := by decide +kernel

/-! ## The merge's edges -/

theorem okN20T653 : edgeOk2 (σOf t653 wN20.S1) n20 t653 2 wN20.S1 (limOf n20) = true := by decide +kernel
theorem covN20T653 : n20.dirty.all (covered (σOf t653 wN20.S1) [] n20 t653) = true := by decide +kernel
theorem okM653Mg : edgeOk2 (σOf mg wM653.S0) m653 mg 2 wM653.S0 (limOf m653) = true := by decide +kernel
theorem covM653Mg : m653.dirty.all (covered (σOf mg wM653.S0) [] m653 mg) = true := by decide +kernel
theorem okMgMg : edgeOk2 (σOf mg wMg.S0) mg mg 2 wMg.S0 (limOf mg) = true := by decide +kernel
theorem covMgMg : mg.dirty.all (covered (σOf mg wMg.S0) [] mg mg) = true := by decide +kernel
theorem okMgOd : edgeOk2 (σOf od wMg.S1) mg od 2 wMg.S1 (limOf mg) = true := by decide +kernel
theorem covMgOd : mg.dirty.all (covered (σOf od wMg.S1) [] mg od) = true := by decide +kernel
theorem okMgCp2 : edgeOk2 (σOf cp wMg.S2) mg cp 2 wMg.S2 (limOf mg) = true := by decide +kernel
theorem covMgCp2 : mg.dirty.all (covered (σOf cp wMg.S2) [] mg cp) = true := by decide +kernel
theorem okMgCp3 : edgeOk2 (σOf cp wMg.S3) mg cp 2 wMg.S3 (limOf mg) = true := by decide +kernel
theorem covMgCp3 : mg.dirty.all (covered (σOf cp wMg.S3) [] mg cp) = true := by decide +kernel
theorem okOdCp0 : edgeOk2 (σOf cp wOd.S0) od cp 2 wOd.S0 (limOf od) = true := by decide +kernel
theorem covOdCp0 : od.dirty.all (covered (σOf cp wOd.S0) [] od cp) = true := by decide +kernel
theorem okOdCp1 : edgeOk2 (σOf cp wOd.S1) od cp 2 wOd.S1 (limOf od) = true := by decide +kernel
theorem covOdCp1 : od.dirty.all (covered (σOf cp wOd.S1) [] od cp) = true := by decide +kernel
theorem regsCpF : wCpF.S0.reg .rdi = some (.var 20) ∧ wCpF.S0.reg .rsi = some (.ptr 0 80) ∧
    wCpF.S0.reg .rdx = some (.bin .shl .W64 (.var 21) (.lit 3)) ∧ wCpF.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel
theorem wwCpF : writesWithin wCpF.S0 [(0, 0, 8)] = true := by decide +kernel
theorem okCpFCr : callOk2 (σOf cr wCpF.S0) [] [] cpF cr 2 wCpF.S0 (limOf cpF) [] [] = true := by decide +kernel
theorem okCrRet : exitOk F cr.toCut wCr.S0 (.var 16) (limOf cr) = true := by decide +kernel
theorem shrT653 : Qs.ShrinkOk t653 F dF = true := by decide +kernel
theorem shrCpF : Qs.ShrinkOk cpF F dF = true := by decide +kernel

end

end ProverAsm.Bus.X64.Sort.QsU.Small
