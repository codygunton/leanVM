module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.Facts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Coll.Facts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

/-!
# `Program::new`'s collect (`.LBB188_227` to `.LBB188_309`): the walks and their edges

One walk from each of the collect's cuts (`Cuts.lean`) to the next ones, and the checks of each edge
a run takes (`edgeOk2`, `callOk2`): the leaves' states are this module's, so the checks are too. An
edge's new ghosts `σ` read the leaf's registers (`rg`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wColl := run code jt cuts coll.i coll.S
sym_walk wPa := run code jt cuts pa.i pa.S
sym_walk wAl := run code jt cuts al.i al.S
sym_walk wHd0 := run code jt cuts hd0.i hd0.S
sym_walk wHd := run code jt cuts hd.i hd.S
sym_walk wRd := run code jt cuts rd.i rd.S
sym_walk wRx0 := run code jt cuts (rx 0).i (rx 0).S
sym_walk wRx1 := run code jt cuts (rx 1).i (rx 1).S
sym_walk wRx7 := run code jt cuts (rx 7).i (rx 7).S
sym_walk wRt := run code jt cuts rt.i rt.S
sym_walk wCl := run code jt cuts cl.i cl.S
sym_walk wCc := run code jt cuts cc.i cc.S
sym_walk wCa := run code jt cuts ca.i ca.S
sym_walk wNr := run code jt cuts nr.i nr.S
sym_walk wNx0 := run code jt cuts (nx 0).i (nx 0).S
sym_walk wNx1 := run code jt cuts (nx 1).i (nx 1).S
sym_walk wNx7 := run code jt cuts (nx 7).i (nx 7).S
sym_walk wSt := run code jt cuts st.i st.S
sym_walk wSt2 := run code jt cuts st2.i st2.S
sym_walk wZ := run code jt cuts z.i z.S
sym_walk wZl := run code jt cuts zl.i zl.S
sym_walk wZa := run code jt cuts za.i za.S
sym_walk wZc := run code jt cuts zc.i zc.S
sym_walk wZf := run code jt cuts zf.i zf.S
sym_walk wZd := run code jt cuts zd.i zd.S
sym_walk wZx0 := run code jt cuts (zx 0).i (zx 0).S
sym_walk wZx1 := run code jt cuts (zx 1).i (zx 1).S
sym_walk wZx7 := run code jt cuts (zx 7).i (zx 7).S

/-! ## The edges

Each edge's new ghosts `σ` are the leaf's registers, written out. -/

/-- The map's length as the code computes it: `32(%rsp)`, or `0` (RBX) for no root. -/
abbrev lenS : Sym :=
  .ite (.cmp .eq .W64 (.bin .and .W64 (.var 69) (.var 69)) (.lit 0)) (.var 69) (.var 71)

/-- The front's tag (R15's low byte): set when there is a root. -/
abbrev tagS : Sym :=
  .bin .merge .W8 (.reg .r15)
    (.ite (.not (.cmp .eq .W64 (.bin .and .W64 (.var 69) (.var 69)) (.lit 0))) (.lit 1) (.lit 0))

/-- `x + 1`. -/
abbrev inc (x : Sym) : Sym := .bin .add .W64 x (.lit 1)

/-- `addq $-8, x`. -/
abbrev dec8 (x : Sym) : Sym := .bin .add .W64 (.lit 18446744073709551608) x

/-- The node's first edge: `368(x)`. -/
abbrev e368 (r : Nat) : Sym := .load r 368 8

/-- The edge after the entry `R15` of the node at region `11`: `376 + x + 8 R15`. -/
abbrev slotE : Sym := .bin .add .W64 (.lit 376) (.bin .add .W64 (.ptr 11 0) (.bin .mul .W64 (.var 79) (.lit 8)))

abbrev σPa : List (Nat × Sym) := [(82, .bin .shl .W64 lenS (.lit 5)), (77, lenS), (79, tagS)]
theorem e_pa : edgeOk2 σPa coll pa 11 wColl.S6 [(0, 0, fsz)] = true := by decide +kernel
abbrev σL : List (Nat × Sym) := [(77, lenS), (106, .lit 0), (73, .lit 8)]
theorem e_c_zf : edgeOk2 σL coll zf0 11 wColl.S1 [(0, 0, fsz)] = true := by decide +kernel
abbrev σLz : List (Nat × Sym) := (75, .var 69) :: σL
theorem e_c_z2 : edgeOk2 σLz coll z 11 wColl.S2 [(0, 0, fsz)] = true := by decide +kernel
abbrev σLx : List (Nat × Sym) := (75, .var 69) :: (82, .var 70) :: σL
theorem e_c_zx : edgeOk2 σLx coll (zx 0) 11 wColl.S3 [(0, 0, fsz)] = true := by decide +kernel
abbrev σLd : List (Nat × Sym) := (75, .var 69) :: (83, .lit 0) :: (82, .bin .and .W64 (.var 70) (.lit 7)) :: σL
theorem e_c_zd : edgeOk2 σLd coll zd 11 wColl.S4 [(0, 0, fsz)] = true := by decide +kernel
theorem e_pa_al : callOk2 [] [(.rax, 73)] [] pa al 11 wPa.S0 [(0, 0, 8)] [] [] = true := by decide +kernel
theorem e_al_hd0 : edgeOk2 [(78, .var 71)] al hd0 11 wAl.S4 [(0, 0, fsz)] = true := by decide +kernel
abbrev σH0 : List (Nat × Sym) := [(78, .bin .sub .W64 (.var 78) (.lit 1))]
theorem e_h0_rt : edgeOk2 ((75, .var 69) :: σH0) hd0 rt 11 wHd0.S1 [(0, 0, fsz)] = true := by decide +kernel
theorem e_h0_rx : edgeOk2 ((75, .var 69) :: (82, .var 70) :: σH0) hd0 (rx 0) 11 wHd0.S2 [(0, 0, fsz)] = true := by
  decide +kernel
theorem e_h0_rd : edgeOk2 ((75, .var 69) :: (83, .lit 0) :: (82, .bin .and .W64 (.var 70) (.lit 7)) :: σH0) hd0 rd 11
    wHd0.S3 [(0, 0, fsz)] = true := by decide +kernel
theorem e_h_cl : edgeOk2 ((81, .lit 0) :: σH0) hd cl 11 wHd.S4 [(0, 0, fsz)] = true := by decide +kernel
theorem e_h_st : edgeOk2 ((76, inc (.var 76)) :: (84, .ptr 11 0) :: (79, .var 76) :: σH0) hd st 11 wHd.S5
    [(0, 0, fsz)] = true := by decide +kernel
theorem e_rd_rd : edgeOk2 [(83, inc (.var 83)), (75, e368 11)] rd rd 11 wRd.S0 [] = true := by decide +kernel
theorem e_rd_rt : edgeOk2 [(75, e368 11)] rd rt 11 wRd.S1 [] = true := by decide +kernel
theorem e_rd_rx : edgeOk2 [(82, .bin .sub .W64 (.var 70) (inc (.var 83))), (75, e368 11)] rd (rx 0) 11 wRd.S1 [] =
    true := by decide +kernel
theorem e_rx0 : edgeOk2 [(75, e368 11)] (rx 0) (rx 1) 11 wRx0.S0 [] = true := by decide +kernel
theorem e_rx1 : edgeOk2 [(75, e368 11)] (rx 1) (rx 2) 11 wRx1.S0 [] = true := by decide +kernel
theorem e_rx7_rx : edgeOk2 [(82, dec8 (.var 82)), (75, e368 11)] (rx 7) (rx 0) 11 wRx7.S0 [] = true := by
  decide +kernel
theorem e_rx7_rt : edgeOk2 [(75, e368 11)] (rx 7) rt 11 wRx7.S0 [] = true := by decide +kernel
theorem e_rt_st : edgeOk2 [(76, .lit 1), (84, .ptr 11 0), (79, .lit 0), (74, .lit 0)] rt st 11 wRt.S0
    [(0, 0, fsz)] = true := by decide +kernel
theorem e_rt_cl : edgeOk2 [(81, .lit 0), (74, .lit 0)] rt cl 11 wRt.S1 [(0, 0, fsz)] = true := by decide +kernel
abbrev σCc : List (Nat × Sym) :=
  [(89, .ptr 11 0), (88, .load 11 0 8), (79, .un (.zext .W16) .W32 (.load 11 360 2)), (81, inc (.var 81))]
theorem e_cl_cc : edgeOk2 σCc cl cc 11 wCl.S1 [] = true := by decide +kernel
theorem e_cc_ca : callOk2 [] [] [] cc ca 12 wCc.S0 [(0, 0, 8)] [] [] = true := by decide +kernel
theorem e_ca_cl : edgeOk2 [(75, .var 88)] ca cl 11 wCa.S0 [] = true := by decide +kernel
theorem e_ca_nx : edgeOk2 [(75, slotE), (84, .var 88), (82, .var 81)] ca (nx 0) 11 wCa.S3 [] = true := by
  decide +kernel
theorem e_ca_nr : edgeOk2 [(75, slotE), (84, .var 88), (82, .bin .and .W64 (.var 81) (.lit 7)), (83, .lit 0)] ca nr 11
    wCa.S4 [] = true := by decide +kernel
theorem e_nr_nr : edgeOk2 [(75, .bin .add .W64 (.load 11 0 8) (.lit 368)), (83, inc (.var 83))] nr nr 11 wNr.S0 [] =
    true := by decide +kernel
theorem e_nr_st : edgeOk2 [(75, .load 11 0 8), (76, .lit 0)] nr st 11 wNr.S1 [] = true := by decide +kernel
theorem e_nr_nx : edgeOk2 [(75, .bin .add .W64 (.load 11 0 8) (.lit 368)),
    (82, .bin .sub .W64 (.var 81) (inc (.var 83)))] nr (nx 0) 11 wNr.S2 [] = true := by decide +kernel
theorem e_nx0 : edgeOk2 [(75, .load 11 0 8)] (nx 0) (nx 1) 11 wNx0.S0 [] = true := by decide +kernel
theorem e_nx1 : edgeOk2 [(75, e368 11)] (nx 1) (nx 2) 11 wNx1.S0 [] = true := by decide +kernel
theorem e_nx7_nx : edgeOk2 [(75, .bin .add .W64 (e368 11) (.lit 368)), (82, dec8 (.var 82))] (nx 7) (nx 0) 11
    wNx7.S0 [] = true := by decide +kernel
theorem e_nx7_st : edgeOk2 [(75, e368 11), (76, .lit 0)] (nx 7) st 11 wNx7.S1 [] = true := by decide +kernel
abbrev σSt : List (Nat × Sym) :=
  [(86, .loadx 12 96 (.bin .mul .W64 idx3S (.lit 8)) 8),
    (87, .bin .add .W64 (.lit 96) (.bin .add .W64 (.ptr 12 0) (.bin .mul .W64 idx3S (.lit 8)))), (85, slotS)]
theorem e_st_st2 : edgeOk2 σSt st st2 11 wSt.S1 [(0, 0, fsz)] = true := by decide +kernel
theorem e_st2_hd : edgeOk2 [(79, .bin .merge .W8 (.var 79) (.lit 1)), (74, inc (.var 74))] st2 hd 11 wSt2.S0
    [(0, 0, fsz), (14, 0, 32)] = true := by decide +kernel
theorem e_st2_z : edgeOk2 [(106, .var 77)] st2 z 11 wSt2.S1 [(0, 0, fsz), (14, 0, 32)] = true := by
  decide +kernel
theorem e_z_zc : edgeOk2 [(89, .ptr 11 0)] z zc 11 wZ.S0 [] = true := by decide +kernel
theorem e_z_zl : edgeOk2 [(89, .ptr 11 0), (88, .load 11 0 8)] z zl 11 wZ.S1 [] = true := by decide +kernel
theorem e_zl_za : callOk2 [] [] [] zl za 12 wZl.S0 [(0, 0, 8)] [] [] = true := by decide +kernel
theorem e_za_zl : edgeOk2 [(89, .ptr 11 0), (88, .load 11 0 8)] za zl 11 wZa.S0 [] = true := by decide +kernel
theorem e_za_zc : edgeOk2 [(89, .ptr 11 0)] za zc 11 wZa.S1 [] = true := by decide +kernel
theorem e_zc_zf : callOk2 [] [] [] zc zf0 11 wZc.S0 [(0, 0, 8)] [] [] = true := by decide +kernel
theorem e_zf_srt : edgeOk2 [] zf srt 11 wZf.S0 [(0, 0, fsz)] = true := by decide +kernel
theorem e_zd_zd : edgeOk2 [(83, inc (.var 83)), (75, e368 11)] zd zd 11 wZd.S0 [] = true := by decide +kernel
theorem e_zd_z : edgeOk2 [(75, e368 11)] zd z 11 wZd.S1 [] = true := by decide +kernel
theorem e_zd_zx : edgeOk2 [(75, e368 11), (82, .bin .sub .W64 (.var 70) (inc (.var 83)))] zd (zx 0) 11 wZd.S1 [] =
    true := by decide +kernel
theorem e_zx0 : edgeOk2 [(75, e368 11)] (zx 0) (zx 1) 11 wZx0.S0 [] = true := by decide +kernel
theorem e_zx1 : edgeOk2 [(75, e368 11)] (zx 1) (zx 2) 11 wZx1.S0 [] = true := by decide +kernel
theorem e_zx7_zx : edgeOk2 [(75, e368 11), (82, dec8 (.var 82))] (zx 7) (zx 0) 11 wZx7.S0 [] = true := by
  decide +kernel
theorem e_zx7_z : edgeOk2 [(75, e368 11)] (zx 7) z 11 wZx7.S0 [] = true := by decide +kernel

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
