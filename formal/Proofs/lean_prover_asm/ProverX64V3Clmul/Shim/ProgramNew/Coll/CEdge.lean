module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.Facts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Coll.Facts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew
import Elf.X64.Sym.Cfg.EdgeFast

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
sym_walk wRx2 := run code jt cuts (rx 2).i (rx 2).S
sym_walk wRx3 := run code jt cuts (rx 3).i (rx 3).S
sym_walk wRx4 := run code jt cuts (rx 4).i (rx 4).S
sym_walk wRx5 := run code jt cuts (rx 5).i (rx 5).S
sym_walk wRx6 := run code jt cuts (rx 6).i (rx 6).S
sym_walk wNx2 := run code jt cuts (nx 2).i (nx 2).S
sym_walk wNx3 := run code jt cuts (nx 3).i (nx 3).S
sym_walk wNx4 := run code jt cuts (nx 4).i (nx 4).S
sym_walk wNx5 := run code jt cuts (nx 5).i (nx 5).S
sym_walk wNx6 := run code jt cuts (nx 6).i (nx 6).S
sym_walk wZx2 := run code jt cuts (zx 2).i (zx 2).S
sym_walk wZx3 := run code jt cuts (zx 3).i (zx 3).S
sym_walk wZx4 := run code jt cuts (zx 4).i (zx 4).S
sym_walk wZx5 := run code jt cuts (zx 5).i (zx 5).S
sym_walk wZx6 := run code jt cuts (zx 6).i (zx 6).S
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
theorem e_pa : edgeOk2 σPa coll pa 11 wColl.S6 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
abbrev σL : List (Nat × Sym) := [(77, lenS), (106, .lit 0), (73, .lit 8)]
theorem e_c_zf : edgeOk2 σL coll zf0 11 wColl.S1 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
abbrev σLz : List (Nat × Sym) := (75, .var 69) :: σL
theorem e_c_z2 : edgeOk2 σLz coll z 11 wColl.S2 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
abbrev σLx : List (Nat × Sym) := (75, .var 69) :: (82, .var 70) :: σL
theorem e_c_zx : edgeOk2 σLx coll (zx 0) 11 wColl.S3 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
abbrev σLd : List (Nat × Sym) := (75, .var 69) :: (83, .lit 0) :: (82, .bin .and .W64 (.var 70) (.lit 7)) :: σL
theorem e_c_zd : edgeOk2 σLd coll zd 11 wColl.S4 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_pa_al : callOk2 [] [(.rax, 73)] [] pa al 11 wPa.S0 [(0, 0, 8)] [] [] = true := by decide +kernel
theorem e_al_hd0 : edgeOk2 [(78, .var 71)] al hd0 11 wAl.S4 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
abbrev σH0 : List (Nat × Sym) := [(78, .bin .sub .W64 (.var 78) (.lit 1))]
theorem e_h0_rt : edgeOk2 ((74, .lit 0) :: (75, .var 69) :: σH0) hd0 rt 11 wHd0.S1 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_h0_rx : edgeOk2 ((74, .lit 0) :: (75, .var 69) :: (82, .var 70) :: σH0) hd0 (rx 0) 11 wHd0.S2 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_h0_rd : edgeOk2 ((74, .lit 0) :: (75, .var 69) :: (83, .lit 0) :: (82, .bin .and .W64 (.var 70) (.lit 7)) :: σH0) hd0 rd 11
    wHd0.S3 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_h_cl : edgeOk2 ((81, .lit 0) :: σH0) hd cl 11 wHd.S4 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_h_st : edgeOk2 ((76, inc (.var 76)) :: (84, .ptr 11 0) :: (79, .var 76) :: σH0) hd st 11 wHd.S5
    [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_rd_rd : edgeOk2 [(83, inc (.var 83)), (75, e368 11)] rd rd 11 wRd.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_rd_rt : edgeOk2 [(75, e368 11)] rd rt 11 wRd.S1 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_rd_rx : edgeOk2 [(82, .bin .sub .W64 (.var 70) (inc (.var 83))), (75, e368 11)] rd (rx 0) 11 wRd.S1 [] =
    true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_rx0 : edgeOk2 [(75, e368 11)] (rx 0) (rx 1) 11 wRx0.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_rx1 : edgeOk2 [(75, e368 11)] (rx 1) (rx 2) 11 wRx1.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_rx7_rx : edgeOk2 [(82, dec8 (.var 82)), (75, e368 11)] (rx 7) (rx 0) 11 wRx7.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_rx7_rt : edgeOk2 [(75, e368 11)] (rx 7) rt 11 wRx7.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_rt_st : edgeOk2 [(76, .lit 1), (84, .ptr 11 0), (79, .lit 0), (74, .lit 0)] rt st 11 wRt.S0
    [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_rt_cl : edgeOk2 [(81, .lit 0), (74, .lit 0)] rt cl 11 wRt.S1 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
abbrev σCc : List (Nat × Sym) :=
  [(89, .ptr 11 0), (88, .load 11 0 8), (79, .un (.zext .W16) .W32 (.load 11 360 2)), (81, inc (.var 81))]
theorem e_cl_cc : edgeOk2 σCc cl cc 11 wCl.S1 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_cc_ca : callOk2 [] [] [] cc ca 12 wCc.S0 [(0, 0, 8)] [] [] = true := by decide +kernel
theorem e_ca_cl : edgeOk2 [(75, .var 88)] ca cl 11 wCa.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_ca_nx : edgeOk2 [(75, slotE), (84, .var 88), (82, .var 81)] ca (nx 0) 11 wCa.S3 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_ca_nr : edgeOk2 [(75, slotE), (84, .var 88), (82, .bin .and .W64 (.var 81) (.lit 7)), (83, .lit 0)] ca nr 11
    wCa.S4 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_nr_nr : edgeOk2 [(75, .bin .add .W64 (.load 11 0 8) (.lit 368)), (83, inc (.var 83))] nr nr 11 wNr.S0 [] =
    true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_nr_st : edgeOk2 [(75, .load 11 0 8), (76, .lit 0)] nr st 11 wNr.S1 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_nr_nx : edgeOk2 [(75, .bin .add .W64 (.load 11 0 8) (.lit 368)),
    (82, .bin .sub .W64 (.var 81) (inc (.var 83)))] nr (nx 0) 11 wNr.S2 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_nx0 : edgeOk2 [(75, .load 11 0 8)] (nx 0) (nx 1) 11 wNx0.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_nx1 : edgeOk2 [(75, e368 11)] (nx 1) (nx 2) 11 wNx1.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_nx7_nx : edgeOk2 [(75, .bin .add .W64 (e368 11) (.lit 368)), (82, dec8 (.var 82))] (nx 7) (nx 0) 11
    wNx7.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_nx7_st : edgeOk2 [(75, e368 11), (76, .lit 0)] (nx 7) st 11 wNx7.S1 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
abbrev σSt : List (Nat × Sym) :=
  [(86, .loadx 12 96 (.bin .mul .W64 idx3S (.lit 8)) 8),
    (87, .bin .add .W64 (.lit 96) (.bin .add .W64 (.ptr 12 0) (.bin .mul .W64 idx3S (.lit 8)))), (85, slotS)]
theorem e_st_st2 : edgeOk2 σSt st st2 11 wSt.S1 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_st2_hd : edgeOk2 [(79, .bin .merge .W8 (.var 79) (.lit 1)), (74, inc (.var 74))] st2 hd 11 wSt2.S0
    [(0, 0, fsz), (14, 0, 32)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_st2_z : edgeOk2 [(106, .var 77)] st2 z 11 wSt2.S1 [(0, 0, fsz), (14, 0, 32)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_z_zc : edgeOk2 [(89, .ptr 11 0)] z zc 11 wZ.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_z_zl : edgeOk2 [(89, .ptr 11 0), (88, .load 11 0 8)] z zl 11 wZ.S1 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_zl_za : callOk2 [] [] [] zl za 12 wZl.S0 [(0, 0, 8)] [] [] = true := by decide +kernel
theorem e_za_zl : edgeOk2 [(89, .ptr 11 0), (88, .load 11 0 8)] za zl 11 wZa.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_za_zc : edgeOk2 [(89, .ptr 11 0)] za zc 11 wZa.S1 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_zc_zf : callOk2 [] [] [] zc zf0 11 wZc.S0 [(0, 0, 8)] [] [] = true := by decide +kernel
theorem e_zf_srt : edgeOk2 [] zf srt 11 wZf.S0 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_zd_zd : edgeOk2 [(83, inc (.var 83)), (75, e368 11)] zd zd 11 wZd.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_zd_z : edgeOk2 [(75, e368 11)] zd z 11 wZd.S1 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_zd_zx : edgeOk2 [(75, e368 11), (82, .bin .sub .W64 (.var 70) (inc (.var 83)))] zd (zx 0) 11 wZd.S1 [] =
    true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_zx0 : edgeOk2 [(75, e368 11)] (zx 0) (zx 1) 11 wZx0.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_zx1 : edgeOk2 [(75, e368 11)] (zx 1) (zx 2) 11 wZx1.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_zx7_zx : edgeOk2 [(75, e368 11), (82, dec8 (.var 82))] (zx 7) (zx 0) 11 wZx7.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem e_zx7_z : edgeOk2 [(75, e368 11)] (zx 7) z 11 wZx7.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-! ## The descents' one-leaf walks -/

theorem wrx_1 : run code jt cuts (rx 1).i (rx 1).S = some [⟨[], wRx1.S0, .at (rx 2).i⟩] := by
  rw [wRx1]; rfl
theorem e_rx1w : writesWithin wRx1.S0 [] = true := by decide +kernel
theorem wrx_2 : run code jt cuts (rx 2).i (rx 2).S = some [⟨[], wRx2.S0, .at (rx 3).i⟩] := by
  rw [wRx2]; rfl
theorem e_rx2w : writesWithin wRx2.S0 [] = true := by decide +kernel
theorem e_rx2 : edgeOk2 [(75, e368 11)] (rx 2) (rx 3) 11 wRx2.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem wrx_3 : run code jt cuts (rx 3).i (rx 3).S = some [⟨[], wRx3.S0, .at (rx 4).i⟩] := by
  rw [wRx3]; rfl
theorem e_rx3w : writesWithin wRx3.S0 [] = true := by decide +kernel
theorem e_rx3 : edgeOk2 [(75, e368 11)] (rx 3) (rx 4) 11 wRx3.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem wrx_4 : run code jt cuts (rx 4).i (rx 4).S = some [⟨[], wRx4.S0, .at (rx 5).i⟩] := by
  rw [wRx4]; rfl
theorem e_rx4w : writesWithin wRx4.S0 [] = true := by decide +kernel
theorem e_rx4 : edgeOk2 [(75, e368 11)] (rx 4) (rx 5) 11 wRx4.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem wrx_5 : run code jt cuts (rx 5).i (rx 5).S = some [⟨[], wRx5.S0, .at (rx 6).i⟩] := by
  rw [wRx5]; rfl
theorem e_rx5w : writesWithin wRx5.S0 [] = true := by decide +kernel
theorem e_rx5 : edgeOk2 [(75, e368 11)] (rx 5) (rx 6) 11 wRx5.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem wrx_6 : run code jt cuts (rx 6).i (rx 6).S = some [⟨[], wRx6.S0, .at (rx 7).i⟩] := by
  rw [wRx6]; rfl
theorem e_rx6w : writesWithin wRx6.S0 [] = true := by decide +kernel
theorem e_rx6 : edgeOk2 [(75, e368 11)] (rx 6) (rx 7) 11 wRx6.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem wnx_1 : run code jt cuts (nx 1).i (nx 1).S = some [⟨[], wNx1.S0, .at (nx 2).i⟩] := by
  rw [wNx1]; rfl
theorem e_nx1w : writesWithin wNx1.S0 [] = true := by decide +kernel
theorem wnx_2 : run code jt cuts (nx 2).i (nx 2).S = some [⟨[], wNx2.S0, .at (nx 3).i⟩] := by
  rw [wNx2]; rfl
theorem e_nx2w : writesWithin wNx2.S0 [] = true := by decide +kernel
theorem e_nx2 : edgeOk2 [(75, e368 11)] (nx 2) (nx 3) 11 wNx2.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem wnx_3 : run code jt cuts (nx 3).i (nx 3).S = some [⟨[], wNx3.S0, .at (nx 4).i⟩] := by
  rw [wNx3]; rfl
theorem e_nx3w : writesWithin wNx3.S0 [] = true := by decide +kernel
theorem e_nx3 : edgeOk2 [(75, e368 11)] (nx 3) (nx 4) 11 wNx3.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem wnx_4 : run code jt cuts (nx 4).i (nx 4).S = some [⟨[], wNx4.S0, .at (nx 5).i⟩] := by
  rw [wNx4]; rfl
theorem e_nx4w : writesWithin wNx4.S0 [] = true := by decide +kernel
theorem e_nx4 : edgeOk2 [(75, e368 11)] (nx 4) (nx 5) 11 wNx4.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem wnx_5 : run code jt cuts (nx 5).i (nx 5).S = some [⟨[], wNx5.S0, .at (nx 6).i⟩] := by
  rw [wNx5]; rfl
theorem e_nx5w : writesWithin wNx5.S0 [] = true := by decide +kernel
theorem e_nx5 : edgeOk2 [(75, e368 11)] (nx 5) (nx 6) 11 wNx5.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem wnx_6 : run code jt cuts (nx 6).i (nx 6).S = some [⟨[], wNx6.S0, .at (nx 7).i⟩] := by
  rw [wNx6]; rfl
theorem e_nx6w : writesWithin wNx6.S0 [] = true := by decide +kernel
theorem e_nx6 : edgeOk2 [(75, e368 11)] (nx 6) (nx 7) 11 wNx6.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem wzx_1 : run code jt cuts (zx 1).i (zx 1).S = some [⟨[], wZx1.S0, .at (zx 2).i⟩] := by
  rw [wZx1]; rfl
theorem e_zx1w : writesWithin wZx1.S0 [] = true := by decide +kernel
theorem wzx_2 : run code jt cuts (zx 2).i (zx 2).S = some [⟨[], wZx2.S0, .at (zx 3).i⟩] := by
  rw [wZx2]; rfl
theorem e_zx2w : writesWithin wZx2.S0 [] = true := by decide +kernel
theorem e_zx2 : edgeOk2 [(75, e368 11)] (zx 2) (zx 3) 11 wZx2.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem wzx_3 : run code jt cuts (zx 3).i (zx 3).S = some [⟨[], wZx3.S0, .at (zx 4).i⟩] := by
  rw [wZx3]; rfl
theorem e_zx3w : writesWithin wZx3.S0 [] = true := by decide +kernel
theorem e_zx3 : edgeOk2 [(75, e368 11)] (zx 3) (zx 4) 11 wZx3.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem wzx_4 : run code jt cuts (zx 4).i (zx 4).S = some [⟨[], wZx4.S0, .at (zx 5).i⟩] := by
  rw [wZx4]; rfl
theorem e_zx4w : writesWithin wZx4.S0 [] = true := by decide +kernel
theorem e_zx4 : edgeOk2 [(75, e368 11)] (zx 4) (zx 5) 11 wZx4.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem wzx_5 : run code jt cuts (zx 5).i (zx 5).S = some [⟨[], wZx5.S0, .at (zx 6).i⟩] := by
  rw [wZx5]; rfl
theorem e_zx5w : writesWithin wZx5.S0 [] = true := by decide +kernel
theorem e_zx5 : edgeOk2 [(75, e368 11)] (zx 5) (zx 6) 11 wZx5.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem wzx_6 : run code jt cuts (zx 6).i (zx 6).S = some [⟨[], wZx6.S0, .at (zx 7).i⟩] := by
  rw [wZx6]; rfl
theorem e_zx6w : writesWithin wZx6.S0 [] = true := by decide +kernel
theorem e_zx6 : edgeOk2 [(75, e368 11)] (zx 6) (zx 7) 11 wZx6.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem wrx_0 : run code jt cuts (rx 0).i (rx 0).S = some [⟨[], wRx0.S0, .at (rx 1).i⟩] := by
  rw [wRx0]; rfl
theorem e_rx0w : writesWithin wRx0.S0 [] = true := by decide +kernel
theorem wzx_0 : run code jt cuts (zx 0).i (zx 0).S = some [⟨[], wZx0.S0, .at (zx 1).i⟩] := by
  rw [wZx0]; rfl
theorem e_zx0w : writesWithin wZx0.S0 [] = true := by decide +kernel
theorem wnx_0 : run code jt cuts (nx 0).i (nx 0).S = some [⟨[], wNx0.S0, .at (nx 1).i⟩] := by
  rw [wNx0]; rfl
theorem e_nx0w : writesWithin wNx0.S0 [] = true := by decide +kernel

theorem cov_rd_rd : (rd.dirty ++ []).all (covered [(83, .bin .add .W64 (.var 83) (.lit 1)), (75, e368 11)] [] rd rd) = true := by
  decide +kernel
theorem cov_rd_rt : (rd.dirty ++ []).all (covered [(75, e368 11)] [] rd rt) = true := by decide +kernel
theorem cov_rd_rx : (rd.dirty ++ []).all
    (covered [(82, .bin .sub .W64 (.var 70) (.bin .add .W64 (.var 83) (.lit 1))), (75, e368 11)] [] rd (rx 0)) = true := by
  decide +kernel
theorem cov_rx7_rx : ((rx 7).dirty ++ []).all (covered [(82, dec8 (.var 82)), (75, e368 11)] [] (rx 7) (rx 0)) =
    true := by decide +kernel
theorem cov_rx7_rt : ((rx 7).dirty ++ []).all (covered [(75, e368 11)] [] (rx 7) rt) = true := by
  decide +kernel
theorem ww_rd0 : writesWithin wRd.S0 [] = true := by decide +kernel
theorem ww_rd1 : writesWithin wRd.S1 [] = true := by decide +kernel
theorem ww_rx7 : writesWithin wRx7.S0 [] = true := by decide +kernel


theorem cov_h0_rt : (hd0.dirty ++ [(0, 0, fsz)]).all (covered ((74, .lit 0) :: (75, .var 69) :: σH0) [] hd0 rt) =
    true := by decide +kernel
theorem cov_h0_rx : (hd0.dirty ++ [(0, 0, fsz)]).all
    (covered ((74, .lit 0) :: (75, .var 69) :: (82, .var 70) :: σH0) [] hd0 (rx 0)) = true := by decide +kernel
theorem cov_h0_rd : (hd0.dirty ++ [(0, 0, fsz)]).all
    (covered ((74, .lit 0) :: (75, .var 69) :: (83, .lit 0) :: (82, .bin .and .W64 (.var 70) (.lit 7)) :: σH0) []
      hd0 rd) = true := by decide +kernel
theorem ww_h0_1 : writesWithin wHd0.S1 [(0, 0, fsz)] = true := by decide +kernel
theorem ww_h0_2 : writesWithin wHd0.S2 [(0, 0, fsz)] = true := by decide +kernel
theorem ww_h0_3 : writesWithin wHd0.S3 [(0, 0, fsz)] = true := by decide +kernel


/-! ## The loop's edges: their covers, writes and stores -/

abbrev σHCl : List (Nat × Sym) := (81, .lit 0) :: σH0
abbrev σHSt : List (Nat × Sym) := (76, inc (.var 76)) :: (84, .ptr 11 0) :: (79, .var 76) :: σH0
abbrev σRSt : List (Nat × Sym) := [(76, .lit 1), (84, .ptr 11 0), (79, .lit 0), (74, .lit 0)]
abbrev σRCl : List (Nat × Sym) := [(81, .lit 0), (74, .lit 0)]
abbrev σCaX : List (Nat × Sym) := [(75, slotE), (84, .var 88), (82, .var 81)]
abbrev σCaR : List (Nat × Sym) :=
  [(75, slotE), (84, .var 88), (82, .bin .and .W64 (.var 81) (.lit 7)), (83, .lit 0)]
abbrev σNrR : List (Nat × Sym) := [(75, .bin .add .W64 (.load 11 0 8) (.lit 368)), (83, inc (.var 83))]
abbrev σNrS : List (Nat × Sym) := [(75, .load 11 0 8), (76, .lit 0)]
abbrev σNrX : List (Nat × Sym) :=
  [(75, .bin .add .W64 (.load 11 0 8) (.lit 368)), (82, .bin .sub .W64 (.var 81) (inc (.var 83)))]
abbrev σX7X : List (Nat × Sym) := [(75, .bin .add .W64 (e368 11) (.lit 368)), (82, dec8 (.var 82))]
abbrev σX7S : List (Nat × Sym) := [(75, e368 11), (76, .lit 0)]
abbrev σS2H : List (Nat × Sym) := [(79, .bin .merge .W8 (.var 79) (.lit 1)), (74, inc (.var 74))]
abbrev σZl : List (Nat × Sym) := [(89, .ptr 11 0), (88, .load 11 0 8)]

theorem cov_h_cl : (hd.dirty ++ [(0, 0, fsz)]).all (covered σHCl [] hd cl) = true := by decide +kernel
theorem ww_h4 : writesWithin wHd.S4 [(0, 0, fsz)] = true := by decide +kernel
theorem cov_h_st : (hd.dirty ++ [(0, 0, fsz)]).all (covered σHSt [] hd st) = true := by decide +kernel
theorem ww_h5 : writesWithin wHd.S5 [(0, 0, fsz)] = true := by decide +kernel
theorem cov_rt_st : (rt.dirty ++ [(0, 0, fsz)]).all (covered σRSt [] rt st) = true := by decide +kernel
theorem ww_rt0 : writesWithin wRt.S0 [(0, 0, fsz)] = true := by decide +kernel
theorem cov_rt_cl : (rt.dirty ++ [(0, 0, fsz)]).all (covered σRCl [] rt cl) = true := by decide +kernel
theorem ww_rt1 : writesWithin wRt.S1 [(0, 0, fsz)] = true := by decide +kernel
theorem cov_cl_cc : (cl.dirty ++ []).all (covered σCc [] cl cc) = true := by decide +kernel
theorem ww_cl1 : writesWithin wCl.S1 [] = true := by decide +kernel
theorem ww_cc : writesWithin wCc.S0 [(0, 0, 8)] = true := by decide +kernel
theorem rsp_cc : wCc.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem rdi_cc : wCc.S0.reg .rdi = some (.var 89) := by decide +kernel
theorem cov_cc_ca : (cc.dirty ++ [(0, 0, 8)] ++ []).all (covered [] [] cc ca) = true := by decide +kernel
theorem cov_ca_cl : (ca.dirty ++ []).all (covered [(75, .var 88)] [] ca cl) = true := by decide +kernel
theorem ww_ca0 : writesWithin wCa.S0 [] = true := by decide +kernel
theorem cov_ca_nx : (ca.dirty ++ []).all (covered σCaX [] ca (nx 0)) = true := by decide +kernel
theorem ww_ca3 : writesWithin wCa.S3 [] = true := by decide +kernel
theorem cov_ca_nr : (ca.dirty ++ []).all (covered σCaR [] ca nr) = true := by decide +kernel
theorem ww_ca4 : writesWithin wCa.S4 [] = true := by decide +kernel
theorem cov_nr_nr : (nr.dirty ++ []).all (covered σNrR [] nr nr) = true := by decide +kernel
theorem ww_nr0 : writesWithin wNr.S0 [] = true := by decide +kernel
theorem cov_nr_st : (nr.dirty ++ []).all (covered σNrS [] nr st) = true := by decide +kernel
theorem ww_nr1 : writesWithin wNr.S1 [] = true := by decide +kernel
theorem cov_nr_nx : (nr.dirty ++ []).all (covered σNrX [] nr (nx 0)) = true := by decide +kernel
theorem ww_nr2 : writesWithin wNr.S2 [] = true := by decide +kernel
theorem cov_nx0 : ((nx 0).dirty ++ []).all (covered [(75, .load 11 0 8)] [] (nx 0) (nx 1)) = true := by
  decide +kernel
theorem cov_nx_mid : ∀ j < 6, ((nx (j + 1)).dirty ++ []).all
    (covered [(75, e368 11)] [] (nx (j + 1)) (nx (j + 2))) = true := by decide +kernel
theorem cov_nx7_nx : ((nx 7).dirty ++ []).all (covered σX7X [] (nx 7) (nx 0)) = true := by decide +kernel
theorem ww_nx7_0 : writesWithin wNx7.S0 [] = true := by decide +kernel
theorem cov_nx7_st : ((nx 7).dirty ++ []).all (covered σX7S [] (nx 7) st) = true := by decide +kernel
theorem ww_nx7_1 : writesWithin wNx7.S1 [] = true := by decide +kernel
theorem cov_st_st2 : (st.dirty ++ [(0, 0, fsz)]).all (covered σSt [] st st2) = true := by decide +kernel
theorem ww_st1 : writesWithin wSt.S1 [(0, 0, fsz)] = true := by decide +kernel
theorem cov_st2_hd : [(0, 0, fsz), (8, 0, 56)].all (covered σS2H [] st2 hd) = true := by decide +kernel
theorem cov_st2_z : [(0, 0, fsz), (8, 0, 56)].all (covered [(106, .var 77)] [] st2 z) = true := by
  decide +kernel
theorem born_st2 : [((14 : Nat), (0 : Nat), (32 : Nat))].all
    (fun q ↦ st2.born.contains q.1 && decide (q.2.2 ≤ sizeAt st2.toCut q.1)) = true := by decide +kernel
theorem ww_st2_0 : writesWithin wSt2.S0 [(0, 0, fsz), (14, 0, 32)] = true := by decide +kernel
theorem ww_st2_1 : writesWithin wSt2.S1 [(0, 0, fsz), (14, 0, 32)] = true := by decide +kernel
theorem fw_key : ∀ t < 8, findWrite 14 (0 + t) wSt2.S0.mem =
    some (.loadx 12 8 (.bin .mul .W64 (.var 79) (.lit 8)) 8, t) := by decide +kernel
theorem fw_cap : ∀ t < 8, findWrite 14 (8 + t) wSt2.S0.mem = some (.var 86, t) := by decide +kernel
theorem fw_buf : ∀ t < 8, findWrite 14 (16 + t) wSt2.S0.mem = some (.load 13 8 8, t) := by
  decide +kernel
theorem fw_len : ∀ t < 8, findWrite 14 (24 + t) wSt2.S0.mem = some (.load 13 16 8, t) := by
  decide +kernel
theorem fw_key1 : ∀ t < 8, findWrite 14 (0 + t) wSt2.S1.mem =
    some (.loadx 12 8 (.bin .mul .W64 (.var 79) (.lit 8)) 8, t) := by decide +kernel
theorem fw_cap1 : ∀ t < 8, findWrite 14 (8 + t) wSt2.S1.mem = some (.var 86, t) := by decide +kernel
theorem fw_buf1 : ∀ t < 8, findWrite 14 (16 + t) wSt2.S1.mem = some (.load 13 8 8, t) := by
  decide +kernel
theorem fw_len1 : ∀ t < 8, findWrite 14 (24 + t) wSt2.S1.mem = some (.load 13 16 8, t) := by
  decide +kernel
theorem ww_c1 : writesWithin wColl.S1 [(0, 0, fsz)] = true := by decide +kernel
theorem ww_c2 : writesWithin wColl.S2 [(0, 0, fsz)] = true := by decide +kernel
theorem ww_c3 : writesWithin wColl.S3 [(0, 0, fsz)] = true := by decide +kernel
theorem ww_c4 : writesWithin wColl.S4 [(0, 0, fsz)] = true := by decide +kernel
theorem ww_c6 : writesWithin wColl.S6 [(0, 0, fsz)] = true := by decide +kernel
theorem ww_pa : writesWithin wPa.S0 [(0, 0, 8)] = true := by decide +kernel
theorem rsp_pa : wPa.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem rdi_pa : wPa.S0.reg .rdi = some (.var 82) := by decide +kernel
theorem rsi_pa : wPa.S0.reg .rsi = some (.lit 8) := by decide +kernel
theorem rdi_al : wAl.S5.reg .rdi = some (.lit 8) := by decide +kernel
theorem ww_al4 : writesWithin wAl.S4 [(0, 0, fsz)] = true := by decide +kernel
theorem cov_z_zc : (z.dirty ++ []).all (covered [(89, .ptr 11 0)] [] z zc) = true := by decide +kernel
theorem ww_z0 : writesWithin wZ.S0 [] = true := by decide +kernel
theorem cov_z_zl : (z.dirty ++ []).all (covered σZl [] z zl) = true := by decide +kernel
theorem ww_z1 : writesWithin wZ.S1 [] = true := by decide +kernel
theorem ww_zl : writesWithin wZl.S0 [(0, 0, 8)] = true := by decide +kernel
theorem rsp_zl : wZl.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem rdi_zl : wZl.S0.reg .rdi = some (.var 89) := by decide +kernel
theorem cov_zl_za : (zl.dirty ++ [(0, 0, 8)] ++ []).all (covered [] [] zl za) = true := by decide +kernel
theorem cov_za_zl : (za.dirty ++ []).all (covered σZl [] za zl) = true := by decide +kernel
theorem ww_za0 : writesWithin wZa.S0 [] = true := by decide +kernel
theorem cov_za_zc : (za.dirty ++ []).all (covered [(89, .ptr 11 0)] [] za zc) = true := by decide +kernel
theorem ww_za1 : writesWithin wZa.S1 [] = true := by decide +kernel
theorem ww_zc : writesWithin wZc.S0 [(0, 0, 8)] = true := by decide +kernel
theorem rsp_zc : wZc.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem rdi_zc : wZc.S0.reg .rdi = some (.var 89) := by decide +kernel
theorem cov_zc_zf : (zc.dirty ++ [(0, 0, 8)] ++ []).all (covered [] [] zc zf0) = true := by decide +kernel
theorem ww_zf : writesWithin wZf.S0 [(0, 0, fsz)] = true := by decide +kernel
theorem cov_zf_srt : (zf.dirty ++ [(0, 0, fsz)]).all (covered [] [] zf srt) = true := by decide +kernel
theorem cov_zd_zd : (zd.dirty ++ []).all (covered [(83, inc (.var 83)), (75, e368 11)] [] zd zd) = true := by
  decide +kernel
theorem ww_zd0 : writesWithin wZd.S0 [] = true := by decide +kernel
theorem cov_zd_z : (zd.dirty ++ []).all (covered [(75, e368 11)] [] zd z) = true := by decide +kernel
theorem ww_zd1 : writesWithin wZd.S1 [] = true := by decide +kernel
theorem cov_zd_zx : (zd.dirty ++ []).all
    (covered [(75, e368 11), (82, .bin .sub .W64 (.var 70) (inc (.var 83)))] [] zd (zx 0)) = true := by
  decide +kernel
theorem cov_zx_mid : ∀ j < 7, ((zx j).dirty ++ []).all (covered [(75, e368 11)] [] (zx j) (zx (j + 1))) =
    true := by decide +kernel
theorem cov_zx7_zx : ((zx 7).dirty ++ []).all (covered [(75, e368 11), (82, dec8 (.var 82))] [] (zx 7) (zx 0)) =
    true := by decide +kernel
theorem cov_zx7_z : ((zx 7).dirty ++ []).all (covered [(75, e368 11)] [] (zx 7) z) = true := by
  decide +kernel
theorem ww_zx7 : writesWithin wZx7.S0 [] = true := by decide +kernel

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
