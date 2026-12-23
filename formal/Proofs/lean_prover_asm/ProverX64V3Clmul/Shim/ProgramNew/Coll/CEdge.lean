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

/-- A leaf's register (`0` if unknown). -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-! ## The edges -/

/-- `LEN`, the map's length the code computes (`0` for the empty map). -/
abbrev σPa : List (Nat × Sym) := [(82, rg wColl.S6 .rdi), (77, rg wColl.S6 .rbp), (79, rg wColl.S6 .r15)]
theorem e_pa : edgeOk2 σPa coll pa 11 wColl.S6 [(0, 0, fsz)] = true := by decide +kernel
abbrev σL : List (Nat × Sym) := [(77, rg wColl.S1 .rbp), (106, .lit 0), (73, .lit 8)]
theorem e_c_zf : edgeOk2 σL coll zf0 11 wColl.S1 [(0, 0, fsz)] = true := by decide +kernel
theorem e_c_z2 : edgeOk2 ((75, .var 69) :: σL) coll z 11 wColl.S2 [(0, 0, fsz)] = true := by decide +kernel
theorem e_c_z3 : edgeOk2 ((75, .var 69) :: σL) coll z 11 wColl.S3 [(0, 0, fsz)] = true := by decide +kernel
theorem e_c_zx : edgeOk2 ((75, .var 69) :: (82, .var 70) :: σL) coll (zx 0) 11 wColl.S3 [(0, 0, fsz)] = true := by
  decide +kernel
theorem e_c_zd : edgeOk2 ((75, .var 69) :: (83, .lit 0) :: (82, rg wColl.S4 .rax) :: σL) coll zd 11 wColl.S4
    [(0, 0, fsz)] = true := by decide +kernel
theorem e_pa_al : callOk2 [] [(.rax, 73)] [] pa al 11 wPa.S0 [(0, 0, 8)] [] [] = true := by decide +kernel
theorem e_al_hd0 : edgeOk2 [(78, .var 71)] al hd0 11 wAl.S4 [(0, 0, fsz)] = true := by decide +kernel
abbrev σH0 : List (Nat × Sym) := [(78, .bin .sub .W64 (.var 78) (.lit 1))]
theorem e_h0_rt : edgeOk2 ((75, .var 69) :: σH0) hd0 rt 11 wHd0.S1 [(0, 0, fsz)] = true := by decide +kernel
theorem e_h0_rx : edgeOk2 ((75, .var 69) :: (82, .var 70) :: σH0) hd0 (rx 0) 11 wHd0.S2 [(0, 0, fsz)] = true := by
  decide +kernel
theorem e_h0_rd : edgeOk2 ((75, .var 69) :: (83, .lit 0) :: (82, rg wHd0.S3 .rax) :: σH0) hd0 rd 11 wHd0.S3
    [(0, 0, fsz)] = true := by decide +kernel
theorem e_h_cl : edgeOk2 ((81, .lit 0) :: σH0) hd cl 11 wHd.S4 [(0, 0, fsz)] = true := by decide +kernel
theorem e_h_st : edgeOk2 ((76, rg wHd.S5 .rax) :: (84, .ptr 11 0) :: (79, .var 76) :: σH0) hd st 11 wHd.S5
    [(0, 0, fsz)] = true := by decide +kernel
abbrev σLd (S : SState) : List (Nat × Sym) := [(75, rg S .rbx)]
theorem e_rd_rd : edgeOk2 ((83, rg wRd.S0 .rcx) :: σLd wRd.S0) rd rd 11 wRd.S0 [] = true := by decide +kernel
theorem e_rd_rt : edgeOk2 (σLd wRd.S1) rd rt 11 wRd.S1 [] = true := by decide +kernel
theorem e_rd_rx : edgeOk2 ((82, rg wRd.S1 .rax) :: σLd wRd.S1) rd (rx 0) 11 wRd.S1 [] = true := by decide +kernel
theorem e_rx0 : edgeOk2 [(75, rg wRx0.S0 .rcx)] (rx 0) (rx 1) 11 wRx0.S0 [] = true := by decide +kernel
theorem e_rx1 : edgeOk2 [(75, rg wRx1.S0 .rcx)] (rx 1) (rx 2) 11 wRx1.S0 [] = true := by decide +kernel
theorem e_rx7_rx : edgeOk2 ((82, rg wRx7.S0 .rax) :: σLd wRx7.S0) (rx 7) (rx 0) 11 wRx7.S0 [] = true := by
  decide +kernel
theorem e_rx7_rt : edgeOk2 (σLd wRx7.S0) (rx 7) rt 11 wRx7.S0 [] = true := by decide +kernel
theorem e_rt_st : edgeOk2 [(76, .lit 1), (84, .ptr 11 0), (79, .lit 0), (74, .lit 0)] rt st 11 wRt.S0
    [(0, 0, fsz)] = true := by decide +kernel
theorem e_rt_cl : edgeOk2 [(81, .lit 0), (74, .lit 0)] rt cl 11 wRt.S1 [(0, 0, fsz)] = true := by decide +kernel
theorem e_cl_cc : edgeOk2 [(89, .ptr 11 0), (88, rg wCl.S1 .rbx), (79, rg wCl.S1 .r15), (81, rg wCl.S1 .rbp)]
    cl cc 11 wCl.S1 [] = true := by decide +kernel
theorem e_cc_ca : callOk2 [] [] [] cc ca 12 wCc.S0 [(0, 0, 8)] [] [] = true := by decide +kernel
theorem e_ca_cl : edgeOk2 [(75, .var 88)] ca cl 11 wCa.S0 [] = true := by decide +kernel
theorem e_ca_nx : edgeOk2 [(75, rg wCa.S3 .rax), (84, .var 88), (82, .var 81)] ca (nx 0) 11 wCa.S3 [] = true := by
  decide +kernel
theorem e_ca_nr : edgeOk2 [(75, rg wCa.S4 .rax), (84, .var 88), (82, rg wCa.S4 .rcx), (83, .lit 0)] ca nr 11
    wCa.S4 [] = true := by decide +kernel
theorem e_nr_nr : edgeOk2 [(75, rg wNr.S0 .rax), (83, rg wNr.S0 .rdx)] nr nr 11 wNr.S0 [] = true := by
  decide +kernel
theorem e_nr_st : edgeOk2 [(75, rg wNr.S1 .r14), (76, .lit 0)] nr st 11 wNr.S1 [] = true := by decide +kernel
theorem e_nr_nx : edgeOk2 [(75, rg wNr.S2 .rax), (82, rg wNr.S2 .rcx)] nr (nx 0) 11 wNr.S2 [] = true := by
  decide +kernel
theorem e_nx0 : edgeOk2 [(75, rg wNx0.S0 .rax)] (nx 0) (nx 1) 11 wNx0.S0 [] = true := by decide +kernel
theorem e_nx1 : edgeOk2 [(75, rg wNx1.S0 .rax)] (nx 1) (nx 2) 11 wNx1.S0 [] = true := by decide +kernel
theorem e_nx7_nx : edgeOk2 [(75, rg wNx7.S0 .rax), (82, rg wNx7.S0 .rcx)] (nx 7) (nx 0) 11 wNx7.S0 [] = true := by
  decide +kernel
theorem e_nx7_st : edgeOk2 [(75, rg wNx7.S1 .r14), (76, .lit 0)] (nx 7) st 11 wNx7.S1 [] = true := by
  decide +kernel
theorem e_st_st2 : edgeOk2 [(86, rg wSt.S1 .rax), (87, rg wSt.S1 .rcx), (85, slotS)] st st2 11 wSt.S1
    [(0, 0, fsz)] = true := by decide +kernel
theorem e_st2_hd : edgeOk2 [(79, rg wSt2.S0 .r15), (74, rg wSt2.S0 .r12)] st2 hd 11 wSt2.S0
    [(0, 0, fsz), (14, 0, 32)] = true := by decide +kernel
theorem e_st2_z : edgeOk2 [(106, .var 77)] st2 z 11 wSt2.S1 [(0, 0, fsz), (14, 0, 32)] = true := by
  decide +kernel
theorem e_z_zc : edgeOk2 [(89, .ptr 11 0)] z zc 11 wZ.S0 [] = true := by decide +kernel
theorem e_z_zl : edgeOk2 [(89, .ptr 11 0), (88, rg wZ.S1 .rbx)] z zl 11 wZ.S1 [] = true := by decide +kernel
theorem e_zl_za : callOk2 [] [] [] zl za 12 wZl.S0 [(0, 0, 8)] [] [] = true := by decide +kernel
theorem e_za_zl : edgeOk2 [(89, .ptr 11 0), (88, rg wZa.S0 .rbx)] za zl 11 wZa.S0 [] = true := by decide +kernel
theorem e_za_zc : edgeOk2 [(89, .ptr 11 0)] za zc 11 wZa.S1 [] = true := by decide +kernel
theorem e_zc_zf : callOk2 [] [] [] zc zf0 11 wZc.S0 [(0, 0, 8)] [] [] = true := by decide +kernel
theorem e_zf_srt : edgeOk2 [] zf srt 11 wZf.S0 [(0, 0, fsz)] = true := by decide +kernel
theorem e_zd_zd : edgeOk2 ((83, rg wZd.S0 .rcx) :: σLd wZd.S0) zd zd 11 wZd.S0 [] = true := by decide +kernel
theorem e_zd_z : edgeOk2 [(75, rg wZd.S1 .r14)] zd z 11 wZd.S1 [] = true := by decide +kernel
theorem e_zd_zx : edgeOk2 [(75, rg wZd.S1 .r14), (82, rg wZd.S1 .rax)] zd (zx 0) 11 wZd.S1 [] = true := by
  decide +kernel
theorem e_zx0 : edgeOk2 [(75, rg wZx0.S0 .rcx)] (zx 0) (zx 1) 11 wZx0.S0 [] = true := by decide +kernel
theorem e_zx1 : edgeOk2 [(75, rg wZx1.S0 .rcx)] (zx 1) (zx 2) 11 wZx1.S0 [] = true := by decide +kernel
theorem e_zx7_zx : edgeOk2 [(75, rg wZx7.S0 .r14), (82, rg wZx7.S0 .rax)] (zx 7) (zx 0) 11 wZx7.S0 [] = true := by
  decide +kernel
theorem e_zx7_z : edgeOk2 [(75, rg wZx7.S0 .r14)] (zx 7) z 11 wZx7.S0 [] = true := by decide +kernel

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
