module

public import ProverAsm.Bus.X64.Sort.SmallE.Edges
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.SmallE.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.TransposeForwardNttSparseExtClosure0Closure03

/-!
# `small_sort_general<(usize, F192)>`'s walks

Each cut's walk (`sym_walk`), its leaves in order:
- `wEntry`: the return (`n < 2`), then `s2` and `s8` (one state);
- `wS8`: `q1`; `wQ1`: `q2`;
- `wQ2`, `wS2`: `mg`, `ra`, `la`;
- `wLa`: `mg`, `ra`, `la`, then `lz` and `lb` (one state); `wLb`: `lz` and `lb` (one state), `mg`, `ra`, `la`;
  `wLz`: `mg`, `ra`, `la`;
- `wRa`: `mg`, `ra`, then `rz` and `rb` (one state); `wRb`: `rz` and `rb` (one state), `mg`, `ra`; `wRz`: `mg`, `ra`;
- `wMg`: `od` and `mg`, for each of the four ways the two comparisons go (a state each);
- `wOd`: for an odd `n` the panic, the return, the return, the panic; for an even `n` the return, the panic, the
  panic, the return; as the ends meet.
-/

namespace ProverAsm.Bus.X64.Sort.SmallE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure03

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wS8 := run code (jumpTable code) cuts s8.i s8.S

sym_walk wQ1 := run code (jumpTable code) cuts q1.i q1.S

sym_walk wQ2 := run code (jumpTable code) cuts q2.i q2.S

sym_walk wS2 := run code (jumpTable code) cuts s2.i s2.S

sym_walk wLa := run code (jumpTable code) cuts la.i la.S

sym_walk wLb := run code (jumpTable code) cuts lb.i lb.S

sym_walk wLz := run code (jumpTable code) cuts lz.i lz.S

sym_walk wRa := run code (jumpTable code) cuts ra.i ra.S

sym_walk wRb := run code (jumpTable code) cuts rb.i rb.S

sym_walk wRz := run code (jumpTable code) cuts rz.i rz.S

sym_walk wMg := run code (jumpTable code) cuts mg.i mg.S

sym_walk wOd := run code (jumpTable code) cuts od.i od.S

/-! ## The `sort4_stable` picks the edges into `q1` and `q2` set -/

theorem wS8_picks : rg wS8.S0 .rdx = minS 1 pa1 pb1 pc1 pd1 ∧ rg wS8.S0 .r15 = ulS 1 pa1 pb1 pc1 pd1 ∧
    rg wS8.S0 .r9 = urS 1 pa1 pb1 pc1 pd1 ∧ rg wS8.S0 .rcx = maxS 1 pa1 pb1 pc1 pd1 := by decide +kernel

theorem wQ1_picks : rg wQ1.S0 .r10 = minS 2 pa2 pb2 pc2 pd2 ∧ rg wQ1.S0 .r13 = ulS 2 pa2 pb2 pc2 pd2 ∧
    rg wQ1.S0 .r9 = urS 2 pa2 pb2 pc2 pd2 ∧ rg wQ1.S0 .rax = maxS 2 pa2 pb2 pc2 pd2 := by decide +kernel

/-- The first group's maximum, kept in RCX. -/
theorem wQ1_max : rg wQ1.S0 .rcx = .var 25 := by decide +kernel

/-! ## The leaves' registers -/

theorem rQ20 : toMg wQ2.S0 scH (subL scH 32) = true := by decide +kernel
theorem rQ21 : toRa wQ2.S1 (.lit 4) (.lit 128) vH scH = true := by decide +kernel
theorem rQ22 : toLa wQ2.S2 (.lit 4) (.lit 4) (.lit 128) = true := by decide +kernel
theorem rS20 : toMg wS2.S0 scH (subL scH 32) = true := by decide +kernel
theorem rS21 : toRa wS2.S1 (.lit 1) (.lit 32) vH scH = true := by decide +kernel
theorem rS22 : toLa wS2.S2 (.lit 1) (.lit 1) (.lit 32) = true := by decide +kernel
theorem rLa0 : toMg wLa.S0 scH (subL scH 32) = true := by decide +kernel
theorem rLa1 : toRa wLa.S1 (.var 31) (.bin .shl .W32 (.un .trunc .W32 (.var 31)) (.lit 5)) vH scH = true := by
  decide +kernel
theorem rLa2 : toLa wLa.S2 (.var 31) (addL (.var 32) 1) (addF 32 (.var 33)) = true := by decide +kernel
theorem rLa3 : toLh wLa.S3 (.load 2 0 8) (.var 33) = true := by decide +kernel
theorem rLb0 : toLh wLb.S0 (.var 37) (subL (.var 36) 32) = true := by decide +kernel
theorem rLb1 : toMg wLb.S1 scH (subL scH 32) = true := by decide +kernel
theorem rLb2 : toRa wLb.S2 (.var 31) (.bin .shl .W32 (.un .trunc .W32 (.var 31)) (.lit 5)) vH scH = true := by
  decide +kernel
theorem rLb3 : toLa wLb.S3 (.var 31) (addL (.var 32) 1) (addF 32 (.var 33)) = true := by decide +kernel
theorem rLz0 : toMg wLz.S0 scH (subL scH 32) = true := by decide +kernel
theorem rLz1 : toRa wLz.S1 (.var 31) (.bin .shl .W32 (.un .trunc .W32 (.var 31)) (.lit 5)) vH scH = true := by
  decide +kernel
theorem rLz2 : toLa wLz.S2 (.var 31) (addL (.var 32) 1) (addF 32 (.var 33)) = true := by decide +kernel
theorem rRa0 : toMg wRa.S0 (.var 42) (subL (.var 42) 32) = true := by decide +kernel
theorem rRa1 : toRa wRa.S1 (addL (.var 32) 1) (addF 32 (.var 33)) (.var 41) (.var 42) = true := by decide +kernel
theorem rRa2 : toRh wRa.S2 (.load 2 0 8) (.var 33) = true := by decide +kernel
theorem rRb0 : toRh wRb.S0 (.var 37) (subL (.var 36) 32) = true := by decide +kernel
theorem rRb1 : toMg wRb.S1 (.var 42) (subL (.var 42) 32) = true := by decide +kernel
theorem rRb2 : toRa wRb.S2 (addL (.var 32) 1) (addF 32 (.var 33)) (.var 41) (.var 42) = true := by decide +kernel
theorem rRz0 : toMg wRz.S0 (.var 42) (subL (.var 42) 32) = true := by decide +kernel
theorem rRz1 : toRa wRz.S1 (addL (.var 32) 1) (addF 32 (.var 33)) (.var 41) (.var 42) = true := by decide +kernel
theorem rMg : (mgStep wMg.S0 && mgStep wMg.S1 && mgStep wMg.S2 && mgStep wMg.S3) = true := by decide +kernel

/-! ## The elements the leaves store -/

theorem cQ1 : (cpE wQ1.S0 3 0 (ldW 5) && cpE wQ1.S0 3 32 (iteW c5q 7 6) && cpE wQ1.S0 3 64 (iteW c5q 6 7)) = true :=
  by decide +kernel
theorem cQ20 : (cpE wQ2.S0 3 96 (ldW 8) && cpE wQ2.S0 4 0 (ldW 9) && cpE wQ2.S0 4 32 (iteW c5r 6 7) &&
    cpE wQ2.S0 4 64 (iteW c5r 7 6) && cpE wQ2.S0 4 96 (ldW 10)) = true := by decide +kernel
theorem cQ21 : (cpE wQ2.S1 3 96 (ldW 8) && cpE wQ2.S1 4 0 (ldW 9) && cpE wQ2.S1 4 32 (iteW c5r 6 7) &&
    cpE wQ2.S1 4 64 (iteW c5r 7 6) && cpE wQ2.S1 4 96 (ldW 10)) = true := by decide +kernel
theorem cQ22 : (cpE wQ2.S2 3 96 (ldW 8) && cpE wQ2.S2 4 0 (ldW 9) && cpE wQ2.S2 4 32 (iteW c5r 6 7) &&
    cpE wQ2.S2 4 64 (iteW c5r 7 6) && cpE wQ2.S2 4 96 (ldW 10)) = true := by decide +kernel
theorem cS20 : (cpE wS2.S0 3 0 (ldW 1) && cpE wS2.S0 4 0 (ldW 2)) = true := by decide +kernel
theorem cS21 : (cpE wS2.S1 3 0 (ldW 1) && cpE wS2.S1 4 0 (ldW 2)) = true := by decide +kernel
theorem cS22 : (cpE wS2.S2 3 0 (ldW 1) && cpE wS2.S2 4 0 (ldW 2)) = true := by decide +kernel
theorem cLa0 : cpE wLa.S0 3 32 (ldW 2) = true := by decide +kernel
theorem cLa1 : cpE wLa.S1 3 32 (ldW 2) = true := by decide +kernel
theorem cLa2 : cpE wLa.S2 3 32 (ldW 2) = true := by decide +kernel
theorem cLa3 : cpE wLa.S3 3 32 (ldW 3) = true := by decide +kernel
theorem cLb0 : cpE wLb.S0 2 32 (ldW 2) = true := by decide +kernel
theorem cLb1 : cpE wLb.S1 2 32 tmpG = true := by decide +kernel
theorem cLb2 : cpE wLb.S2 2 32 tmpG = true := by decide +kernel
theorem cLb3 : cpE wLb.S3 2 32 tmpG = true := by decide +kernel
theorem cLz0 : cpE wLz.S0 2 0 tmpG = true := by decide +kernel
theorem cLz1 : cpE wLz.S1 2 0 tmpG = true := by decide +kernel
theorem cLz2 : cpE wLz.S2 2 0 tmpG = true := by decide +kernel
theorem cRa0 : cpE wRa.S0 3 32 (ldW 2) = true := by decide +kernel
theorem cRa1 : cpE wRa.S1 3 32 (ldW 2) = true := by decide +kernel
theorem cRa2 : cpE wRa.S2 3 32 (ldW 3) = true := by decide +kernel
theorem cRb0 : cpE wRb.S0 2 32 (ldW 2) = true := by decide +kernel
theorem cRb1 : cpE wRb.S1 2 32 tmpG = true := by decide +kernel
theorem cRb2 : cpE wRb.S2 2 32 tmpG = true := by decide +kernel
theorem cRz0 : cpE wRz.S0 2 0 tmpG = true := by decide +kernel
theorem cRz1 : cpE wRz.S1 2 0 tmpG = true := by decide +kernel
theorem cMg0 : (cpE wMg.S0 6 0 (ldW 3) && cpE wMg.S0 7 0 (ldW 4)) = true := by decide +kernel
theorem cMg1 : (cpE wMg.S1 6 0 (ldW 3) && cpE wMg.S1 7 0 (ldW 5)) = true := by decide +kernel
theorem cMg2 : (cpE wMg.S2 6 0 (ldW 2) && cpE wMg.S2 7 0 (ldW 4)) = true := by decide +kernel
theorem cMg3 : (cpE wMg.S3 6 0 (ldW 2) && cpE wMg.S3 7 0 (ldW 5)) = true := by decide +kernel
theorem cOd1 : cpE wOd.S1 4 0 (iteW cO 2 3) = true := by decide +kernel
theorem cOd2 : cpE wOd.S2 4 0 (iteW cO 2 3) = true := by decide +kernel

/-! ## The bytes the insertion and presort leaves write, exactly -/

/-- An insertion leaf: the frame, the locals and one element of region `r` at `o`. -/
abbrev limI (r o : Nat) : List (Nat × Nat × Nat) := frD ++ [(1, 0, 64), (r, o, o + 32)]

theorem wwLa : (writesWithin wLa.S0 (limI 3 32) && writesWithin wLa.S1 (limI 3 32) &&
    writesWithin wLa.S2 (limI 3 32) && writesWithin wLa.S3 (limI 3 32)) = true := by decide +kernel
theorem wwLb : (writesWithin wLb.S0 (limI 2 32) && writesWithin wLb.S1 (limI 2 32) &&
    writesWithin wLb.S2 (limI 2 32) && writesWithin wLb.S3 (limI 2 32)) = true := by decide +kernel
theorem wwRa : (writesWithin wRa.S0 (limI 3 32) && writesWithin wRa.S1 (limI 3 32) &&
    writesWithin wRa.S2 (limI 3 32)) = true := by decide +kernel
theorem wwRb : (writesWithin wRb.S0 (limI 2 32) && writesWithin wRb.S1 (limI 2 32) &&
    writesWithin wRb.S2 (limI 2 32)) = true := by decide +kernel
theorem wwLz : (writesWithin wLz.S0 (limI 2 0) && writesWithin wLz.S1 (limI 2 0) &&
    writesWithin wLz.S2 (limI 2 0)) = true := by decide +kernel
theorem wwRz : (writesWithin wRz.S0 (limI 2 0) && writesWithin wRz.S1 (limI 2 0)) = true := by decide +kernel
/-- The second `sort4_stable`'s leaves: the first group's maximum, the second group, the locals. -/
theorem wwQ2 : (writesWithin wQ2.S0 (frD ++ [(3, 96, 128), (4, 0, 128), (5, 0, 64)]) &&
    writesWithin wQ2.S1 (frD ++ [(3, 96, 128), (4, 0, 128), (5, 0, 64)]) &&
    writesWithin wQ2.S2 (frD ++ [(3, 96, 128), (4, 0, 128), (5, 0, 64)])) = true := by decide +kernel

/-- The odd tail's writes: the frame and the output's middle element. -/
theorem wwOd1 : writesWithin wOd.S1 (frD ++ [(4, 0, 32), (4, 0, 32)]) = true := by decide +kernel
/-- The even end writes only the frame. -/
theorem wwOd7 : writesWithin wOd.S7 limF = true := by decide +kernel

/-! ## The edges -/

theorem okEntryS2 : edgeOk2 σS entry s2 1 wEntry.S1 limF = true := by decide +kernel
theorem covEntryS2 : (entry.dirty ++ limF).all (covered σS [] entry s2) = true := by decide +kernel
theorem okEntryS8 : edgeOk2 σS entry s8 1 wEntry.S1 limF = true := by decide +kernel
theorem covEntryS8 : (entry.dirty ++ limF).all (covered σS [] entry s8) = true := by decide +kernel
theorem okS8Q1 : edgeOk2 (σQ1 wS8.S0) s8 q1 5 wS8.S0 limF = true := by decide +kernel
theorem covS8Q1 : (s8.dirty ++ limF).all (covered (σQ1 wS8.S0) [] s8 q1) = true := by decide +kernel
theorem okQ1Q2 : edgeOk2 (σQ2 wQ1.S0) q1 q2 5 wQ1.S0 (limR 3 0 128) = true := by decide +kernel
theorem covQ1Q2 : (q1.dirty ++ limF).all (covered (σQ2 wQ1.S0) [] q1 q2) = true := by decide +kernel
theorem okQ2Mg : edgeOk2 (σMg wQ2.S0) q2 mg 1 wQ2.S0 (limS 4) = true := by decide +kernel
theorem covQ2Mg : (q2.dirty ++ limF).all (covered (σMg wQ2.S0) [] q2 mg) = true := by decide +kernel
theorem okQ2Ra : edgeOk2 (σRa wQ2.S1) q2 ra 1 wQ2.S1 (limS 4) = true := by decide +kernel
theorem covQ2Ra : (q2.dirty ++ limF).all (covered (σRa wQ2.S1) [] q2 ra) = true := by decide +kernel
theorem okQ2La : edgeOk2 (σLa wQ2.S2) q2 la 1 wQ2.S2 (limS 4) = true := by decide +kernel
theorem covQ2La : (q2.dirty ++ limF).all (covered (σLa wQ2.S2) [] q2 la) = true := by decide +kernel
theorem okS2Mg : edgeOk2 (σMg wS2.S0) s2 mg 1 wS2.S0 (limS 1) = true := by decide +kernel
theorem covS2Mg : (s2.dirty ++ limF).all (covered (σMg wS2.S0) [] s2 mg) = true := by decide +kernel
theorem okS2Ra : edgeOk2 (σRa wS2.S1) s2 ra 1 wS2.S1 (limS 1) = true := by decide +kernel
theorem covS2Ra : (s2.dirty ++ limF).all (covered (σRa wS2.S1) [] s2 ra) = true := by decide +kernel
theorem okS2La : edgeOk2 (σLa wS2.S2) s2 la 1 wS2.S2 (limS 1) = true := by decide +kernel
theorem covS2La : (s2.dirty ++ limF).all (covered (σLa wS2.S2) [] s2 la) = true := by decide +kernel
theorem okLaMg : edgeOk2 (σMg wLa.S0) la mg 1 wLa.S0 (limL 3 0 64) = true := by decide +kernel
theorem covLaMg : (la.dirty ++ limF).all (covered (σMg wLa.S0) [] la mg) = true := by decide +kernel
theorem okLaRa : edgeOk2 (σRa wLa.S1) la ra 1 wLa.S1 (limL 3 0 64) = true := by decide +kernel
theorem covLaRa : (la.dirty ++ limF).all (covered (σRa wLa.S1) [] la ra) = true := by decide +kernel
theorem okLaLa : edgeOk2 (σLa wLa.S2) la la 1 wLa.S2 (limL 3 0 64) = true := by decide +kernel
theorem covLaLa : (la.dirty ++ limF).all (covered (σLa wLa.S2) [] la la) = true := by decide +kernel
theorem okLaLz : edgeOk2 (σLz wLa.S3 ++ σTmp 2) la lz 1 wLa.S3 (limL 3 0 64) = true := by decide +kernel
theorem covLaLz : (la.dirty ++ limF).all (covered (σLz wLa.S3 ++ σTmp 2) [] la lz) = true := by decide +kernel
theorem okLaLb : edgeOk2 (σLb wLa.S3 ++ σTmp 2) la lb 1 wLa.S3 (limL 3 0 64) = true := by decide +kernel
theorem covLaLb : (la.dirty ++ limF).all (covered (σLb wLa.S3 ++ σTmp 2) [] la lb) = true := by decide +kernel
theorem okLbLz : edgeOk2 (σLz wLb.S0) lb lz 1 wLb.S0 (limL 2 0 64) = true := by decide +kernel
theorem covLbLz : (lb.dirty ++ limF).all (covered (σLz wLb.S0) [] lb lz) = true := by decide +kernel
theorem okLbLb : edgeOk2 (σLb wLb.S0) lb lb 1 wLb.S0 (limL 2 0 64) = true := by decide +kernel
theorem covLbLb : (lb.dirty ++ limF).all (covered (σLb wLb.S0) [] lb lb) = true := by decide +kernel
theorem okLbMg : edgeOk2 (σMg wLb.S1) lb mg 1 wLb.S1 (limL 2 0 64) = true := by decide +kernel
theorem covLbMg : (lb.dirty ++ limF).all (covered (σMg wLb.S1) [] lb mg) = true := by decide +kernel
theorem okLbRa : edgeOk2 (σRa wLb.S2) lb ra 1 wLb.S2 (limL 2 0 64) = true := by decide +kernel
theorem covLbRa : (lb.dirty ++ limF).all (covered (σRa wLb.S2) [] lb ra) = true := by decide +kernel
theorem okLbLa : edgeOk2 (σLa wLb.S3) lb la 1 wLb.S3 (limL 2 0 64) = true := by decide +kernel
theorem covLbLa : (lb.dirty ++ limF).all (covered (σLa wLb.S3) [] lb la) = true := by decide +kernel
theorem okLzMg : edgeOk2 (σMg wLz.S0) lz mg 1 wLz.S0 (limL 2 0 32) = true := by decide +kernel
theorem covLzMg : (lz.dirty ++ limF).all (covered (σMg wLz.S0) [] lz mg) = true := by decide +kernel
theorem okLzRa : edgeOk2 (σRa wLz.S1) lz ra 1 wLz.S1 (limL 2 0 32) = true := by decide +kernel
theorem covLzRa : (lz.dirty ++ limF).all (covered (σRa wLz.S1) [] lz ra) = true := by decide +kernel
theorem okLzLa : edgeOk2 (σLa wLz.S2) lz la 1 wLz.S2 (limL 2 0 32) = true := by decide +kernel
theorem covLzLa : (lz.dirty ++ limF).all (covered (σLa wLz.S2) [] lz la) = true := by decide +kernel
theorem okRaMg : edgeOk2 (σMg wRa.S0) ra mg 1 wRa.S0 (limL 3 0 64) = true := by decide +kernel
theorem covRaMg : (ra.dirty ++ limF).all (covered (σMg wRa.S0) [] ra mg) = true := by decide +kernel
theorem okRaRa : edgeOk2 (σRa wRa.S1) ra ra 1 wRa.S1 (limL 3 0 64) = true := by decide +kernel
theorem covRaRa : (ra.dirty ++ limF).all (covered (σRa wRa.S1) [] ra ra) = true := by decide +kernel
theorem okRaRz : edgeOk2 (σRz wRa.S2 ++ σTmp 2) ra rz 1 wRa.S2 (limL 3 0 64) = true := by decide +kernel
theorem covRaRz : (ra.dirty ++ limF).all (covered (σRz wRa.S2 ++ σTmp 2) [] ra rz) = true := by decide +kernel
theorem okRaRb : edgeOk2 (σRb wRa.S2 ++ σTmp 2) ra rb 1 wRa.S2 (limL 3 0 64) = true := by decide +kernel
theorem covRaRb : (ra.dirty ++ limF).all (covered (σRb wRa.S2 ++ σTmp 2) [] ra rb) = true := by decide +kernel
theorem okRbRz : edgeOk2 (σRz wRb.S0) rb rz 1 wRb.S0 (limL 2 0 64) = true := by decide +kernel
theorem covRbRz : (rb.dirty ++ limF).all (covered (σRz wRb.S0) [] rb rz) = true := by decide +kernel
theorem okRbRb : edgeOk2 (σRb wRb.S0) rb rb 1 wRb.S0 (limL 2 0 64) = true := by decide +kernel
theorem covRbRb : (rb.dirty ++ limF).all (covered (σRb wRb.S0) [] rb rb) = true := by decide +kernel
theorem okRbMg : edgeOk2 (σMg wRb.S1) rb mg 1 wRb.S1 (limL 2 0 64) = true := by decide +kernel
theorem covRbMg : (rb.dirty ++ limF).all (covered (σMg wRb.S1) [] rb mg) = true := by decide +kernel
theorem okRbRa : edgeOk2 (σRa wRb.S2) rb ra 1 wRb.S2 (limL 2 0 64) = true := by decide +kernel
theorem covRbRa : (rb.dirty ++ limF).all (covered (σRa wRb.S2) [] rb ra) = true := by decide +kernel
theorem okRzMg : edgeOk2 (σMg wRz.S0) rz mg 1 wRz.S0 (limL 2 0 32) = true := by decide +kernel
theorem covRzMg : (rz.dirty ++ limF).all (covered (σMg wRz.S0) [] rz mg) = true := by decide +kernel
theorem okRzRa : edgeOk2 (σRa wRz.S1) rz ra 1 wRz.S1 (limL 2 0 32) = true := by decide +kernel
theorem covRzRa : (rz.dirty ++ limF).all (covered (σRa wRz.S1) [] rz ra) = true := by decide +kernel
theorem okMgOd0 : edgeOk2 (σOd wMg.S0) mg od 1 wMg.S0 limM = true := by decide +kernel
theorem covMgOd0 : (mg.dirty ++ limF).all (covered (σOd wMg.S0) [] mg od) = true := by decide +kernel
theorem okMgMg0 : edgeOk2 (σMg wMg.S0) mg mg 1 wMg.S0 limM = true := by decide +kernel
theorem covMgMg0 : (mg.dirty ++ limF).all (covered (σMg wMg.S0) [] mg mg) = true := by decide +kernel
theorem okMgOd1 : edgeOk2 (σOd wMg.S1) mg od 1 wMg.S1 limM = true := by decide +kernel
theorem covMgOd1 : (mg.dirty ++ limF).all (covered (σOd wMg.S1) [] mg od) = true := by decide +kernel
theorem okMgMg1 : edgeOk2 (σMg wMg.S1) mg mg 1 wMg.S1 limM = true := by decide +kernel
theorem covMgMg1 : (mg.dirty ++ limF).all (covered (σMg wMg.S1) [] mg mg) = true := by decide +kernel
theorem okMgOd2 : edgeOk2 (σOd wMg.S2) mg od 1 wMg.S2 limM = true := by decide +kernel
theorem covMgOd2 : (mg.dirty ++ limF).all (covered (σOd wMg.S2) [] mg od) = true := by decide +kernel
theorem okMgMg2 : edgeOk2 (σMg wMg.S2) mg mg 1 wMg.S2 limM = true := by decide +kernel
theorem covMgMg2 : (mg.dirty ++ limF).all (covered (σMg wMg.S2) [] mg mg) = true := by decide +kernel
theorem okMgOd3 : edgeOk2 (σOd wMg.S3) mg od 1 wMg.S3 limM = true := by decide +kernel
theorem covMgOd3 : (mg.dirty ++ limF).all (covered (σOd wMg.S3) [] mg od) = true := by decide +kernel
theorem okMgMg3 : edgeOk2 (σMg wMg.S3) mg mg 1 wMg.S3 limM = true := by decide +kernel
theorem covMgMg3 : (mg.dirty ++ limF).all (covered (σMg wMg.S3) [] mg mg) = true := by decide +kernel
theorem okEntryRet0 : exitOk 48 entry.toCut wEntry.S0 (.var 16) limF = true := by decide +kernel
theorem okOdRet1 : exitOk 48 od.toCut wOd.S1 (.var 16) (limR 4 0 32) = true := by decide +kernel
theorem okOdRet2 : exitOk 48 od.toCut wOd.S2 (.var 16) (limR 4 0 32) = true := by decide +kernel
theorem okOdRet4 : exitOk 48 od.toCut wOd.S4 (.var 16) (limR 4 0 32) = true := by decide +kernel
theorem okOdRet7 : exitOk 48 od.toCut wOd.S7 (.var 16) (limR 4 0 32) = true := by decide +kernel

end

end ProverAsm.Bus.X64.Sort.SmallE
