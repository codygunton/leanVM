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
