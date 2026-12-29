module

public import ProverAsm.Bus.X64.Sort.QsU.Checks
public import ProverAsm.Contract.Sort.Pcs
public import ProverAsm.Bus.X64.Sort.QsL.Code
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Commit.X64.Finish.Kit
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.QsU.Checks
public meta import ProverAsm.Bus.X64.Sort.QsL.Code

/-!
# `quicksort<usize>`'s walks and their edges' checks

Each cut's walk (`sym_walk`) over the jump table as a literal (`jt`), and, by the kernel on the walks' states, each
edge's check (`edgeOk2`, `callOk2`) under the ghosts `QsL.σOf` reads from the target cut, the leaf's writes within
the source's writable bytes (`QsL.limOf`); the frame's dirty range carried (`covered`); the tail call's frame
(`tailOk`). The leaves the facts rule out (the partition's starts' short paths, the odd turn's loop back, the bounds
checks' `ud2`) have no check.
-/

namespace ProverAsm.Bus.X64.Sort.QsU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Std.UsizeLt4
open ProverAsm.Commit.X64.Finish (tailOk)
open QsL (σOf limOf)

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code jt cuts entry.i entry.S
sym_walk wLp := run code jt cuts lp.i lp.S
sym_walk wM3 := run code jt cuts m3.i m3.S
sym_walk wAnEP := run code jt cuts (an false false).i (an false false).S
sym_walk wAnEZ := run code jt cuts (an false true).i (an false true).S
sym_walk wAnBP := run code jt cuts (an true false).i (an true false).S
sym_walk wAnBZ := run code jt cuts (an true true).i (an true true).S
sym_walk wPzP := run code jt cuts (pz false).i (pz false).S
sym_walk wPzZ := run code jt cuts (pz true).i (pz true).S
sym_walk wPse := run code jt cuts pse.i pse.S
sym_walk wPsl := run code jt cuts psl.i psl.S
sym_walk wTe1S := run code jt cuts (te1 true).i (te1 true).S
sym_walk wTe1A := run code jt cuts (te1 false).i (te1 false).S
sym_walk wTe2S := run code jt cuts (te2 true).i (te2 true).S
sym_walk wTe2A := run code jt cuts (te2 false).i (te2 false).S
sym_walk wTl1S := run code jt cuts (tl1 true).i (tl1 true).S
sym_walk wTl1A := run code jt cuts (tl1 false).i (tl1 false).S
sym_walk wTl2S := run code jt cuts (tl2 true).i (tl2 true).S
sym_walk wTl2A := run code jt cuts (tl2 false).i (tl2 false).S
sym_walk wTaES := run code jt cuts (taE true).i (taE true).S
sym_walk wTaEA := run code jt cuts (taE false).i (taE false).S
sym_walk wTaLS := run code jt cuts (taL true).i (taL true).S
sym_walk wTaLA := run code jt cuts (taL false).i (taL false).S
sym_walk wEnES := run code jt cuts (enE true).i (enE true).S
sym_walk wEnEA := run code jt cuts (enE false).i (enE false).S
sym_walk wEnLS := run code jt cuts (enL true).i (enL true).S
sym_walk wEnLA := run code jt cuts (enL false).i (enL false).S
sym_walk wBkEZ := run code jt cuts (bkE true).i (bkE true).S
sym_walk wBkEA := run code jt cuts (bkE false).i (bkE false).S
sym_walk wBkLZ := run code jt cuts (bkL true).i (bkL true).S
sym_walk wBkLA := run code jt cuts (bkL false).i (bkL false).S
sym_walk wRc := run code jt cuts rc.i rc.S

/-! ## The edges -/

theorem okELp : edgeOk2 (σOf lp wEntry.S0) entry lp 2 wEntry.S0 (limOf entry) = true := by decide +kernel
theorem covELp : entry.dirty.all (covered (σOf lp wEntry.S0) [] entry lp) = true := by decide +kernel
theorem okESm : edgeOk2 (σOf sm wEntry.S1) entry sm 2 wEntry.S1 (limOf entry) = true := by decide +kernel
theorem covESm : entry.dirty.all (covered (σOf sm wEntry.S1) [] entry sm) = true := by decide +kernel
theorem okLpHeap : tailOk F lp.toCut wLp.S0 (limOf lp) = true := by decide +kernel
theorem okLpM3 : callOk2 (σOf m3 wLp.S1 [28]) [(.rax, 28)] [] lp m3 2 wLp.S1 (limOf lp) [] [] = true :=
    by decide +kernel
theorem covLpM3 : lp.dirty.all (covered (σOf m3 wLp.S1 [28]) (exOf [(.rax, 28)] []) lp m3) = true := by decide +kernel
theorem okLpPzZ : edgeOk2 (σOf (pz true) wLp.S2) lp (pz true) 2 wLp.S2 (limOf lp) = true := by decide +kernel
theorem covLpPzZ : lp.dirty.all (covered (σOf (pz true) wLp.S2) [] lp (pz true)) = true := by decide +kernel
theorem okM3PzZ : edgeOk2 (σOf (pz true) wM3.S0) m3 (pz true) 2 wM3.S0 (limOf m3) = true := by decide +kernel
theorem covM3PzZ : m3.dirty.all (covered (σOf (pz true) wM3.S0) [] m3 (pz true)) = true := by decide +kernel
theorem okLpAnBZ : edgeOk2 (σOf (an true true) wLp.S2) lp (an true true) 2 wLp.S2 (limOf lp) = true := by decide +kernel
theorem covLpAnBZ : lp.dirty.all (covered (σOf (an true true) wLp.S2) [] lp (an true true)) = true := by decide +kernel
theorem okM3AnBZ : edgeOk2 (σOf (an true true) wM3.S0) m3 (an true true) 2 wM3.S0 (limOf m3) = true := by decide +kernel
theorem covM3AnBZ : m3.dirty.all (covered (σOf (an true true) wM3.S0) [] m3 (an true true)) = true := by decide +kernel
theorem okAnBZPsl : edgeOk2 (σOf psl wAnBZ.S0) (an true true) psl 2 wAnBZ.S0 (limOf (an true true)) = true :=
    by decide +kernel
theorem covAnBZPsl : (an true true).dirty.all (covered (σOf psl wAnBZ.S0) [] (an true true) psl) = true :=
    by decide +kernel
theorem okAnBZPse : edgeOk2 (σOf pse wAnBZ.S0) (an true true) pse 2 wAnBZ.S0 (limOf (an true true)) = true :=
    by decide +kernel
theorem covAnBZPse : (an true true).dirty.all (covered (σOf pse wAnBZ.S0) [] (an true true) pse) = true :=
    by decide +kernel
theorem okLpAnEZ : edgeOk2 (σOf (an false true) wLp.S2) lp (an false true) 2 wLp.S2 (limOf lp) = true :=
    by decide +kernel
theorem covLpAnEZ : lp.dirty.all (covered (σOf (an false true) wLp.S2) [] lp (an false true)) = true :=
    by decide +kernel
theorem okM3AnEZ : edgeOk2 (σOf (an false true) wM3.S0) m3 (an false true) 2 wM3.S0 (limOf m3) = true :=
    by decide +kernel
theorem covM3AnEZ : m3.dirty.all (covered (σOf (an false true) wM3.S0) [] m3 (an false true)) = true :=
    by decide +kernel
theorem okAnEZPsl : edgeOk2 (σOf psl wAnEZ.S0) (an false true) psl 2 wAnEZ.S0 (limOf (an false true)) = true :=
    by decide +kernel
theorem covAnEZPsl : (an false true).dirty.all (covered (σOf psl wAnEZ.S0) [] (an false true) psl) = true :=
    by decide +kernel
theorem okAnEZPse : edgeOk2 (σOf pse wAnEZ.S0) (an false true) pse 2 wAnEZ.S0 (limOf (an false true)) = true :=
    by decide +kernel
theorem covAnEZPse : (an false true).dirty.all (covered (σOf pse wAnEZ.S0) [] (an false true) pse) = true :=
    by decide +kernel
theorem okPzZPsl : edgeOk2 (σOf psl wPzZ.S0) (pz true) psl 2 wPzZ.S0 (limOf (pz true)) = true := by decide +kernel
theorem covPzZPsl : (pz true).dirty.all (covered (σOf psl wPzZ.S0) [] (pz true) psl) = true := by decide +kernel
theorem okLpPzP : edgeOk2 (σOf (pz false) wLp.S2) lp (pz false) 2 wLp.S2 (limOf lp) = true := by decide +kernel
theorem covLpPzP : lp.dirty.all (covered (σOf (pz false) wLp.S2) [] lp (pz false)) = true := by decide +kernel
theorem okM3PzP : edgeOk2 (σOf (pz false) wM3.S0) m3 (pz false) 2 wM3.S0 (limOf m3) = true := by decide +kernel
theorem covM3PzP : m3.dirty.all (covered (σOf (pz false) wM3.S0) [] m3 (pz false)) = true := by decide +kernel
theorem okLpAnBP : edgeOk2 (σOf (an true false) wLp.S2) lp (an true false) 2 wLp.S2 (limOf lp) = true :=
    by decide +kernel
theorem covLpAnBP : lp.dirty.all (covered (σOf (an true false) wLp.S2) [] lp (an true false)) = true :=
    by decide +kernel
theorem okM3AnBP : edgeOk2 (σOf (an true false) wM3.S0) m3 (an true false) 2 wM3.S0 (limOf m3) = true :=
    by decide +kernel
theorem covM3AnBP : m3.dirty.all (covered (σOf (an true false) wM3.S0) [] m3 (an true false)) = true :=
    by decide +kernel
theorem okAnBPPsl : edgeOk2 (σOf psl wAnBP.S0) (an true false) psl 2 wAnBP.S0 (limOf (an true false)) = true :=
    by decide +kernel
theorem covAnBPPsl : (an true false).dirty.all (covered (σOf psl wAnBP.S0) [] (an true false) psl) = true :=
    by decide +kernel
theorem okAnBPPse : edgeOk2 (σOf pse wAnBP.S0) (an true false) pse 2 wAnBP.S0 (limOf (an true false)) = true :=
    by decide +kernel
theorem covAnBPPse : (an true false).dirty.all (covered (σOf pse wAnBP.S0) [] (an true false) pse) = true :=
    by decide +kernel
theorem okLpAnEP : edgeOk2 (σOf (an false false) wLp.S2) lp (an false false) 2 wLp.S2 (limOf lp) = true :=
    by decide +kernel
theorem covLpAnEP : lp.dirty.all (covered (σOf (an false false) wLp.S2) [] lp (an false false)) = true :=
    by decide +kernel
theorem okM3AnEP : edgeOk2 (σOf (an false false) wM3.S0) m3 (an false false) 2 wM3.S0 (limOf m3) = true :=
    by decide +kernel
theorem covM3AnEP : m3.dirty.all (covered (σOf (an false false) wM3.S0) [] m3 (an false false)) = true :=
    by decide +kernel
theorem okAnEPPsl : edgeOk2 (σOf psl wAnEP.S0) (an false false) psl 2 wAnEP.S0 (limOf (an false false)) = true :=
    by decide +kernel
theorem covAnEPPsl : (an false false).dirty.all (covered (σOf psl wAnEP.S0) [] (an false false) psl) = true :=
    by decide +kernel
theorem okAnEPPse : edgeOk2 (σOf pse wAnEP.S0) (an false false) pse 2 wAnEP.S0 (limOf (an false false)) = true :=
    by decide +kernel
theorem covAnEPPse : (an false false).dirty.all (covered (σOf pse wAnEP.S0) [] (an false false) pse) = true :=
    by decide +kernel
theorem okPzPPsl : edgeOk2 (σOf psl wPzP.S0) (pz false) psl 2 wPzP.S0 (limOf (pz false)) = true := by decide +kernel
theorem covPzPPsl : (pz false).dirty.all (covered (σOf psl wPzP.S0) [] (pz false) psl) = true := by decide +kernel
theorem okPseTe1 : edgeOk2 (σOf (te1 true) wPse.S1) pse (te1 true) 2 wPse.S1 (limOf pse) = true := by decide +kernel
theorem covPseTe1 : pse.dirty.all (covered (σOf (te1 true) wPse.S1) [] pse (te1 true)) = true := by decide +kernel
theorem okPslTl1 : edgeOk2 (σOf (tl1 true) wPsl.S1) psl (tl1 true) 2 wPsl.S1 (limOf psl) = true := by decide +kernel
theorem covPslTl1 : psl.dirty.all (covered (σOf (tl1 true) wPsl.S1) [] psl (tl1 true)) = true := by decide +kernel
theorem okTe1STe2S : edgeOk2 (σOf (te2 true) wTe1S.S0) (te1 true) (te2 true) 2 wTe1S.S0 (limOf (te1 true)) = true :=
    by decide +kernel
theorem covTe1STe2S : (te1 true).dirty.all (covered (σOf (te2 true) wTe1S.S0) [] (te1 true) (te2 true)) = true :=
    by decide +kernel
theorem okTe2STe1S : edgeOk2 (σOf (te1 true) wTe2S.S0) (te2 true) (te1 true) 2 wTe2S.S0 (limOf (te2 true)) = true :=
    by decide +kernel
theorem covTe2STe1S : (te2 true).dirty.all (covered (σOf (te1 true) wTe2S.S0) [] (te2 true) (te1 true)) = true :=
    by decide +kernel
theorem okTe2STaES : edgeOk2 (σOf (taE true) wTe2S.S1) (te2 true) (taE true) 2 wTe2S.S1 (limOf (te2 true)) = true :=
    by decide +kernel
theorem covTe2STaES : (te2 true).dirty.all (covered (σOf (taE true) wTe2S.S1) [] (te2 true) (taE true)) = true :=
    by decide +kernel
theorem okTe2SEnES : edgeOk2 (σOf (enE true) wTe2S.S1) (te2 true) (enE true) 2 wTe2S.S1 (limOf (te2 true)) = true :=
    by decide +kernel
theorem covTe2SEnES : (te2 true).dirty.all (covered (σOf (enE true) wTe2S.S1) [] (te2 true) (enE true)) = true :=
    by decide +kernel
theorem okTaESEnES : edgeOk2 (σOf (enE true) wTaES.S1) (taE true) (enE true) 2 wTaES.S1 (limOf (taE true)) = true :=
    by decide +kernel
theorem covTaESEnES : (taE true).dirty.all (covered (σOf (enE true) wTaES.S1) [] (taE true) (enE true)) = true :=
    by decide +kernel
theorem okEnESBkEZ : edgeOk2 (σOf (bkE true) wEnES.S0) (enE true) (bkE true) 2 wEnES.S0 (limOf (enE true)) = true :=
    by decide +kernel
theorem covEnESBkEZ : (enE true).dirty.all (covered (σOf (bkE true) wEnES.S0) [] (enE true) (bkE true)) = true :=
    by decide +kernel
theorem okTe1STe2A : edgeOk2 (σOf (te2 false) wTe1S.S0) (te1 true) (te2 false) 2 wTe1S.S0 (limOf (te1 true)) = true :=
    by decide +kernel
theorem covTe1STe2A : (te1 true).dirty.all (covered (σOf (te2 false) wTe1S.S0) [] (te1 true) (te2 false)) = true :=
    by decide +kernel
theorem okTe2STe1A : edgeOk2 (σOf (te1 false) wTe2S.S0) (te2 true) (te1 false) 2 wTe2S.S0 (limOf (te2 true)) = true :=
    by decide +kernel
theorem covTe2STe1A : (te2 true).dirty.all (covered (σOf (te1 false) wTe2S.S0) [] (te2 true) (te1 false)) = true :=
    by decide +kernel
theorem okTe2STaEA : edgeOk2 (σOf (taE false) wTe2S.S1) (te2 true) (taE false) 2 wTe2S.S1 (limOf (te2 true)) = true :=
    by decide +kernel
theorem covTe2STaEA : (te2 true).dirty.all (covered (σOf (taE false) wTe2S.S1) [] (te2 true) (taE false)) = true :=
    by decide +kernel
theorem okTe2SEnEA : edgeOk2 (σOf (enE false) wTe2S.S1) (te2 true) (enE false) 2 wTe2S.S1 (limOf (te2 true)) = true :=
    by decide +kernel
theorem covTe2SEnEA : (te2 true).dirty.all (covered (σOf (enE false) wTe2S.S1) [] (te2 true) (enE false)) = true :=
    by decide +kernel
theorem okTaESEnEA : edgeOk2 (σOf (enE false) wTaES.S1) (taE true) (enE false) 2 wTaES.S1 (limOf (taE true)) = true :=
    by decide +kernel
theorem covTaESEnEA : (taE true).dirty.all (covered (σOf (enE false) wTaES.S1) [] (taE true) (enE false)) = true :=
    by decide +kernel
theorem okEnESBkEA : edgeOk2 (σOf (bkE false) wEnES.S0) (enE true) (bkE false) 2 wEnES.S0 (limOf (enE true)) = true :=
    by decide +kernel
theorem covEnESBkEA : (enE true).dirty.all (covered (σOf (bkE false) wEnES.S0) [] (enE true) (bkE false)) = true :=
    by decide +kernel
theorem okTe1ATe2S : edgeOk2 (σOf (te2 true) wTe1A.S0) (te1 false) (te2 true) 2 wTe1A.S0 (limOf (te1 false)) = true :=
    by decide +kernel
theorem covTe1ATe2S : (te1 false).dirty.all (covered (σOf (te2 true) wTe1A.S0) [] (te1 false) (te2 true)) = true :=
    by decide +kernel
theorem okTe2ATe1S : edgeOk2 (σOf (te1 true) wTe2A.S0) (te2 false) (te1 true) 2 wTe2A.S0 (limOf (te2 false)) = true :=
    by decide +kernel
theorem covTe2ATe1S : (te2 false).dirty.all (covered (σOf (te1 true) wTe2A.S0) [] (te2 false) (te1 true)) = true :=
    by decide +kernel
theorem okTe2ATaES : edgeOk2 (σOf (taE true) wTe2A.S1) (te2 false) (taE true) 2 wTe2A.S1 (limOf (te2 false)) = true :=
    by decide +kernel
theorem covTe2ATaES : (te2 false).dirty.all (covered (σOf (taE true) wTe2A.S1) [] (te2 false) (taE true)) = true :=
    by decide +kernel
theorem okTe2AEnES : edgeOk2 (σOf (enE true) wTe2A.S1) (te2 false) (enE true) 2 wTe2A.S1 (limOf (te2 false)) = true :=
    by decide +kernel
theorem covTe2AEnES : (te2 false).dirty.all (covered (σOf (enE true) wTe2A.S1) [] (te2 false) (enE true)) = true :=
    by decide +kernel
theorem okTaEAEnES : edgeOk2 (σOf (enE true) wTaEA.S1) (taE false) (enE true) 2 wTaEA.S1 (limOf (taE false)) = true :=
    by decide +kernel
theorem covTaEAEnES : (taE false).dirty.all (covered (σOf (enE true) wTaEA.S1) [] (taE false) (enE true)) = true :=
    by decide +kernel
theorem okEnEABkEZ : edgeOk2 (σOf (bkE true) wEnEA.S0) (enE false) (bkE true) 2 wEnEA.S0 (limOf (enE false)) = true :=
    by decide +kernel
theorem covEnEABkEZ : (enE false).dirty.all (covered (σOf (bkE true) wEnEA.S0) [] (enE false) (bkE true)) = true :=
    by decide +kernel
theorem okTe1ATe2A : edgeOk2 (σOf (te2 false) wTe1A.S0) (te1 false) (te2 false) 2 wTe1A.S0 (limOf (te1 false)) = true :=
    by decide +kernel
theorem covTe1ATe2A : (te1 false).dirty.all (covered (σOf (te2 false) wTe1A.S0) [] (te1 false) (te2 false)) = true :=
    by decide +kernel
theorem okTe2ATe1A : edgeOk2 (σOf (te1 false) wTe2A.S0) (te2 false) (te1 false) 2 wTe2A.S0 (limOf (te2 false)) = true :=
    by decide +kernel
theorem covTe2ATe1A : (te2 false).dirty.all (covered (σOf (te1 false) wTe2A.S0) [] (te2 false) (te1 false)) = true :=
    by decide +kernel
theorem okTe2ATaEA : edgeOk2 (σOf (taE false) wTe2A.S1) (te2 false) (taE false) 2 wTe2A.S1 (limOf (te2 false)) = true :=
    by decide +kernel
theorem covTe2ATaEA : (te2 false).dirty.all (covered (σOf (taE false) wTe2A.S1) [] (te2 false) (taE false)) = true :=
    by decide +kernel
theorem okTe2AEnEA : edgeOk2 (σOf (enE false) wTe2A.S1) (te2 false) (enE false) 2 wTe2A.S1 (limOf (te2 false)) = true :=
    by decide +kernel
theorem covTe2AEnEA : (te2 false).dirty.all (covered (σOf (enE false) wTe2A.S1) [] (te2 false) (enE false)) = true :=
    by decide +kernel
theorem okTaEAEnEA : edgeOk2 (σOf (enE false) wTaEA.S1) (taE false) (enE false) 2 wTaEA.S1 (limOf (taE false)) = true :=
    by decide +kernel
theorem covTaEAEnEA : (taE false).dirty.all (covered (σOf (enE false) wTaEA.S1) [] (taE false) (enE false)) = true :=
    by decide +kernel
theorem okEnEABkEA : edgeOk2 (σOf (bkE false) wEnEA.S0) (enE false) (bkE false) 2 wEnEA.S0 (limOf (enE false)) = true :=
    by decide +kernel
theorem covEnEABkEA : (enE false).dirty.all (covered (σOf (bkE false) wEnEA.S0) [] (enE false) (bkE false)) = true :=
    by decide +kernel
theorem okTl1STl2S : edgeOk2 (σOf (tl2 true) wTl1S.S0) (tl1 true) (tl2 true) 2 wTl1S.S0 (limOf (tl1 true)) = true :=
    by decide +kernel
theorem covTl1STl2S : (tl1 true).dirty.all (covered (σOf (tl2 true) wTl1S.S0) [] (tl1 true) (tl2 true)) = true :=
    by decide +kernel
theorem okTl2STl1S : edgeOk2 (σOf (tl1 true) wTl2S.S0) (tl2 true) (tl1 true) 2 wTl2S.S0 (limOf (tl2 true)) = true :=
    by decide +kernel
theorem covTl2STl1S : (tl2 true).dirty.all (covered (σOf (tl1 true) wTl2S.S0) [] (tl2 true) (tl1 true)) = true :=
    by decide +kernel
theorem okTl2STaLS : edgeOk2 (σOf (taL true) wTl2S.S1) (tl2 true) (taL true) 2 wTl2S.S1 (limOf (tl2 true)) = true :=
    by decide +kernel
theorem covTl2STaLS : (tl2 true).dirty.all (covered (σOf (taL true) wTl2S.S1) [] (tl2 true) (taL true)) = true :=
    by decide +kernel
theorem okTl2SEnLS : edgeOk2 (σOf (enL true) wTl2S.S1) (tl2 true) (enL true) 2 wTl2S.S1 (limOf (tl2 true)) = true :=
    by decide +kernel
theorem covTl2SEnLS : (tl2 true).dirty.all (covered (σOf (enL true) wTl2S.S1) [] (tl2 true) (enL true)) = true :=
    by decide +kernel
theorem okTaLSEnLS : edgeOk2 (σOf (enL true) wTaLS.S1) (taL true) (enL true) 2 wTaLS.S1 (limOf (taL true)) = true :=
    by decide +kernel
theorem covTaLSEnLS : (taL true).dirty.all (covered (σOf (enL true) wTaLS.S1) [] (taL true) (enL true)) = true :=
    by decide +kernel
theorem okEnLSBkLZ : edgeOk2 (σOf (bkL true) wEnLS.S0) (enL true) (bkL true) 2 wEnLS.S0 (limOf (enL true)) = true :=
    by decide +kernel
theorem covEnLSBkLZ : (enL true).dirty.all (covered (σOf (bkL true) wEnLS.S0) [] (enL true) (bkL true)) = true :=
    by decide +kernel
theorem okTl1STl2A : edgeOk2 (σOf (tl2 false) wTl1S.S0) (tl1 true) (tl2 false) 2 wTl1S.S0 (limOf (tl1 true)) = true :=
    by decide +kernel
theorem covTl1STl2A : (tl1 true).dirty.all (covered (σOf (tl2 false) wTl1S.S0) [] (tl1 true) (tl2 false)) = true :=
    by decide +kernel
theorem okTl2STl1A : edgeOk2 (σOf (tl1 false) wTl2S.S0) (tl2 true) (tl1 false) 2 wTl2S.S0 (limOf (tl2 true)) = true :=
    by decide +kernel
theorem covTl2STl1A : (tl2 true).dirty.all (covered (σOf (tl1 false) wTl2S.S0) [] (tl2 true) (tl1 false)) = true :=
    by decide +kernel
theorem okTl2STaLA : edgeOk2 (σOf (taL false) wTl2S.S1) (tl2 true) (taL false) 2 wTl2S.S1 (limOf (tl2 true)) = true :=
    by decide +kernel
theorem covTl2STaLA : (tl2 true).dirty.all (covered (σOf (taL false) wTl2S.S1) [] (tl2 true) (taL false)) = true :=
    by decide +kernel
theorem okTl2SEnLA : edgeOk2 (σOf (enL false) wTl2S.S1) (tl2 true) (enL false) 2 wTl2S.S1 (limOf (tl2 true)) = true :=
    by decide +kernel
theorem covTl2SEnLA : (tl2 true).dirty.all (covered (σOf (enL false) wTl2S.S1) [] (tl2 true) (enL false)) = true :=
    by decide +kernel
theorem okTaLSEnLA : edgeOk2 (σOf (enL false) wTaLS.S1) (taL true) (enL false) 2 wTaLS.S1 (limOf (taL true)) = true :=
    by decide +kernel
theorem covTaLSEnLA : (taL true).dirty.all (covered (σOf (enL false) wTaLS.S1) [] (taL true) (enL false)) = true :=
    by decide +kernel
theorem okEnLSBkLA : edgeOk2 (σOf (bkL false) wEnLS.S0) (enL true) (bkL false) 2 wEnLS.S0 (limOf (enL true)) = true :=
    by decide +kernel
theorem covEnLSBkLA : (enL true).dirty.all (covered (σOf (bkL false) wEnLS.S0) [] (enL true) (bkL false)) = true :=
    by decide +kernel
theorem okTl1ATl2S : edgeOk2 (σOf (tl2 true) wTl1A.S0) (tl1 false) (tl2 true) 2 wTl1A.S0 (limOf (tl1 false)) = true :=
    by decide +kernel
theorem covTl1ATl2S : (tl1 false).dirty.all (covered (σOf (tl2 true) wTl1A.S0) [] (tl1 false) (tl2 true)) = true :=
    by decide +kernel
theorem okTl2ATl1S : edgeOk2 (σOf (tl1 true) wTl2A.S0) (tl2 false) (tl1 true) 2 wTl2A.S0 (limOf (tl2 false)) = true :=
    by decide +kernel
theorem covTl2ATl1S : (tl2 false).dirty.all (covered (σOf (tl1 true) wTl2A.S0) [] (tl2 false) (tl1 true)) = true :=
    by decide +kernel
theorem okTl2ATaLS : edgeOk2 (σOf (taL true) wTl2A.S1) (tl2 false) (taL true) 2 wTl2A.S1 (limOf (tl2 false)) = true :=
    by decide +kernel
theorem covTl2ATaLS : (tl2 false).dirty.all (covered (σOf (taL true) wTl2A.S1) [] (tl2 false) (taL true)) = true :=
    by decide +kernel
theorem okTl2AEnLS : edgeOk2 (σOf (enL true) wTl2A.S1) (tl2 false) (enL true) 2 wTl2A.S1 (limOf (tl2 false)) = true :=
    by decide +kernel
theorem covTl2AEnLS : (tl2 false).dirty.all (covered (σOf (enL true) wTl2A.S1) [] (tl2 false) (enL true)) = true :=
    by decide +kernel
theorem okTaLAEnLS : edgeOk2 (σOf (enL true) wTaLA.S1) (taL false) (enL true) 2 wTaLA.S1 (limOf (taL false)) = true :=
    by decide +kernel
theorem covTaLAEnLS : (taL false).dirty.all (covered (σOf (enL true) wTaLA.S1) [] (taL false) (enL true)) = true :=
    by decide +kernel
theorem okEnLABkLZ : edgeOk2 (σOf (bkL true) wEnLA.S0) (enL false) (bkL true) 2 wEnLA.S0 (limOf (enL false)) = true :=
    by decide +kernel
theorem covEnLABkLZ : (enL false).dirty.all (covered (σOf (bkL true) wEnLA.S0) [] (enL false) (bkL true)) = true :=
    by decide +kernel
theorem okTl1ATl2A : edgeOk2 (σOf (tl2 false) wTl1A.S0) (tl1 false) (tl2 false) 2 wTl1A.S0 (limOf (tl1 false)) = true :=
    by decide +kernel
theorem covTl1ATl2A : (tl1 false).dirty.all (covered (σOf (tl2 false) wTl1A.S0) [] (tl1 false) (tl2 false)) = true :=
    by decide +kernel
theorem okTl2ATl1A : edgeOk2 (σOf (tl1 false) wTl2A.S0) (tl2 false) (tl1 false) 2 wTl2A.S0 (limOf (tl2 false)) = true :=
    by decide +kernel
theorem covTl2ATl1A : (tl2 false).dirty.all (covered (σOf (tl1 false) wTl2A.S0) [] (tl2 false) (tl1 false)) = true :=
    by decide +kernel
theorem okTl2ATaLA : edgeOk2 (σOf (taL false) wTl2A.S1) (tl2 false) (taL false) 2 wTl2A.S1 (limOf (tl2 false)) = true :=
    by decide +kernel
theorem covTl2ATaLA : (tl2 false).dirty.all (covered (σOf (taL false) wTl2A.S1) [] (tl2 false) (taL false)) = true :=
    by decide +kernel
theorem okTl2AEnLA : edgeOk2 (σOf (enL false) wTl2A.S1) (tl2 false) (enL false) 2 wTl2A.S1 (limOf (tl2 false)) = true :=
    by decide +kernel
theorem covTl2AEnLA : (tl2 false).dirty.all (covered (σOf (enL false) wTl2A.S1) [] (tl2 false) (enL false)) = true :=
    by decide +kernel
theorem okTaLAEnLA : edgeOk2 (σOf (enL false) wTaLA.S1) (taL false) (enL false) 2 wTaLA.S1 (limOf (taL false)) = true :=
    by decide +kernel
theorem covTaLAEnLA : (taL false).dirty.all (covered (σOf (enL false) wTaLA.S1) [] (taL false) (enL false)) = true :=
    by decide +kernel
theorem okEnLABkLA : edgeOk2 (σOf (bkL false) wEnLA.S0) (enL false) (bkL false) 2 wEnLA.S0 (limOf (enL false)) = true :=
    by decide +kernel
theorem covEnLABkLA : (enL false).dirty.all (covered (σOf (bkL false) wEnLA.S0) [] (enL false) (bkL false)) = true :=
    by decide +kernel
theorem okBkEZSm : edgeOk2 (σOf sm wBkEZ.S1) (bkE true) sm 2 wBkEZ.S1 (limOf (bkE true)) = true := by decide +kernel
theorem covBkEZSm : (bkE true).dirty.all (covered (σOf sm wBkEZ.S1) [] (bkE true) sm) = true := by decide +kernel
theorem okBkEZLp : edgeOk2 (σOf lp wBkEZ.S1) (bkE true) lp 2 wBkEZ.S1 (limOf (bkE true)) = true := by decide +kernel
theorem covBkEZLp : (bkE true).dirty.all (covered (σOf lp wBkEZ.S1) [] (bkE true) lp) = true := by decide +kernel
theorem okBkLZRc : callOk2 (σOf rc wBkLZ.S1) [] [] (bkL true) rc 2 wBkLZ.S1 (limOf (bkL true)) [] [] = true :=
    by decide +kernel
theorem covBkLZRc : (bkL true).dirty.all (covered (σOf rc wBkLZ.S1) (exOf [] []) (bkL true) rc) = true :=
    by decide +kernel
theorem okBkEASm : edgeOk2 (σOf sm wBkEA.S1) (bkE false) sm 2 wBkEA.S1 (limOf (bkE false)) = true := by decide +kernel
theorem covBkEASm : (bkE false).dirty.all (covered (σOf sm wBkEA.S1) [] (bkE false) sm) = true := by decide +kernel
theorem okBkEALp : edgeOk2 (σOf lp wBkEA.S1) (bkE false) lp 2 wBkEA.S1 (limOf (bkE false)) = true := by decide +kernel
theorem covBkEALp : (bkE false).dirty.all (covered (σOf lp wBkEA.S1) [] (bkE false) lp) = true := by decide +kernel
theorem okBkLARc : callOk2 (σOf rc wBkLA.S1) [] [] (bkL false) rc 2 wBkLA.S1 (limOf (bkL false)) [(2, 0, 8)] [] =
    true := by decide +kernel
theorem covBkLARc : (bkL false).dirty.all (covered (σOf rc wBkLA.S1) (exOf [] []) (bkL false) rc) = true :=
    by decide +kernel
theorem okRcSm : edgeOk2 (σOf sm wRc.S0) rc sm 2 wRc.S0 (limOf rc) = true := by decide +kernel
theorem covRcSm : rc.dirty.all (covered (σOf sm wRc.S0) [] rc sm) = true := by decide +kernel
theorem okRcLp : edgeOk2 (σOf lp wRc.S0) rc lp 2 wRc.S0 (limOf rc) = true := by decide +kernel
theorem covRcLp : rc.dirty.all (covered (σOf lp wRc.S0) [] rc lp) = true := by decide +kernel

/-! ## The leaves' facts -/

/-- The pivot's offset as the loop's head computes it below `64` elements: `v[0]`, `v[7 (n / 8)]` or `v[4 (n / 8)]`
less `v`, by two `cmov`s. -/
def pick3U (x : Sym) : Bool :=
  match x with
  | .bin .sub .W64 (.ite _ a (.ite _ b c)) d => a == .var 20 && b == vC && c == vB && d == .var 20
  | _ => false

theorem fE : σLpU (σOf lp wEntry.S0) (.var 5) (.var 4) (.un .trunc .W32 (.var 2)) (.var 3) = true := by
  decide +kernel
theorem fESm : sv (σOf sm wEntry.S1) 20 = .var 5 ∧ sv (σOf sm wEntry.S1) 21 = .var 4 := by decide +kernel
theorem fLpH : wLp.S0.reg .rdi = some (.var 20) ∧ wLp.S0.reg .rsi = some (.var 21) := by decide +kernel
theorem fLpM : wLp.S1.reg .rsp = some (.ptr 0 0) ∧ wLp.S1.reg .rdi = some (.var 20) ∧ wLp.S1.reg .rsi = some vB ∧
    wLp.S1.reg .rdx = some vC ∧ wLp.S1.reg .rcx = some (q8Of (.var 21)) ∧
    QsL.σHas (σOf m3 wLp.S1 [28]) (.var 20) (.var 21) (.var 22) (.var 23) = true := by decide +kernel
theorem fLpAn (b z : Bool) :
    QsL.σPiv (σOf (an b z) wLp.S2) pick3U = true ∧ QsL.al29 (an b z) (σOf (an b z) wLp.S2) = true := by
  cases b <;> cases z <;> decide +kernel
theorem fLpPz (z : Bool) :
    QsL.σPiv (σOf (pz z) wLp.S2) pick3U = true ∧ QsL.al29 (pz z) (σOf (pz z) wLp.S2) = true := by
  cases z <;> decide +kernel
theorem fM3An (b z : Bool) :
    QsL.σPiv (σOf (an b z) wM3.S0) QsL.m3Off = true ∧ QsL.al29 (an b z) (σOf (an b z) wM3.S0) = true := by
  cases b <;> cases z <;> decide +kernel
theorem fM3Pz (z : Bool) :
    QsL.σPiv (σOf (pz z) wM3.S0) QsL.m3Off = true ∧ QsL.al29 (pz z) (σOf (pz z) wM3.S0) = true := by
  cases z <;> decide +kernel
theorem fAnPv (b z : Bool) (B : Cut2) (hB : B = an b z) : sv (σOf B wLp.S2) 24 = sv
    (σOf (an false false) wLp.S2) 24 := by
  subst hB; cases b <;> cases z <;> decide +kernel
theorem fPzPv (z : Bool) : sv (σOf (pz z) wLp.S2) 24 = sv (σOf (pz false) wLp.S2) 24 := by
  cases z <;> decide +kernel
theorem fM3AnPv (b z : Bool) : sv (σOf (an b z) wM3.S0) 24 = sv (σOf (an false false) wM3.S0) 24 := by
  cases b <;> cases z <;> decide +kernel
theorem fM3PzPv (z : Bool) : sv (σOf (pz z) wM3.S0) 24 = sv (σOf (pz false) wM3.S0) 24 := by
  cases z <;> decide +kernel

/-! ## The turns' leaves -/

theorem wT (eq : Bool) (t : TK) (s : Bool) :
    ∃ lv, run code jt cuts (tc eq t s).i (tc eq t s).S = some lv ∧ lv.all (tOk eq t s) = true := by
  cases eq <;> cases t <;> cases s
  exacts [⟨_, wTl1A, by decide +kernel⟩, ⟨_, wTl1S, by decide +kernel⟩, ⟨_, wTl2A, by decide +kernel⟩,
    ⟨_, wTl2S, by decide +kernel⟩, ⟨_, wTaLA, by decide +kernel⟩, ⟨_, wTaLS, by decide +kernel⟩,
    ⟨_, wEnLA, by decide +kernel⟩, ⟨_, wEnLS, by decide +kernel⟩, ⟨_, wTe1A, by decide +kernel⟩,
    ⟨_, wTe1S, by decide +kernel⟩, ⟨_, wTe2A, by decide +kernel⟩, ⟨_, wTe2S, by decide +kernel⟩,
    ⟨_, wTaEA, by decide +kernel⟩, ⟨_, wTaES, by decide +kernel⟩, ⟨_, wEnEA, by decide +kernel⟩,
    ⟨_, wEnES, by decide +kernel⟩]

/-! ## The pivot's swaps and the partitions' starts -/

theorem wAn (b z : Bool) :
    ∃ lv, run code jt cuts (an b z).i (an b z).S = some lv ∧ lv.all (anOk b z) = true := by
  cases b <;> cases z
  exacts [⟨_, wAnEP, by decide +kernel⟩, ⟨_, wAnEZ, by decide +kernel⟩, ⟨_, wAnBP, by decide +kernel⟩,
    ⟨_, wAnBZ, by decide +kernel⟩]

theorem wPz (z : Bool) : ∃ lv, run code jt cuts (pz z).i (pz z).S = some lv ∧ lv.all (pzOk z) = true := by
  cases z
  exacts [⟨_, wPzP, by decide +kernel⟩, ⟨_, wPzZ, by decide +kernel⟩]

theorem wPs (eq : Bool) : ∃ lv, run code jt cuts (psc eq).i (psc eq).S = some lv ∧ lv.all (psOk eq) = true := by
  cases eq
  exacts [⟨_, wPsl, by decide +kernel⟩, ⟨_, wPse, by decide +kernel⟩]

/-! ## The swaps back, the call, the entry -/

theorem wBkE (z : Bool) : ∃ lv, run code jt cuts (bkE z).i (bkE z).S = some lv ∧ lv.all (bkEOk z) = true := by
  cases z
  exacts [⟨_, wBkEA, by decide +kernel⟩, ⟨_, wBkEZ, by decide +kernel⟩]

theorem wBkL (z : Bool) : ∃ lv, run code jt cuts (bkL z).i (bkL z).S = some lv ∧
    lv.all (bkLOk ProverAsm.Contract.Sort.quicksortUsizeLabel z) = true := by
  cases z
  exacts [⟨_, wBkLA, by decide +kernel⟩, ⟨_, wBkLZ, by decide +kernel⟩]

theorem wRcOk : ∃ lv, run code jt cuts rc.i rc.S = some lv ∧ lv.all rcOk = true := ⟨_, wRc, by decide +kernel⟩

theorem wEntOk : ∃ lv, run code jt cuts entry.i entry.S = some lv ∧ lv.all entOk = true :=
  ⟨_, wEntry, by decide +kernel⟩

end

end ProverAsm.Bus.X64.Sort.QsU
