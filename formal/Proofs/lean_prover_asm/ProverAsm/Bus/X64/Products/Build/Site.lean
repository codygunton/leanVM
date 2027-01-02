module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
import ProverAsm.Heavy

/-!
# The dispatch of `next_level` inlined in `prove_products_with` (x86-64): its code, and the checks on it

`levelSite`: from the test of `POOL` at 743 to the clear of `IN_TASK` at 853, for the job with the vtable 5 of `gkrVtables`. `levelSite_ok`: the publication, the window that other threads can see, the wait and the release, each by a walk of
the code from a state that knows only what the site assumes.
-/

namespace ProverAsm.Bus.X64.Products.Build

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code)

@[expose] public section

/-- The jumps of `levelSite`: `(directive, target)`. -/
def levelJt : List (Nat × Nat) :=
    [(745, 1037), (754, 1041), (758, 1050), (764, 8693), (777, 8706), (781, 1002), (794, 790), (799, 806), (805, 801), (812, 1060), (816, 1067), (822, 8714), (828, 833), (832, 1098), (837, 1075), (839,
    845), (844, 1107), (850, 1087), (852, 8908), (1007, 1013), (1012, 782), (1016, 1009), (1019, 1009), (1024, 1009), (1032, 1009), (1036, 710), (1040, 746), (1049, 759), (1058, 765), (1059, 8693), (1066,
    817), (1073, 823), (1074, 8714), (1085, 840), (1086, 845), (1096, 853), (1097, 8908), (1103, 833), (1106, 833), (1112, 845), (1115, 845)]

/-- **The dispatch of `next_level`**: the pool in RCX at the opening and in R14 at the call of `drain`; the frame's word 336 holds it in between and in the release, and 384 the lock's address. The count of the tasks is in R15, the
environment at 992. R14 comes back from the frame's word 464. -/
def levelSite : SiteC where
  code := code
  jt := levelJt
  N := 3072
  tk := .r15
  kn := []
  start := 743
  openI := 773
  ret := 787
  out := 19
  fin := 853
  pR := .r14
  slots := [336]
  regs := [(.rbp, .kept), (.r12, .kept), (.r13, .kept), (.r14, .rel 464)]
  lk := none
  lslot := some 384
  frW := [(336, 8), (384, 8), (304, 4), (216, 8)]
  vt := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.20"
  env := 992
  cert := ⟨786, 1014, [.r14], [336], [], [(".LGkrProveProductsWith_98", 782), (".LGkrProveProductsWith_122", 1002), (".LGkrProveProductsWith_123", 1009), (".LGkrProveProductsWith_124", 1013), (".LGkrProveProductsWith_1043", 8706)]⟩
  pubX := [1037, 1041, 1050, 8693, 8706]
  relX := [1060, 1067, 8714, 1098, 1075, 1107, 1087, 8908]
  pO := .rcx
  pslot := some 336

end

theorem levelSite_pub : levelSite.pubOk = true := by decide +kernel
theorem levelSite_opn : Open.check levelSite.cert levelSite.fins levelSite.code levelSite.hd 60 levelSite.openI (Open.openSt levelSite.pO levelSite.pslot.toList levelSite.cert) = true := by decide +kernel
theorem levelSite_fixed : levelSite.fins.fixed levelSite.cert = true := by decide +kernel
theorem levelSite_fin : levelSite.finOk = true := by decide +kernel
theorem levelSite_chk : Quiet.check levelSite.pR levelSite.slots levelSite.wcode levelSite.out (Quiet.start levelSite.known) = true := by decide +kernel
theorem levelSite_wait : levelSite.waitOk = true := by decide +kernel
theorem levelSite_last : Quiet.isInstr levelSite.wcode[levelSite.out - 1]? = true := by decide +kernel
theorem levelSite_rel : levelSite.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem levelSite_ok : levelSite.Ok :=
  ⟨levelSite_pub, levelSite_opn, levelSite_fixed, levelSite_fin, levelSite_chk, levelSite_wait, levelSite_last, levelSite_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end ProverAsm.Bus.X64.Products.Build

#guard_axioms ProverAsm.Bus.X64.Products.Build.levelSite_ok
