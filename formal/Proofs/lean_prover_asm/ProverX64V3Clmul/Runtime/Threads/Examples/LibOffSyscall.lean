module

public import ProverX64V3Clmul.Runtime.Threads.WalkLib

/-!
# `LibOffProg` and a library entry that is a label of the program (threads, a check)

`LibOffProg lib` asks that no directive of ANY placed list of directives is at a place of `lib`. A host that carries
the C library as sections of its program (P.02's and P.03's hosts: each section a label and one byte) has the label
`syscall` in its program, and the one-directive list `[.label "syscall"]` is placed at it. So `LibOffProg lib` and
`lib (label! "syscall")` (`WinLib.hsys`, `ParkFeet.hsys`, the start line's `StartLibs.sys`) can not hold together on
such a host: `libOff_not_syscall`.
-/

namespace ProverAsm.Threads.Examples

open NativeRustcX64

@[expose] public section

/-- **A label of the program is a place of no library that `LibOffProg` allows.** -/
theorem libOff_not_label [Host] {lib : Int64 → Prop} {l : Kraken.Label} {k : Nat}
    (hk : Host.prog.findIdx? (· = .label l) = some k) (hoff : LibOffProg lib) : ¬ lib (Kraken.label! l) := by
  obtain ⟨hlt, hget, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
  have he : Host.prog[k] = .label l := of_decide_eq_true hget
  have hp : Placed [.label l] k := by
    refine ⟨List.isInfixAt_iff_getElem?.mpr fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · obtain rfl : i = 0 := by simpa using hi
      simp [List.getElem?_eq_getElem hlt, he]
    · obtain rfl : j = 0 := by simpa using hj
      exact hk
  rw [label_eq_addrOf hk]
  exact hoff [.label l] k 0 hp Nat.zero_lt_one

/-- **`LibOffProg lib` and `lib (label! "syscall")` contradict each other** on a host whose program has the label
`syscall` (the recorded host: the library's sections are in its program). -/
theorem libOff_not_syscall [Host] {lib : Int64 → Prop} {k : Nat}
    (hk : Host.prog.findIdx? (· = .label "syscall") = some k) (hoff : LibOffProg lib)
    (hsys : lib (Kraken.label! "syscall")) : False :=
  libOff_not_label hk hoff hsys

end

end ProverAsm.Threads.Examples
