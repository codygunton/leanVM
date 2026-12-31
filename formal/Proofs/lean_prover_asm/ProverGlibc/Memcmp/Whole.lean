module

public import ProverGlibc.Memcmp.Small
public meta import ProverGlibc.Memcmp.Common
public meta import ProverGlibc.Frame
public meta import ProverGlibc.Text.Memcmp
import ProverAsm.Heavy

/-!
# glibc's `memcmp`

`memcmp_run`: placed anywhere, from every state that satisfies `Entry`, the text returns with EAX zero exactly when the strings are the same, and with the memory as before. This is what `bcmp` promises.
The sign of the result, which `memcmp` promises too, is not stated: the prover calls only `bcmp`.
-/

namespace ProverGlibc.Memcmp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverGlibc.Text.Memcmp

public section

sym_walk w0 := run code jt [3, 198] 0 gprInit

variable [Host] {k : Nat}

/-- **glibc's `memcmp` compares.** -/
theorem memcmp_run {m : MachineData} (hp : Placed code k) (he : Entry m) : Eventually (step1 Host.exe) (Post m) ⟨m, Host.addrOf k⟩ := by
  have hn : (F m).n < 2 ^ 64 := (reg m .rdx).isLt
  have h : CAt (F m) m k 0 (ρ0 m) (fun _ ↦ none) ⟨m, Host.addrOf k⟩ :=
    ⟨rfl, rfl, fun _ _ ↦ rfl, rfl, rfl, ⟨(BitVec.add_zero _).symm, (BitVec.add_zero _).symm, num_of rfl, trivial⟩, fun _ _ _ h ↦ nomatch h⟩
  refine h.branch hp w0 (by decide) (fun g hg ↦ kept h.roles rfl hg) (fun hc st1 h1 _ ↦ ?_) fun hc st1 h1 _ ↦ ?_
  all_goals rw [jb_eval] at hc
  · exact small hp he h1 (of_decide_eq_true hc)
  · exact large hp he h1 (Nat.not_lt.mp (of_decide_eq_false hc))

end

end ProverGlibc.Memcmp
