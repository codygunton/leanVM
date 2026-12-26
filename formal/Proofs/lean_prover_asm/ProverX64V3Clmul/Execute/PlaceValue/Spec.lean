module

public import ProverX64V3Clmul.Execute.PlaceValue.Entry
public import ProverX64V3Clmul.Execute.PlaceValue.Steps
public import ProverX64V3Clmul.Execute.PlaceValue.Tail
public import ProverX64V3Clmul.Execute.PlaceValue.Walks.C0
public import ProverX64V3Clmul.Execute.PlaceValue.Walks.C1
public import ProverX64V3Clmul.Execute.PlaceValue.Walks.C2
public import ProverX64V3Clmul.Execute.PlaceValue.Walks.C3
public import ProverX64V3Clmul.Execute.PlaceValue.Walks.C4
public import ProverX64V3Clmul.Execute.PlaceValue.Walks.C5
public import ProverX64V3Clmul.Execute.PlaceValue.Walks.C6
public import ProverX64V3Clmul.Execute.PlaceValue.Walks.C7
public import ProverAsm.Heavy

/-!
# `isa::keccak::place_value` on x86-64 meets its contract

`placeValue_spec`: placed anywhere, with the runtime's `malloc`, `memcpy` and `free` meeting their
contracts with `S` bytes of stack, `place_value` meets `PlaceValueSpec` with `S + 192`: it returns
the cells `placeValue` gives in a new `Vec`, and the fills, or stops where an allocation fails. The
proof runs the steps from the entry (`entry_step`) to the tail call of `free` (`tail_step`) over
the cell's walks (`walksOf`).
-/

namespace ProverX64V3Clmul.Execute.PlaceValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.KeccakPlaceValue (code)

public section

/-- The walks of the cell `c`. -/
def walksOf : (c : Fin 8) → WalkSet c.val
  | ⟨0, _⟩ => walks0
  | ⟨1, _⟩ => walks1
  | ⟨2, _⟩ => walks2
  | ⟨3, _⟩ => walks3
  | ⟨4, _⟩ => walks4
  | ⟨5, _⟩ => walks5
  | ⟨6, _⟩ => walks6
  | ⟨7, _⟩ => walks7

variable [Host] {k : Nat}

/-- **The run from the entry**: the return `PlaceValueSpec` asks for, or an allocation failure. -/
theorem run (hp : Placed code k) {c : Call} (he : Entry c) (hmal : MallocSpec c.rt c.S)
    (hmcp : MemcpySpec c.S) (hfree : FreeSpec c.rt c.S) : Goal c ⟨c.m0, Host.addrOf k⟩ :=
  entry_step hp he (walksOf c.cc) hmal
    (fun _ _ hA => allocA_step he (walksOf c.cc) hp
      (fun _ _ hA => cpy_step he (walksOf c.cc) hp hmcp
        (fun _ _ hA => bytes_step he (walksOf c.cc) hp hmal
          (fun _ _ hA => allocB_step he (walksOf c.cc) hp
            (fun _ _ hA => copy_step he (walksOf c.cc) hp
              (fun _ _ hA => tail_step he (walksOf c.cc) hp hfree hA) hA) hA) hA) hA) hA)
    (entry_at he).toRel

/-- **`isa::keccak::place_value` meets its contract**, the runtime's `malloc`, `memcpy` and `free`
meeting theirs. -/
theorem placeValue_spec (hp : Placed code k) {rt : Runtime} {S : Nat} (hmal : MallocSpec rt S)
    (hmcp : MemcpySpec S) (hfree : FreeSpec rt S) : SegWalk.PlaceValueSpec rt (S + fsz) := by
  intro σ prior lanes cc m0 hpre
  let c : Call := ⟨rt, S, σ, prior, lanes, cc, m0⟩
  have he : Entry c := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hpre
    have h0 : (addrOf ".LCPI195_0").toNat % ProverAsm.Statement.tableAlign ".LCPI195_0" = 0 :=
      (h12 _ List.mem_cons_self).1.2
    have hal : ProverAsm.Statement.tableAlign ".LCPI195_0" = 32 := by decide
    rw [hal] at h0
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h0⟩
  rw [hp.label (j := 0) (by rfl), Nat.add_zero]
  exact run hp he hmal hmcp hfree

end

#guard_axioms placeValue_spec

end ProverX64V3Clmul.Execute.PlaceValue
