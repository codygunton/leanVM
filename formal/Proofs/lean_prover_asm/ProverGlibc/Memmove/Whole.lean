module

public import ProverGlibc.Memmove.Blocks
public import ProverGlibc.Memmove.Forward
public import ProverGlibc.Memmove.Backward
public import ProverGlibc.Memmove.Movsb
public import ProverGlibc.Memmove.NonTemporal
public import ProverGlibc.Memmove.Small
import ProverAsm.Heavy

/-!
# glibc's `memmove`, all paths

`memmove_run`: placed anywhere, from every state that satisfies `Entry`, the text returns with the bytes moved. The strings may overlap, and each value of the four tuning words within glibc's bounds is allowed.
-/

namespace ProverGlibc.Memmove

open NativeRustcX64 NativeRustcX64.Sym ProverGlibc.Text.Memmove

public section

/-- **glibc's `memmove` moves the bytes.** -/
theorem memmove_run [Host] {k : Nat} {m : MachineData} (hp : Placed code k) (he : Entry m) : Eventually (step1 Host.exe) (Post m) ⟨m, Host.addrOf k⟩ :=
  have b : Blocks m k :=
    { small := fun _ h h1 h2 ↦ big_65 hp he h h1 h2
      fwd := fun _ h h1 h2 ↦ fwd hp he h h1 h2
      bwd := fun _ h h1 h2 ↦ bwd hp he h h1 h2
      movs1 := fun _ h h1 h2 h3 h4 ↦ movs1 hp he h h1 h2 h3 h4
      movs2 := fun _ h h1 h2 h3 ↦ movs2 hp he h h1 h2 h3
      nt := fun _ h h1 h2 ↦ nt hp he h h1 h2 }
  entry_big hp he (fun st hpc ht hρ hd hn ↦ small hp he ⟨hpc, ht, hρ, OInv.start (F m) st.data hd⟩ hn) fun _ h ↦ big_6 hp he h fun _ h' hn ↦ choose hp he b h' hn

end

end ProverGlibc.Memmove
