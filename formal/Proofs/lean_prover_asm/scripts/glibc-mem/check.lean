import Bridge.Elf.Binary.DecodeX64
import ProverGlibc.Text.Memcmp
import ProverGlibc.Text.Memmove
import ProverGlibc.Text.Memset

/-!
Checks that the texts that the proofs use are the file's: Kraken's decoder reads the bytes at each function's address in the library, in a segment that is executable and not writable, as the
text, with the branches and the data words at their addresses. `lake env lean --run scripts/glibc-mem/check.lean FILE`.
-/

open Kraken.X64 NativeRustc.Binary.Elf64 NativeRustc.Binary.X64

/-- One function: its name, its text, its address and length in the file, and the addresses of its data words. -/
def check (f : File) (name : String) (code : Program) (a len : Nat) (words : List (String × Nat)) : Except String Unit := do
  let some s := f.vaddrToSlice a len | throw "the address is in no segment"
  -- two passes, as for the prover's own functions: the sizes and the labels' addresses, then each instruction and its targets
  let (sizes, labels) ← scanX64Layout s a code
  let tab := labels ++ words
  let z ← matchX64Program s a code (fun x ↦ (tab.find? (·.1 == x)).map (·.2)) (fun _ ↦ false)
  unless z == sizes && z.sum == len do throw "the sizes disagree"
  unless f.isExecNonWritable a len do throw s!"{name} is not in a segment that is executable and not writable"

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "check.lean FILE"; return 1
  let bs ← IO.FS.readBinFile file
  -- only the headers: `Elf64.parse` refuses a file with packed relocations (DT_RELR), as glibc's is. They change data only, and the functions are in a segment that is not writable
  let f ← match (do let h ← parseEhdr bs; pure (h, ← parsePhdrsAux bs h.ePhoff h.ePhentsize h.ePhnum 0 [])) with
    | .ok (h, ps) => pure ({ bytes := bs, ehdr := h, phdrs := ps, shdrs := [], symtab := [], dynsym := [], relas := [] } : File)
    | .error e => IO.eprintln s!"{file}: {e}"; return 1
  let mut bad := 0
  for (name, pre, code, a, len, words) in [
      ("memmove", ProverGlibc.Text.Memmove.pre, ProverGlibc.Text.Memmove.code, ProverGlibc.Text.Memmove.addr, ProverGlibc.Text.Memmove.size, ProverGlibc.Text.Memmove.words),
      ("memset", ProverGlibc.Text.Memset.pre, ProverGlibc.Text.Memset.code, ProverGlibc.Text.Memset.addr, ProverGlibc.Text.Memset.size, ProverGlibc.Text.Memset.words),
      ("bcmp", ProverGlibc.Text.Memcmp.pre, ProverGlibc.Text.Memcmp.code, ProverGlibc.Text.Memcmp.addr, ProverGlibc.Text.Memcmp.size, ProverGlibc.Text.Memcmp.words)] do
    match check f name (pre ++ code) a len words with
    | .ok () => IO.println s!"{name}: the text is the {len} bytes at {a}"
    | .error e => IO.eprintln s!"{name}: {e}"; bad := 1
  return bad
