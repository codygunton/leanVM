import Bridge.Elf.X64.HostExt
import ProverGlibc.Text.Memmove

/-!
Checks that the text that the proofs use is the file's: Kraken's decoder reads the bytes at the function's address in the library, in a segment that is executable and not writable, as
`ProverGlibc.Text.Memmove.code`, with the branches and the data words at their addresses. `lake env lean --run scripts/glibc-mem/check.lean FILE`.
-/

open NativeRustcX64 NativeRustcX64.BinaryBridge NativeRustc.Binary.Elf64 NativeRustc.Binary.X64

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "check.lean FILE"; return 1
  let .ok f := NativeRustc.Binary.Elf64.parse (← IO.FS.readBinFile file) | IO.eprintln s!"{file}: no ELF file"; return 1
  let code := ProverGlibc.Text.Memmove.code
  let a := ProverGlibc.Text.Memmove.addr
  -- the length is that of `.eh_frame`, which the generator checks
  let len := 1758
  let some s := f.vaddrToSlice a len | IO.eprintln "the address is in no segment"; return 1
  -- two passes: the sizes first, then the labels at their addresses
  let sizes ← match matchX64Program s a code (fun _ ↦ some a) (fun _ ↦ true) with
    | .ok z => pure z
    | .error e => IO.eprintln s!"sizes: {repr e}"; return 1
  let tab := x64ProgramLabels a code sizes ++ ProverGlibc.Text.Memmove.words
  match matchX64Program s a code (fun x ↦ (tab.find? (·.1 == x)).map (·.2)) (fun _ ↦ false) with
  | .ok z =>
    let ok := z == sizes && z.sum == len && f.isExecNonWritable a len && f.noRelasInRange a len
    IO.println s!"memmove at {a}: {code.length} directives, {z.sum} bytes: {if ok then "the text is the file's" else "FAILED"}"
    return if ok then 0 else 1
  | .error e => IO.eprintln s!"{repr e}"; return 1
