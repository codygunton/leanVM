import Bridge.Elf.Binary.DecodeX64
import ProverGlibc.Text.Memmove

/-!
Checks that the text that the proofs use is the file's: Kraken's decoder reads the bytes at the function's address in the library, in a segment that is executable and not writable, as
`ProverGlibc.Text.Memmove.code`, with the branches and the data words at their addresses. `lake env lean --run scripts/glibc-mem/check.lean FILE`.
-/

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "check.lean FILE"; return 1
  let bs ← IO.FS.readBinFile file
  -- only the headers: `Elf64.parse` refuses a file with packed relocations (DT_RELR), as glibc's is. They change data only, and the function is in a segment that is not writable
  let f ← match (do let h ← parseEhdr bs; pure (h, ← parsePhdrsAux bs h.ePhoff h.ePhentsize h.ePhnum 0 [])) with
    | .ok (h, ps) => pure ({ bytes := bs, ehdr := h, phdrs := ps, shdrs := [], symtab := [], dynsym := [], relas := [] } : File)
    | .error e => IO.eprintln s!"{file}: {e}"; return 1
  let code := ProverGlibc.Text.Memmove.code
  let a := ProverGlibc.Text.Memmove.addr
  -- the length is that of `.eh_frame`, which the generator checks
  let len := 1758
  let some s := f.vaddrToSlice a len | IO.eprintln "the address is in no segment"; return 1
  -- two passes, as for the prover's own functions: the sizes and the labels' addresses, then each instruction and its targets
  let (sizes, labels) ← match scanX64Layout s a code with
    | .ok r => pure r
    | .error e => IO.eprintln e; return 1
  let tab := labels ++ ProverGlibc.Text.Memmove.words
  match matchX64Program s a code (fun x ↦ (tab.find? (·.1 == x)).map (·.2)) (fun _ ↦ false) with
  | .ok z =>
    let ok := z == sizes && z.sum == len && f.isExecNonWritable a len
    IO.println s!"memmove at {a}: {code.length} directives, {z.sum} bytes: {if ok then "the text is the file's" else "FAILED"}"
    return if ok then 0 else 1
  | .error e => IO.eprintln e; return 1
