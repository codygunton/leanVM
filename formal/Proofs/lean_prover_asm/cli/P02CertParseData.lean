import ProverAsm.P02CertSrc.ParseFast

/-!
# What the bridge's parser reads of the linked file, as numbers

`gen.py` runs this file (`lake env lean --run ParseData.lean FILE`) and writes the parser's part of the certificate from what it prints: the headers, the sections, the dynamic
entries, the symbols and the relocations of `FILE`, as the bridge's own parser (`NativeRustc.Binary.Elf64.parse`) returns them, with the offsets of the tables. It proposes the
literals only; the kernel checks each of them against the bytes (`ProverAsm.P02Cert.Parse`).
-/

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness ProverAsm.Runtime.X64 ProverAsm.Runtime.X64.ParseFast

def line (k : String) (xs : List Nat) : IO Unit := IO.println s!"{k} {" ".intercalate (xs.map toString)}"

def main (args : List String) : IO UInt32 := do
  let raw ← IO.FS.readBinFile args.head!
  let .ok f := parse raw | IO.eprintln "parse failed"; return 1
  let e := f.ehdr
  line "eh" [e.eType.toNat, e.eMachine.toNat, e.eEntry.toNat, e.ePhoff, e.eShoff, e.ePhentsize, e.ePhnum, e.eShentsize, e.eShnum, e.eShstrndx]
  for p in f.phdrs do line "ph" [p.pType.toNat, p.pFlags.toNat, p.pOffset, p.pVaddr, p.pFilesz, p.pMemsz]
  for s in f.shdrs do line "sh" [s.shNameOff, s.shType.toNat, s.shFlags.toNat, s.shAddr, s.shOffset, s.shSize, s.shLink, s.shInfo, s.shEntsize]
  let some es := f.dynEntries | IO.eprintln "no dynamic entries"; return 1
  for x in es do line "es" [x.1.toNat, x.2.toNat]
  let tag := fun (d : UInt64) ↦ ((es.find? (·.1 == d)).map (·.2.toNat)).getD 0
  let off := fun (d : UInt64) (k : Nat) ↦ (vaddrToFileOff raw f.phdrs (tag d) k).getD 0
  let nD := tag DT_RELASZ / 24
  let D := f.dynsym.map dsymOf
  for d in D do line "ds" [d.key, d.shndx]
  for r in f.relas do line "ra" [r.offset, r.symIdx.toNat, r.rType.toNat, r.addend.toBitVec.toNat]
  line "nd" [nD]
  line "off" [off DT_SYMTAB (24 * D.length), off DT_STRTAB (tag DT_STRSZ), tag DT_STRSZ, off DT_RELA (24 * nD), off DT_JMPREL (tag DT_PLTRELSZ)]
  for (k, v) in symRows 0 f.symtab do line "sy" [k, v]
  for i in impRows f do line "im" [i.key, i.shndx, i.slot, i.add]
  let some seg := (f.phdrs.filter (·.pType == 7)).head? | IO.eprintln "no PT_TLS"; return 1
  let some blk := tlsBlock f | IO.eprintln "no tls block"; return 1
  line "tls" [seg.pMemsz, blk]
  return 0
