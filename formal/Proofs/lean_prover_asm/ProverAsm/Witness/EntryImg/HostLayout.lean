module

public import ProverAsm.Witness.EntryImg.Layout
public import ProverAsm.Runtime.LibcWitness.Heap
public import Bridge.NativeRustcX64.Code.Common.Memcpy
public import Bridge.NativeRustcX64.Code.Common.Memset

/-!
# The joint witness: the host's layout

`jspec` and `jlay`: the witness's C library and rustc's `memcpy` and `memset`, where `LibcWitness.lay` has them, the
runtime's GOT slots, and one section per label that the entries' premises name (`secLabels`), at the address of
`Layout.lean` (`secAddrs`). A section is one zero byte: a label's address is all that the premises take of the program;
the tables' bytes are data memory (`Mem.lean`). `HostSecs.lean` and `HostLabels.lean` check the layout by the kernel.
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64

/-- The labels of the entries' premises: the five `@DTPOFF`s, the `tls_index`es, the statics, the read-only and the
relocated tables. -/
def secLabels : List Label :=
  [scratchDtpoffLabel, spawnHooksDtpoffLabel, inTaskDtpoffLabel, workerIdDtpoffLabel, keysDtpoffLabel] ++
    (tlsIndexSyms ++
    ((List.range 15).map (fun i ↦ (dat i).1) ++ (roSecs.map (·.1) ++ proverRelro.map (·.1))))

/-- Their addresses, in the mode `neg` of the link (`modOff`). -/
def secAddrs (neg : Bool) : List Nat :=
  [modOff neg, modOff neg + 0x28, modOff neg + 0x58, modOff neg + 0x60, modOff neg + 0x78] ++
    ((List.range 9).map tlsAddr ++
    ((List.range 15).map datAddr ++ ((List.range roSecs.length).map roAddr ++
      (List.range proverRelro.length).map relAddr)))

/-- The host's functions and sections. -/
def jspec : X64ElfSpec where
  codeFns := [("libc", LibcWitness.libc), (Common.Memcpy.entryLabel, Common.Memcpy.code),
    (Common.Memset.entryLabel, Common.Memset.code)]
  rodataSecs := secLabels.map fun l ↦ (l, [0])
  gotSyms := []
  hiddenSyms := []

/-- Their layout: the functions at `0x100000`, `0x200000` and `0x300000`, every instruction, alignment and no-op 4
bytes, as `LibcWitness.lay` has them, and its GOT slots. -/
def jlay (neg : Bool) : X64ElfLayout where
  codeAddrs := [0x100000, 0x200000, 0x300000]
  instrSizes := jspec.codeFns.map fun f ↦ (f.2.filter NativeRustc.ElfWitness.sizedByLayout).map fun _ ↦ 4
  rodataAddrs := secAddrs neg
  gotAddrs := runtimeSyms.zipIdx.map fun (l, j) ↦ (l, 0xA000 + 8 * j)

end ProverAsm.Witness.EntryImg

end
