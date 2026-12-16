This is just a draft. Eventually I'll move this either to its own deployed web page or to some forum
like ethmagicians

I think it's ideal for me to just start writing rather than think too much or have the computer
start.

---

# Introduction

The Ethereum Foundation’s Research Engineering team has recently established ongoing formal
verification of the [leanSPHINCS](https://github.com/leanEthereum/leanVM/pull/946) and
[leanXMSS](https://github.com/leanEthereum/leanVM/pull/990) verifiers exposed by leanVM’s for
execution (x86-64 and AArch64 on Linux) in following languages: <TODO: list>. This post precisely describes
the assurances that are provided. The proofs are at the assmebly level via the tool
[Kraken](https://github.com/AeneasVerif/kraken/tree/e5edac08b92335b6a437a11a3d71f7982ae73602), a
joint project of the Lean FRO, Google, and Inria. 

Our verification effort used Lean4 and tooling build around that language, and for the rest of our post we will assume that context.

# Details

Verification at the assembly level requires a correct description of the target host platform in Lean4. Given this, the task breaks down into proving the effects of sequences of instructions on machine state, and connecting those proven states to the specification of the program (in our case, Lean4 specifications of the two signature schemes).

The idea situation for us would be if Intel and ARM maintained canonical specifications of their ISAs in Lean4. Unfortunately, this is not the case; <description of Intel's spec>, and <description of ARM's spec>, so we have to choose a Lean4 implementation and treat that as a specification. This is a key factor motivating our choice of the Kraken framework. <Provide evidence that they have good specs and reiterate the high quality and diverse group of owners>.

We demonstrate how to apply Kraken in an example. Then we link the example to the actual leanSPHINCS and leanXMSS examples, and finally we describe the trusted code base (TCB) of our effort.

## Kraken: <place github link to repo>

### A simple example

We will prove correctness of the following function:

```rust
#[no_mangle]
pub unsafe extern "C" fn xor64(a: *const u8, b: *const u8) -> u64 {
    // SAFETY: Both pointers have eight readable bytes. The loads do not require alignment.
    let (a, b) = unsafe { (a.cast::<u64>().read_unaligned(), b.cast::<u64>().read_unaligned()) };
    u64::from_le(a) ^ u64::from_le(b)
}
```

It receives two pointers and reads an eight-byte, little-endian word from each. The caller must supply initialized bytes that stay unchanged
throughout the call. Note that the buffers can overlap and need not be aligned. We use pointers to show how the proof connects bytes in the caller’s memory to the specification’s inputs, as it does for leanSPHINCS <XMSS TOO? if so mention both>.

The Lean specification is just about the content of the program: it takes two 64-bit words and returns their bitwise XOR:

```lean
def xorSpec (a b : BitVec 64) : BitVec 64 := a ^^^ b
```

By
[design](https://github.com/AeneasVerif/kraken/blob/e5edac08b92335b6a437a11a3d71f7982ae73602/README.md#design),
Kraken works on assembly directives, not ELF bytes so that a proof can apply to more than one link
layout. We compile the function for x86-64 Linux to an object file and emit assembly:

```sh
mkdir -p build
rustc +1.99.1 --target x86_64-unknown-linux-gnu --crate-type lib -O \
  --emit=asm=build/xor.s,obj=build/xor.o xor.rs
```

Here is the function in `build/xor.s`:

```asm
xor64:
	.cfi_startproc
	movq	(%rsi), %rax
	xorq	(%rdi), %rax
	retq
.Lfunc_end0:
```

Kraken represents the function as an x86-64 `Program`, an alias for `List (Kraken.Directive Instr ConstExpr)`, a linked list of "directives", each being a label, an instruction, raw bytes, or a data word. In this example, the list contains the `xor64` entry label and three instructions. We extract the label and the function from the assembly file. We omit `.cfi_startproc` because it supplies information for stack unwinding and the scope of this example does not involve the function being called externally. The handwritten helper `compiled_xor64` parses the text when Lean processes the definition below. The name `code` refers to the resulting list.

For a small example, you can skip the helper. Copy the label and instructions into Kraken’s `⸨prog| … ⸩` notation. Lean calls Kraken’s parser when it reads the definition. The result is the same `Program`, named `Xor64.code`.

```lean
import Kraken.X64.Parser

open Kraken.X64.Parser

namespace Xor64

def entryLabel : Label := "xor64"

def code : Program := ⸨prog|
xor64:
  movq (%rsi), %rax
  xorq (%rdi), %rax
  retq
⸩

end Xor64
```

To state the premises of the theorem, we need to say where our function runs and what the caller supplies. Kraken’s `Host` abstraction gives the program layout. The leanVM predicate `Placed Xor64.code kXor` puts our function at position `kXor` in the host’s list and connects its entry label to that position. This lets the theorem apply without fixing a machine address. 

The claim of the theorem has the form `Eventually step post start`, a Kraken predicate says that every execution from state `start` under transition rule `step` reaches a state that satisfies `post`. The post-condition is as follows.

```lean
def ReturnCorrect (a b : BitVec 64) (initState : MachineData) (retAddr : Int64)
    (finalState : MachineState) : Prop :=
  finalState.pc = retAddr ∧
  rspOf finalState.data = rspOf initState + 8#64 ∧
  reg finalState.data .rax = Xor64.xorSpec a b ∧
  SameOutside initState.dmem finalState.data.dmem
    (InRange (stackBottom initState xorStackSize) xorStackSize) ∧
  Saved initState finalState.data ∧
  finalState.data.zmms = initState.zmms ∧
  finalState.data.df = initState.df
```

Here is the statement of `verify_correct`. Kraken’s `step1` describes one execution step in the ISA specified (for us, x86-64 or AArch64). `Eventually (step1 Host.exe)` says that every execution from the given entry state reaches a state that meets `ReturnCorrect`. This condition gives the return address, restored stack pointer, XOR result, and state that the call preserves.

```lean
theorem verify_correct [Host] {kXor : Nat} (hXor : Placed Xor64.code kXor)
    (a b : BitVec 64) (initState : MachineData) (retAddr : Int64)
    (_hStackOk : StackOk initState xorStackSize)
    (hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hInputABuf : ReadOnlyBuf initState.dmem (reg initState .rdi) (wordBytes (UInt64.ofBitVec a))
      initState (xorStackSize + retAddrSize))
    (hInputBBuf : ReadOnlyBuf initState.dmem (reg initState .rsi) (wordBytes (UInt64.ofBitVec b))
      initState (xorStackSize + retAddrSize)) :
    Eventually (step1 Host.exe) (ReturnCorrect a b initState retAddr)
      ⟨initState, label Xor64.entryLabel⟩
```

Each `ReadOnlyBuf` premise connects one pointer to the eight bytes of its input word. It also requires that the buffer does not cross the end of the address space or overlap the stack region. The two input buffers can overlap each other.

The proof follows the instructions: `movq` loads `b`, `xorq` loads `a` and computes the result, and `retq` pops the return address. The function uses no stack space below `%rsp`, so `SameOutside` requires all data memory to stay unchanged.

That last condition does not tell us which bytes the function reads. For that, `verify_confined` starts with a model in which only the two inputs and the return address are mapped as data memory. The theorem proves that the function still returns with the same guarantees. Kraken rejects loads from unmapped data memory, so the function cannot read outside these regions in that run.

```lean
theorem verify_confined [Host] {kXor : Nat} (hXor : Placed Xor64.code kXor)
    (a b : BitVec 64) (initState : MachineData) (retAddr : Int64)
    (hStackOk : StackOk initState xorStackSize)
    (hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hInputABuf : ReadOnlyBuf initState.dmem (reg initState .rdi) (wordBytes (UInt64.ofBitVec a))
      initState (xorStackSize + retAddrSize))
    (hInputBBuf : ReadOnlyBuf initState.dmem (reg initState .rsi) (wordBytes (UInt64.ofBitVec b))
      initState (xorStackSize + retAddrSize)) :
    let allowedRegions := [
      (rspOf initState, retAddrSize),
      (reg initState .rdi, 8), (reg initState .rsi, 8)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 Host.exe) (ReturnCorrect a b confinedState retAddr)
      ⟨confinedState, label Xor64.entryLabel⟩
```


Assuming the trusted code base, a reader could be convinced of the correctness of our rust program relative to the spec by simply understanding the two `verify_*` theorems. As for the compliance proof, Kraken supplies the instruction rules, but it does not take `verify_correct` and produce a proof on its own.

**Turn a premise into a machine fact.** `ReadOnlyBuf` combines three facts: the bytes are present, the buffer does not wrap around, and it does not overlap the stack. In Lean, `hInputBBuf.1` selects the first fact, `BytesAt`: memory at the address in `%rsi` holds the eight bytes of `b`. We pass that fact to `loadWord`, a lemma that proves that Kraken’s load at that address returns `b`. The lemma does not run a load; it gives us an equality to use when we prove the instruction step. The `change` line rewrites the address in the form the instruction rule uses. The `_` lets Lean infer the unchanged right side.

```lean
    have hLoadB := loadWord hInputBBuf.1
    -- … normalize the other load hypotheses
    change Mem.loadInt initState.dmem initState.regs.rsi.toBitVec 8 = _ at hLoadB
```

**Take a step and use the machine fact.** After the entry label, the next instruction is `movq (%rsi), %rax`. We apply `stepThen`, a helper that uses Kraken’s step rule and leaves us to prove the rest of the execution. The `simp` call unfolds the instruction and load rules. With `hLoadB`, Lean reduces the load to `b`. The remaining goal starts at the next instruction, with `b` in `%rax`.

```lean
    apply stepThen hCode.cons.2
    simp [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
      AddrExpr.interp, ConstExpr.interp, BitVec.toAddressSize, Reg64s.get64, Width.bits,
      BitVec.take, BitVec.signed, Effects.All, MachineData.load,
      Effects.All_require_read_access, Width.bytes, hLoadB]
```

**Match the final state to the specification.** We use the same approach for `xorq` and `retq`. The instruction rules give `b ^^^ a` in `%rax`, but `xorSpec a b` gives `a ^^^ b`. We supply `BitVec.xor_comm` to `simp` to close that equality. The proof also checks the new program counter, the stack pointer, and the parts of the state that must stay unchanged.

The confinement proof uses `verify_correct` again. We show that restricting memory preserves the byte premises for both inputs and the return address. We do not repeat the instruction steps.

Both proofs concern the instructions in the quotation. Neither checks that a linked executable contains them. The [pipeline viewer](https://codygunton.github.io/unlisted/sphincs-pipeline/) shows where leanSPHINCS checks the linked file separately.

### Our compliance statement

The main theorem, `VerifyCorrect`, is about Linux x86-64 and AArch64 code in Kraken’s model. It
assumes that the verifier and its five callees are in the modeled program. The caller supplies a
mapped stack, a return address, and the key, message, and signature at the declared addresses. The
model also requires the constant tables and, on x86-64, the global offset table slots for `memcpy`
and `memset`. On AArch64 the return address must lie outside the code that the call runs.

Under those premises, every modeled execution reaches the return address. The result matches
`Sphincs.verifyWithKeccak` on the input bytes. The final state preserves memory outside the stack
frame and the registers named in the theorem. Separate theorems cover the bindings wrappers,
including the checked wrapper’s error return without changing memory. See the
[x86-64 statement](https://github.com/leanEthereum/leanVM/blob/f41369fe80181107bb76306d76f0ed43abc364c1/formal/lean_sig_asm/SphincsAsm/Statement/X64.lean)
and the
[AArch64 statement](https://github.com/leanEthereum/leanVM/blob/f41369fe80181107bb76306d76f0ed43abc364c1/formal/lean_sig_asm/SphincsAsm/Statement/Arm.lean).

This is a verifier correctness result. Strong unforgeability is a separate result in the
random-permutation model. Neither result proves the security of a deployed binding on its own.

## Our trusted code base (TCB)

The trusted computing base (TCB) is what must be correct for us to rely on a binding’s result. For
the assembly proof, this includes the Lean kernel, the specification, Kraken’s instruction
semantics, and the parser that turns assembly text into the instructions in the theorem. We check
the parser by printing the parsed programs back to assembly and comparing the assembled objects.
That comparison is a check, not a theorem.

After linking, the executable ELF checker compares decoded instructions, addresses, and constant
data with what the proof expects. It also checks that a call to the selected wrapper exists. It does
not prove that a binding reaches that call, or that the Linux loader maps the file as modeled.
Binding tests exercise actual wrapper calls. The
[TCB reference](https://github.com/leanEthereum/leanVM/blob/f41369fe80181107bb76306d76f0ed43abc364c1/formal/lean_sig_asm/TCB.md)
lists the checks and shows where each runs.

We do not need to prove the entire linked binary. We need a byte-level machine model and a proof
that the linked bytes execute as Kraken predicts. That proof would cover the functions we already
verify. ELF loading and the caller would remain separate obligations.

# Conclusion

Other known limitations

- macOS, Windows, and other architectures do not use the proved Linux assembly.
- The AArch64 instruction comparisons use Unicorn, an emulator, rather than an AArch64 processor.
- The proof gives no timing bound and says nothing about timing leaks. The memory guarantee concerns
  the state at return, not intermediate writes.
- The AArch64 library for Java and .NET can contain linker rewrites that the proof does not cover.
  An integrator who links an application must also check its own artifact.
