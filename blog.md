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
pub unsafe extern "C" fn square_plus_one(input: *const u8, output: *mut u8) {
    // SAFETY: The caller supplies readable input and writable output. Neither load nor store needs alignment.
    unsafe {
        let x = u64::from_le(input.cast::<u64>().read_unaligned());
        let result = x.wrapping_mul(x).wrapping_add(1);
        output.cast::<u64>().write_unaligned(result.to_le());
    }
}
```

It receives two pointers. It reads an eight-byte, little-endian word from `input` and writes the result to `output` in the same format. The caller must supply eight initialized bytes to read and eight writable bytes for the result. Note that the buffers can overlap and need not be aligned. We use pointers to show how the proof connects bytes in the caller’s memory to the specification’s input and result.

The Lean specification is just about the content of the program: it takes a 64-bit word and computes its square plus one, modulo `2^64`:

```lean
def squareSpec (x : BitVec 64) : BitVec 64 := x * x + 1
```

By
[design](https://github.com/AeneasVerif/kraken/blob/e5edac08b92335b6a437a11a3d71f7982ae73602/README.md#design),
Kraken works on assembly directives, not ELF bytes so that a proof can apply to more than one link
layout. We compile the function for x86-64 Linux to an object file and emit assembly:

```sh
mkdir -p build
rustc +1.99.1 --target x86_64-unknown-linux-gnu --crate-type lib -O \
  --emit=asm=build/square.s,obj=build/square.o square.rs
```

Here is the function in `build/square.s`:

```asm
square_plus_one:
	.cfi_startproc
	movq	(%rdi), %rax
	imulq	%rax, %rax
	incq	%rax
	movq	%rax, (%rsi)
	retq
.Lfunc_end0:
```

Kraken represents the function as an x86-64 `Program`, an alias for `List (Kraken.Directive Instr ConstExpr)`, a linked list of "directives", each being a label, an instruction, raw bytes, or a data word. In this example, the list contains the `square_plus_one` entry label and five instructions. We extract the label and the function from the assembly file. We omit `.cfi_startproc` because it supplies information for stack unwinding, which this proof does not model.

Copy the label and instructions into Kraken’s `⸨prog| … ⸩` notation. Lean calls Kraken’s parser when it reads the definition. The result is a `Program`, named `Square.code`.

```lean
import Kraken.X64.Parser

open Kraken.X64.Parser

namespace Square

def entryLabel : Label := "square_plus_one"

def code : Program := ⸨prog|
square_plus_one:
  movq (%rdi), %rax
  imulq %rax, %rax
  incq %rax
  movq %rax, (%rsi)
  retq
⸩

end Square
```

To state the premises of the theorem, we need to say where our function runs and what the caller supplies. Kraken’s `Host` abstraction gives the program layout. The leanVM predicate `Placed Square.code k` puts our function at position `k` in the host’s list and connects its entry label to that position. This lets the theorem apply without fixing a machine address. 

The claim of the theorem has the form `Eventually step post start`, a Kraken predicate says that every execution from state `start` under transition rule `step` reaches a state that satisfies `post`. The post-condition is as follows.

```lean
def ReturnCorrect (x : BitVec 64) (initState : MachineData) (retAddr : Int64)
    (finalState : MachineState) : Prop :=
  finalState.pc = retAddr ∧
  rspOf finalState.data = rspOf initState + 8#64 ∧
  BytesAt finalState.data.dmem (reg initState .rsi) (wordBytes (squareSpec x)) ∧
  SameOutside initState.dmem finalState.data.dmem (InRange (reg initState .rsi) 8) ∧
  Saved initState finalState.data ∧
  finalState.data.zmms = initState.zmms ∧
  finalState.data.df = initState.df
```

Here is the statement of `verify_correct`. Kraken’s `step1` describes one execution step in the ISA specified (for us, x86-64 or AArch64). `Eventually (step1 Host.exe)` says that every execution from the given entry state reaches a state that meets `ReturnCorrect`. This condition gives the return address, restored stack pointer, result in the output buffer, and state that the call preserves.

```lean
theorem verify_correct [Host] {k : Nat} (hCode : Placed code k)
    (x : BitVec 64) (initState : MachineData) (retAddr : Int64)
    (hStack : StackOk initState 0)
    (hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes retAddr.toBitVec))
    (hInput : BytesAt initState.dmem (reg initState .rdi) (wordBytes x))
    (hOutput : WritableBuf initState.dmem (reg initState .rsi) (rspOf initState)) :
    Eventually (step1 Host.exe) (ReturnCorrect x initState retAddr)
      ⟨initState, label entryLabel⟩
```

`BytesAt` connects the input pointer to the eight bytes of `x`. `WritableBuf` requires the output bytes to be mapped and not to wrap around or overlap the return slot. It does not require particular initial output bytes.

The proof follows the instructions: the first `movq` loads `x`, `imulq` squares it, and `incq` adds one. The second `movq` stores the result. `SameOutside` says that all data memory outside the output buffer stays unchanged.

That last condition does not tell us which bytes the function reads. For that, `verify_confined` starts with a model in which only the input, output, and return address are mapped as data memory. The theorem proves that the function still returns with the same guarantees.

```lean
theorem verify_confined [Host] {k : Nat} (hCode : Placed code k)
    (x : BitVec 64) (initState : MachineData) (retAddr : Int64)
    (hStack : StackOk initState 0)
    (hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes retAddr.toBitVec))
    (hInput : BytesAt initState.dmem (reg initState .rdi) (wordBytes x))
    (hOutput : WritableBuf initState.dmem (reg initState .rsi) (rspOf initState)) :
    let allowedRegions := [(rspOf initState, 8), (reg initState .rdi, 8), (reg initState .rsi, 8)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 Host.exe) (ReturnCorrect x confinedState retAddr)
      ⟨confinedState, label entryLabel⟩
```


Assuming the trusted code base, a reader could be convinced of the correctness of our rust program relative to the spec by simply understanding the two `verify_*` theorems. As for the compliance proof, Kraken supplies the instruction rules, but it does not take `verify_correct` and produce a proof on its own.

**Show what the load returns.** The premise `hInput` says what the caller put in memory: the eight little-endian bytes of `x` at the address in `%rdi`. We apply `loadWord` to prove what the machine gets back: a 64-bit load from that address succeeds and returns `x`. The instruction proof uses this result to show what ends up in `%rax`.

```lean
  have hLoad := loadWord hInput
```

**Use the load fact to prove the first instruction.** We know what the memory read returns. Now we need to show what `movq (%rdi), %rax` does with that value. The proof uses `h`, the fact that the function’s directives occur in the host program. `h.cons.2` gives the same placement fact for the list after the entry label, starting at `movq`. With that fact, `stepThen` lets us prove the execution one instruction at a time.

The comments below show the two goals in shortened form. After `apply`, Lean asks us to reason about the effects of `movq`. After `simp`, those effects reduce to a register update and a move to the next instruction. In both goals, `Effects.All (Eventually …)` means that every outcome of this step must still lead to the required return state.

```lean
  apply stepThen h.cons.2
  -- Goal: interpret the load instruction and prove the rest of the execution.
  -- ⊢ Effects.All (Eventually …)
  --     (Directive.interp (⸨dir| movq (%rdi), %rax ⸩) initState …)

  simp [hLoad] -- Other simp arguments omitted.
  -- Goal: continue at the next instruction with x in %rax.
  -- ⊢ Effects.All (Eventually …)
  --     (initState.set (↑(⸨reg| %rax ⸩)) x …
  --       fun m' => Effects.done { data := m', pc := Host.addrOf (k + 1 + 1) })
```

**Match the arithmetic and store to the specification.** We do the same for `imulq` and `incq`. After `imulq`, `%rax` holds `x * x`. After `incq`, it holds `x * x + 1`. Kraken’s store rule requires all eight destination bytes to be present in the memory model before the store. From `hOutput` we derive `hOld`, which says that a lookup of the old bytes succeeds. We use `storeWord` to describe the expected update: the bytes of `squareSpec x` go to the output address, and all other bytes stay unchanged. To show that the final `movq` actually does this, we apply Kraken’s store rule with `%rax` holding `squareSpec x`. The resulting memory update matches the one that `storeWord` describes.

```lean
  -- … derive hOld from hOutput
  -- Describe the expected memory update for the final postcondition.
  have hStore := storeWord initState.dmem (reg initState .rsi) (squareSpec x)

  -- … set up execution and step through the load, multiply, and increment

  -- Apply the rule for movq %rax, (%rsi). Use hOld to resolve the store's check.
  apply stepThen h.cons.2.cons.2.cons.2.cons.2
  simp [...hOld] -- Other simp arguments omitted.
```

**Show that the function still returns.** The premise `hOutput` requires the output buffer to be separate from the eight return-address bytes at the entry `%rsp`. The caller must meet this condition at run time. It is not a property of linking. The output buffer can be on the caller’s stack, as long as it does not overlap this return slot. Under that premise, the proof shows that the store leaves those bytes unchanged, so `retq` still reads `retAddr`.

The confinement proof uses `verify_correct` again. We show that restricting data memory keeps the input and return-address bytes and leaves the output mapped. We do not repeat the instruction steps.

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
