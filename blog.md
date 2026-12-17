This is just a draft. Eventually I'll move this either to its own deployed web page or to some forum
like ethmagicians

I think it's ideal for me to just start writing rather than think too much or have the computer
start.

---

# Introduction

The Ethereum Foundation’s Research Engineering team has recently established ongoing formal
verification of the [leanSPHINCS](https://github.com/leanEthereum/leanVM/pull/946) and
[leanXMSS](https://github.com/leanEthereum/leanVM/pull/990) verifiers exposed by leanVM’s for
execution (x86-64 and AArch64 on Linux) in following languages: Python, JavaScript (Node.js), Java, .NET languages, Go, Zig, and Nim. This post precisely describes
the assurances that are provided. The proofs are at the assembly level via the tool
[Kraken](https://github.com/kevaundray/kraken/tree/6930e39c710ac5e5307612e985f97520858023ab), a
joint project of the Lean FRO, Google, and Inria. 

We first give an overview of the achievements and limitations of our work. We then demonstrate how to apply Kraken in an example. Finally, we close by showing the key correctness theorem and provide additional links for the interested reader to follow.

Our verification effort used Lean4 and tooling build around that language, and for the rest of our post we will assume that context.

# Achievements and limitations
We will publish and maintain a more detailed website describing precisely the coverage of our verification effort, its gaps, and the steps we take to provide additional assurances around those gaps.

## The ISA model
Verification at the assembly level requires a correct description of the target host platform in Lean4. Given this, the task breaks down into proving the effects of sequences of instructions on machine state, and connecting those proven states to the specification of the program (in our case, Lean4 specifications of the two signature schemes).

The idea situation for us would be if Intel and ARM maintained canonical specifications of their ISAs in Lean4. Unfortunately, this is not the case; Intel documents x86-64 instruction encodings and behavior in its [Software Developer’s Manual](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html) and publishes a [machine-readable preview](https://intel.github.io/SDM/instruction/ADD.html); Arm describes AArch64 in its [Architecture Reference Manual](https://developer.arm.com/documentation/ddi0487/latest/) and specifies instruction behavior in [Architecture Specification Language](https://developer.arm.com/Architectures/Architecture%20Specification%20Language), and there is no canonical Lean4 implementation. This is a key factor motivating our choice of the Kraken framework -- we have a high degree of confidence in Kraken's ISA models, and we expect them to be maintained and to become hardened in time.

## Linker trust
Rather than prove a statement for every binding, we make the pragmatic choice of proving a statement about the verification function and then reinforcing with additional testing that the function's assembly doesn't change upon linking. Note that a user of the bindings will do additional linking anyway, so similar validation would should be done downstream of the bindings anyway.

To preserve the proved instructions, we disable linker relaxation where the linker supports `--no-relax`. Relaxation can change the instructions without changing the result. For example, on AArch64 the linker can replace an `adrp` and `add` pair with `nop` and `adr`. Our proof covers the original sequence, not the replacement.

## Linux-only

The assembly proofs cover the x86-64 and AArch64 Linux builds. This is not a limit of Kraken’s instruction models: Apple Silicon also uses AArch64. But a shared instruction set is not enough. For example, macOS reserves register `x18`, which our Linux AArch64 verifier writes to.

To extend this guarantee, we would need to prove the code that the compiler emits for each target. We would need to model any instructions that Kraken does not yet cover. The proof’s assumptions about the calling convention, stack, input buffers, and return address must fit the target. We would also need to check the linked instructions, data, and call targets, including how the loader resolves their addresses. Our checker reads ELF, not the Mach-O files that macOS uses or the PE files that Windows uses. On macOS and Windows, the bindings currently use the Rust verifier without this assembly-level guarantee.

## Our assumptions

The trusted computing base (TCB) in a formal verification effort consists of the set of programs whose correctness is not verified, but which must be correct for us to know that the program will always (ignoring cosmic rays and suchlike...) execute as intended. Beyond the TCB, there is a broader set of assumptions to consider that relate to the execution environment, some of which are out of our control entirely, and some of which have to do with how the program executes. We given an exhaustive list:

1. **Specifications and theorem statements.** The Lean specifications must describe the intended algorithms, byte encodings, and wrapper error codes. The theorem statements and their definitions must express the guarantees we intend to make.
2. **Proof checking.** The Lean kernel must check the proofs correctly. The proofs rely on three standard Lean axioms: `propext`, `Classical.choice`, and `Quot.sound`. The Lean compiler and runtime must also execute our compiled checkers correctly.
3. **Instruction semantics.** Kraken must model the effects of the instructions these calls execute on the target CPU. The CPU must support those instructions and run them in the expected mode.
4. **Assembly ingestion.** The ingestion code and Kraken parser must translate the pinned assembly faithfully. The round-trip check relies on Kraken’s printer, the assembler, and the comparison script. We prove the compiler’s output, so the theorem does not assume that `rustc` preserves the Rust source’s behavior.
5. **Linked code and data.** The assembler, `llvm-objcopy`, and linker must produce the proved verifier, callees, and selected wrappers, with the expected call targets and constant tables. We check the final binary. We rely on the ELF parser, instruction decoder, and comparison logic to catch differences. The layout theorem applies to a model built from the checked layout and the proved instructions. It does not connect raw ELF bytes to CPU execution.
6. **Artifact selection.** The build and packaging steps must ship the library that passed the checks, and the binding must load that library. A downstream link can change the instructions, so a new binary needs its own check. The Java and .NET AArch64 release allows a specific linker rewrite that the proofs do not cover.
7. **Loading and permissions.** Linux and its loader must apply the expected load offset, map the code and constant tables, and enforce the declared permissions. Relocations must not alter the proved instructions or tables. On x86-64, the indirect call slots must contain the right function addresses and remain read-only after loading. The call slots and constant tables must lie outside the stack region.
8. **Binding and native callers.** The language binding and the native code outside the proved wrappers must call the intended wrapper, pass the intended inputs, and interpret its result correctly. Tests exercise these paths. Finding a call in the binary does not prove that the binding takes it.
9. **Input buffers.** On the path that runs the verifier, the caller must supply readable buffers of the required lengths. The buffers must not wrap around the address space or overlap the verifier’s stack region. Their contents must remain stable during the call. The checked wrappers reject null pointers and wrong lengths, but do not check that a non-null pointer can be read.
10. **Stack and return.** The caller must follow the platform’s calling convention and provide enough readable and writable stack space, with the required alignment. On x86-64 the stack must hold a valid return address that the CPU can use. On AArch64 `X30` must point to a valid return location outside the code the call runs. AArch64 callers must not rely on `X18` surviving the call.
11. **Isolation during the call.** Other threads, signal handlers, and the OS must not interfere with the live stack, inputs, code, tables, or call targets. On x86-64, a signal handler must preserve the System V red zone below the stack pointer. On AArch64, the proof does not establish that live stack data stays above the current stack pointer. Linux can place a signal frame below that pointer.
12. **Hardware and OS behavior outside the model.** The code and data accesses must succeed on the CPU under the actual memory permissions. The execution environment must allow the call to finish without an unmodeled fault or interruption that changes its behavior. For example, the AArch64 code has no landing pads for a platform that enforces Branch Target Identification on indirect calls.

The trusted computing base (TCB) is what must be correct for us to rely on a binding’s result. For
the assembly proof, this includes the Lean kernel, the specification, Kraken’s instruction
semantics, and the parser that turns assembly text into the instructions in the theorem. We check
the parser by printing the parsed programs back to assembly and comparing the assembled objects.
That comparison is a check, not a theorem.

After linking, the executable ELF checker compares decoded instructions, addresses, and constant
data with what the proof expects. It also checks that a call to the selected wrapper exists. It does
not prove that a binding reaches that call, or that the Linux loader maps the file as modeled.
Binding tests exercise actual wrapper calls. The
[TCB reference for `bindings-v0.24.0`](https://github.com/leanEthereum/leanVM/blob/8b49ee6b722003675d0eaeeb6ff005c05075c0e9/formal/lean_sig_asm/TCB.md)
lists the checks and shows where each runs.

We do not need to prove the entire linked binary. We need a byte-level machine model and a proof
that the linked bytes execute as Kraken predicts. That proof would cover the functions we already
verify. ELF loading and the caller would remain separate obligations.

# A simple example of Kraken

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
[design](https://github.com/kevaundray/kraken/blob/6930e39c710ac5e5307612e985f97520858023ab/README.md#design),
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

## Indications of the proof

Assuming the trusted code base, a reader could be convinced of the correctness of our rust program relative to the spec by simply understanding the two `verify_*` theorems. As for the compliance proof, Kraken supplies the instruction rules, but it does not take `verify_correct` and produce a proof on its own.

**Show what the load returns.** The premise `hInput` says what the caller put in memory: the eight little-endian bytes of `x` at the address in `%rdi`. We apply `loadWord` to prove what the machine gets back: a 64-bit load from that address succeeds and returns `x`. The instruction proof uses this result to show what ends up in `%rax`.

```lean
  have hLoad := loadWord hInput
```

**Use the load fact to prove the first instruction.** We know that reading from the address in `%rdi` returns `x`. The proof uses a fact `h.cons.2` to establish that `movq` is the next instruction in `Host.prog`. Applying `stepThen` advances to the goal so that we are asked to prove that the rest of the function meets the specification after this instruction. The `simp` arguments unfold the instruction rules and use `hLoad` to resolve the memory read. The resulting goal starts at the second instruction `imulq`, with `x` in `%rax`.

```lean
  apply stepThen h.cons.2
  -- Goal: interpret the load instruction and prove the rest of the execution.
  -- ⊢ Effects.All (Eventually …)
  --     (Directive.interp (⸨dir| movq (%rdi), %rax ⸩) initState …)

  simp [...hLoad] -- Other simp arguments omitted.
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

# Mapping the example onto our code

We focus on the leanSPHINCS verifier in x86-64 here. The ARM verifer has similar correctness and confinement statements, as do the leanXMSS verifiers in both architecures.

Here is the core leanSPHINCS x86-64 theorem [`verify_correct`](https://github.com/leanEthereum/leanVM/blob/8b49ee6b722003675d0eaeeb6ff005c05075c0e9/formal/lean_sig_asm/NativeRustcX64/Sphincs.lean#L146) statement.

```lean
theorem verify_correct
    -- 1. Loaded program: a Kraken `Host` containing `sphincs_verify` and its eight callees.
    [Host]
    {kVerify : Nat} (hVerify : Placed Sphincs.SphincsVerify.code kVerify)
    {kMemcpy : Nat} (hMemcpy : Placed Common.Memcpy.code kMemcpy)
    {kMemset : Nat} (hMemset : Placed Common.Memset.code kMemset)
    {kKeccakF : Nat} (hKeccakF : Placed Common.KeccakF.code kKeccakF)
    {kUpdate : Nat} (hUpdate : Placed Common.Update.code kUpdate)
    {kFinalize : Nat} (hFinalize : Placed Common.Finalize.code kFinalize)
    {kHash : Nat} (hHash : Placed Common.Hash.code kHash)
    {kWots : Nat} (hWots : Placed Sphincs.WotsLeaf.code kWots)
    {kTree : Nat} (hTree : Placed Sphincs.TreeFold.code kTree)
    -- 2. Canonical byte inputs (40 B pk, 40 B msg, 6772 B sig).
    (pkBytes : Vector UInt8 pkSize)
    (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize)
    -- 3. Initial CPU state, explicit return address at entry RSP, and ABI stack
    --    (`sphincsStackSize` bytes below RSP plus `retAddrSize`-byte return address at RSP).
    (initState : MachineData)
    (retAddr : Int64)
    (hStackOk : StackOk initState sphincsStackSize)
    (hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    -- 4. Read-only program data (.rodata) and caller input buffers (rdi, rsi, rdx),
    --    each present in memory, non-wrapping, and disjoint from the entry stack span.
    (hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes
      initState (sphincsStackSize + retAddrSize))
    (hPkBuf : ReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList
      initState (sphincsStackSize + retAddrSize))
    (hMsgBuf : ReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList
      initState (sphincsStackSize + retAddrSize))
    (hSigBuf : ReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList
      initState (sphincsStackSize + retAddrSize))
    -- 5. Loader-populated GOT slots for memcpy and memset, pairwise disjoint and apart from the stack.
    (hGotSlots : GotSlotsOk initState sphincsStackSize ["memcpy", "memset"]) :
    -- Statement: starting at `sphincs_verify`'s entry in `initState`, every execution under
    -- `Host.exe` terminates in finitely many steps (`Eventually (step1 Host.exe)`) at a
    -- `finalState` satisfying:
    Eventually (step1 Host.exe)
      (fun finalState ↦
        -- A. Control-flow return and ABI stack cleanup:
        --    PC reaches `retAddr` and `ret` pops the 8-byte return address from RSP.
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf initState + 8#64 ∧
        -- B. Functional correctness (return value in RAX):
        --    RAX is 1 iff the mathematical leanSPHINCS verifier accepts the raw bytes.
        reg finalState.data .rax = (if _root_.Sphincs.verifyWithKeccak ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩
          then 1 else 0) ∧
        -- C. Memory framing (write confinement):
        --    Every byte outside the `sphincsStackSize` bytes strictly below entry RSP is unchanged
        --    (including the return address at RSP, input buffers, .rodata, and GOT slots).
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottomAddr initState sphincsStackSize) sphincsStackSize) ∧
        -- D. Callee-saved ABI preservation and unmodeled register preservation:
        --    System V callee-saved registers (rbx, rbp, r12..r15), vector registers (zmms),
        --    and direction flag (df) are unchanged, and no mapped data-memory byte becomes unmapped.
        CalleeSavedAndMemKept initState finalState.data ∧
        finalState.data.zmms = initState.zmms ∧
        finalState.data.df = initState.df)
      -- Entry machine state: registers and data memory `initState`, PC at `sphincs_verify`.
      ⟨initState, label NativeRustcX64.Sphincs.SphincsVerify.entryLabel⟩
```

Unlike the square example, `verify_correct` has `Placed` premises for the functions that the verifier calls. Its `hPkBuf`, `hMsgBuf`, and `hSigBuf` premises connect the input bytes to registers that hold their addresses. `hGotSlots` describes the global offset table (GOT) slots that hold the addresses of `memcpy` and `memset`. The result is a verdict in `%rax`, not a write to an output buffer.

There are a couple of refinements of this statement. The first is `verify_confined`, which proves the same result with only the listed data regions mapped. This shows that the verifier can run without access to any other data memory. Beyond that, we have the end statements for [leanSPHINCS](https://github.com/leanEthereum/leanVM/blob/8b49ee6b722003675d0eaeeb6ff005c05075c0e9/formal/lean_sig_asm/SphincsAsm/Statement/X64.lean) and [leanXMSS](https://github.com/leanEthereum/leanVM/blob/8b49ee6b722003675d0eaeeb6ff005c05075c0e9/formal/lean_sig_asm/XmssAsm/Statement/X64.lean). They state the verifier and wrapper guarantees in separate files that do not import the proofs.



# Conclusion
