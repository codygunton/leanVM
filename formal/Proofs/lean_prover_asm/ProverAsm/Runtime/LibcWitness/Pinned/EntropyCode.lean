module

public import Kraken.X64.Parser
public meta import Kraken.X64.Parser

/-!
# The witness's functions for the random keys

- `getrandom` and `read` return the count asked and write no byte. So the random words are the bytes that the buffer had.
- `__errno_location` returns the address of the bump word, 4 bytes of the runtime's memory. No function here writes them.
- `open64` returns the descriptor `3` for a path whose byte `12` is zero (`/dev/urandom` ends there). For each other path it
  goes to `abort`: the topology's setup opens a path only after it has seen that the first 16 bytes are not zero.

They are a witness's, and not a model of the C library or of the kernel.
-/

namespace ProverAsm.Runtime.LibcWitness

open Kraken.X64.Parser

@[expose] public section

/-- `getrandom(buf, len, flags)`. -/
def getrandomCode : List Directive := ⸨prog|
getrandom:
  movq %rsi, %rax
  retq ⸩

/-- `read(fd, buf, len)`. -/
def readCode : List Directive := ⸨prog|
read:
  movq %rdx, %rax
  retq ⸩

def errnoCode : List Directive := ⸨prog|
__errno_location:
  movl $0x10000000, %eax
  retq ⸩

def op0 : List Directive := ⸨prog|
open64:
  cmpb $0, 12(%rdi)
  jne .Lcw_open_stop ⸩

def op1 : List Directive := ⸨prog|
  movl $3, %eax
  retq ⸩

def op2 : List Directive := ⸨prog|
.Lcw_open_stop:
  jmp abort ⸩

/-- `open64(path, flags, mode)`. -/
def openCode : List Directive := op0 ++ (op1 ++ op2)

/-- The four functions. -/
def entropyCode : List Directive := getrandomCode ++ (readCode ++ (errnoCode ++ openCode))

end

end ProverAsm.Runtime.LibcWitness
