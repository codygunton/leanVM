module

public import Kraken.X64.Parser
public meta import Kraken.X64.Parser

/-!
# The thread functions of the witness's C library

Small routines at the labels of the C library's functions that the setup of the thread pool calls when it starts threads. **`pthread_create`
refuses**: it returns the error number `11` and makes no thread. The attributes hold one word, the stack size asked for. In `refusingCode` already
`pthread_attr_init` refuses.
-/

namespace ProverAsm.Runtime.LibcWitness.Threads

open Kraken.X64.Parser

@[expose] public section

/-- The attributes ask for 2 MiB. -/
def attrInitCode : List Directive := ⸨prog|
pthread_attr_init:
  movq $2097152, (%rdi)
  xorl %eax, %eax
  retq ⸩

def attrStackCode : List Directive := ⸨prog|
pthread_attr_setstacksize:
  movq %rsi, (%rdi)
  xorl %eax, %eax
  retq ⸩

def attrDestroyCode : List Directive := ⸨prog|
pthread_attr_destroy:
  xorl %eax, %eax
  retq ⸩

def detachCode : List Directive := ⸨prog|
pthread_detach:
  xorl %eax, %eax
  retq ⸩

/-- Pages of 4096 bytes, for each question. -/
def sysconfCode : List Directive := ⸨prog|
sysconf:
  movl $4096, %eax
  retq ⸩

/-- No symbol is found. -/
def dlsymCode : List Directive := ⸨prog|
dlsym:
  xorl %eax, %eax
  retq ⸩

def minStackCode : List Directive := ⸨prog|
__pthread_get_minstack:
  movl $16384, %eax
  retq ⸩

/-- `EAGAIN`: no thread is made. -/
def createCode : List Directive := ⸨prog|
pthread_create:
  movl $11, %eax
  retq ⸩

/-- The eight functions. -/
def threadsCode : List Directive := (attrInitCode ++ attrStackCode) ++ ((attrDestroyCode ++ detachCode) ++
  ((sysconfCode ++ dlsymCode) ++ (minStackCode ++ createCode)))

/-- `ENOMEM`: no attributes are initialized. -/
def attrRefuseCode : List Directive := ⸨prog|
pthread_attr_init:
  movl $12, %eax
  retq ⸩

/-- **The eight functions of a library that refuses a thread's attributes.** The setup of the pool then stops at an assertion of std, before it
asks for a thread. -/
def refusingCode : List Directive := (attrRefuseCode ++ attrStackCode) ++ ((attrDestroyCode ++ detachCode) ++
  ((sysconfCode ++ dlsymCode) ++ (minStackCode ++ createCode)))

end

end ProverAsm.Runtime.LibcWitness.Threads
