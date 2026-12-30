import ProverAsm.Wave0.Cert.Parts

/-! # The slots, checked by the kernel -/

namespace Wave0.Cert

noncomputable section

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host


/-- The slots of `proverLoaderSyms`, then that of `__tls_get_addr`. -/
def loaderSlots : List (Label × Nat) := [
  ("malloc", 0x1a5e60), ("calloc", 0x1a5f88), ("realloc", 0x1a5fd0), ("posix_memalign", 0x1a5e28),
   ("free", 0x1a5ea0), ("memcpy", 0x1a5ff0), ("memmove", 0x1a5f50), ("memset", 0x1a5e08), ("bcmp", 0x1a5f20),
   ("syscall", 0x1a5ee8), ("log10", 0x1a5df0), ("__cxa_thread_atexit_impl", 0x1a5ec0),
   ("__errno_location", 0x1a5f70), ("close", 0x1a5e30), ("dlsym", 0x1a5fc8), ("getpid", 0x1a5e78),
   ("getrandom", 0x1a5ef8), ("pthread_attr_destroy", 0x1a5e80), ("pthread_attr_init", 0x1a5fa8),
   ("pthread_attr_setstacksize", 0x1a5f40), ("pthread_create", 0x1a5e98), ("pthread_detach", 0x1a5f38),
   ("pthread_setspecific", 0x1a5e48), ("read", 0x1a5e58), ("sched_getaffinity", 0x1a5f30), ("sysconf", 0x1a5e70),
   ("write", 0x1a5fe0), ("open64", 0x1a5f10), ("lseek64", 0x1a5fb0), ("fstat64", 0x1a5f18), ("stat64", 0x1a5eb8),
   ("statx", 0x1a5fe8), ("getenv", 0x1a5f58), ("strlen", 0x1a5ea8), ("pthread_self", 0x1a5f08),
   ("pthread_setname_np", 0x1a5e20), ("pthread_key_create", 0x1a5ee0), ("pthread_key_delete", 0x1a5f78),
   ("abort", 0x1a5e40), ("_Unwind_Resume", 0x1a5dd8), ("__tls_get_addr", 0x1a5db8)]

#kernel_true slots_ok : loaderSlots.all fun p => loaderOk elf0 dy0K (labelKey p.1) p.2
#kernel_true slots_in : loaderSlots.all fun p =>
  Nat.ble 0x19d760 p.2 && Nat.ble (p.2 + 8) 0x1a6000 && Nat.beq (p.2 % 8) 0
#kernel_eq slots_names : loaderSlots.map (·.1) = proverLoaderSyms ++ ["__tls_get_addr"]

/-- Each address is at least 8 from each later one. -/
def apart8 : List Nat → Bool
  | [] => true
  | a :: as => (as.all fun b => Nat.ble (a + 8) b || Nat.ble (b + 8) a) && apart8 as

#kernel_true slots_apart8 : apart8 (loaderSlots.map (·.2))


end

end Wave0.Cert
