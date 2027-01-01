import ProverX64V3Clmul.Runtime.Threads.BetweenRun
import ProverX64V3Clmul.Runtime.Threads.Pool.Store
import ProverX64V3Clmul.Runtime.Threads.Start.Witness

/-!
# A placed toy program for the thread model's examples

The first concrete `Host` of the thread model: the C library's entries that the model tells apart, each a label one
byte after the last, then the code of two threads, at `0x100000`, every instruction 4 bytes:

- thread 0: `call malloc`, `movq $0, (%rax)`, `call free`, then the stop place `stop0`;
- worker 1: `movq $0, (%rbx)`, then the stop place `stop1`.

The library's places (`exLib`) are the entries' labels and the two stop places, at which the example's library has no
call, so a thread there cannot step. Here: the addresses (`a_*`, `l_*`), `LibApart` and `StartApart`, the instructions
of the program (`instr_of`: none drains, streams or fences), and where the program's image lies (`image_lt`).
-/

namespace ProverAsm.Threads.Example

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

/-- The C library's entries that the thread model tells apart (`LibApart`, `StartApart glibcAlloc`). -/
def libNames : List String :=
  ["memcpy", "memmove", "memset", "bcmp", "__tls_get_addr@PLT", "syscall", "__cxa_thread_atexit_impl",
    "pthread_self", "pthread_setname_np", "pthread_setspecific", "pthread_key_delete", "pthread_key_create",
    "__errno_location", "free", "malloc", "calloc", "realloc", "posix_memalign"]

/-- `call l`, as Kraken's parser reads `call sym`. -/
def callTo (l : String) : Directive :=
  .instr (.regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction))))

/-- The two threads' code. -/
def code : List Directive :=
  [callTo "malloc", Pool.storeZero .rax 0, callTo "free", .label "stop0", .nops 1, Pool.storeZero .rbx 0,
    .label "stop1", .nops 1]

/-- The stop entries and the refused start's places (`AtStop`, `AbortStop`, `Spawn.StartRefused`), all at one
address after the code, at which no thread of the examples stands. -/
def stopLabels : List String :=
  stopEntries ++ [Spawn.keyFailLabel, Spawn.stderrFmtLabel]

/-- The program: each entry a label and one byte, then the code (from directive 36), then the stop labels (from
directive 44) and one byte. -/
def prog : List Directive :=
  (libNames.flatMap (fun l ↦ [.label l, .nops 1]) ++ code) ++ (stopLabels.map .label ++ [.nops 1])

theorem pre_length : (libNames.flatMap (fun l ↦ [.label l, .nops 1]) ++ code : List Directive).length = 44 := rfl

theorem prog_length : prog.length = 89 := rfl

/-- The layout: at `0x100000`, each instruction 4 bytes. -/
instance layout : Kraken.Layout prog where
  start := 0x100000
  instrSize _ := 4
  instrSize_pos _ := by decide
  alignSize _ := 0

theorem sum_take_le {α : Type} (l : List α) (f : α → Nat) (j : Nat) :
    ((l.take j).map f).sum ≤ (l.map f).sum := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih =>
    cases j with
    | zero => simp
    | succ j => simpa using ih j

theorem total : (((layout.apply prog).program).map (·.size)).sum = 37 := by decide +kernel

theorem sizeBefore_le (j : Nat) : (layout.apply prog).sizeBefore j ≤ 37 :=
  total ▸ sum_take_le _ _ j

/-- **The toy host.** -/
@[instance_reducible] def exHost : Host where
  prog := prog
  layout := layout
  addr_determines_offset j k h := by
    have ha := sizeBefore_le j
    have hb := sizeBefore_le k
    have h' := congrArg (fun x : Int64 ↦ x.toBitVec.toNat) h
    simp only [Kraken.Executable.addrOf, Int64.toBitVec_add, BitVec.toNat_add] at h'
    simp at h'
    omega

attribute [local instance] exHost

/-! ## Addresses -/

/-- An address of the example, from a number below `2 ^ 63`: addresses are compared as numbers, never as `Int64`
literals in the kernel. -/
def A (n : Nat) : Int64 := Int64.ofNat n

theorem A_inj {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (h : A a = A b) : a = b := by
  have h' := congrArg (fun x : Int64 ↦ x.toBitVec.toNat) h
  simp only [A] at h'
  simp at h'
  omega

theorem A_ne {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (h : a ≠ b) : A a ≠ A b := fun e ↦ h (A_inj ha hb e)

/-- Membership of an address among addresses, as numbers. -/
theorem mem_mapA {n : Nat} {l : List Nat} (hn : n < 2 ^ 63) (hl : ∀ m ∈ l, m < 2 ^ 63) :
    A n ∈ l.map A ↔ n ∈ l := by
  constructor
  · intro h
    obtain ⟨m, hm, e⟩ := List.mem_map.1 h
    exact A_inj hn (hl m hm) e.symm ▸ hm
  · exact List.mem_map_of_mem

theorem nodup_mapA {l : List Nat} (hl : ∀ m ∈ l, m < 2 ^ 63) (h : l.Nodup) : (l.map A).Nodup :=
  List.Nodup.map_on (fun a ha b hb e ↦ A_inj (hl a ha) (hl b hb) e) h

theorem exe_prog (i : Nat) : Host.exe.program[i]? = prog[i]?.map fun d ↦ { directive := d, size := layout.size i } :=
  Host.exe_getElem? i

theorem a36 : Host.addrOf 36 = A 0x100012 := by decide +kernel
theorem a37 : Host.addrOf 37 = A 0x100016 := by decide +kernel
theorem a38 : Host.addrOf 38 = A 0x10001a := by decide +kernel
theorem a39 : Host.addrOf 39 = A 0x10001e := by decide +kernel
theorem a41 : Host.addrOf 41 = A 0x10001f := by decide +kernel
theorem a42 : Host.addrOf 42 = A 0x100023 := by decide +kernel

theorem p36 : Host.prog[36]? = some (callTo "malloc") := rfl
theorem p37 : Host.prog[37]? = some (Pool.storeZero .rax 0) := rfl
theorem p38 : Host.prog[38]? = some (callTo "free") := rfl
theorem p41 : Host.prog[41]? = some (Pool.storeZero .rbx 0) := rfl

set_option hygiene false in
/-- A label's address, from its first directive. -/
local macro "lbl" i:num : tactic => `(tactic| (rw [label_eq_addrOf (k := $i) (by decide +kernel)]; decide +kernel))

theorem l_memcpy : Kraken.label! "memcpy" = A 0x100000 := by lbl 0
theorem l_memmove : Kraken.label! "memmove" = A 0x100001 := by lbl 2
theorem l_memset : Kraken.label! "memset" = A 0x100002 := by lbl 4
theorem l_bcmp : Kraken.label! "bcmp" = A 0x100003 := by lbl 6
theorem l_tls : Kraken.label! "__tls_get_addr@PLT" = A 0x100004 := by lbl 8
theorem l_syscall : Kraken.label! "syscall" = A 0x100005 := by lbl 10
theorem l_atexit : Kraken.label! "__cxa_thread_atexit_impl" = A 0x100006 := by lbl 12
theorem l_self : Kraken.label! "pthread_self" = A 0x100007 := by lbl 14
theorem l_setname : Kraken.label! "pthread_setname_np" = A 0x100008 := by lbl 16
theorem l_setspecific : Kraken.label! "pthread_setspecific" = A 0x100009 := by lbl 18
theorem l_keydelete : Kraken.label! "pthread_key_delete" = A 0x10000a := by lbl 20
theorem l_keycreate : Kraken.label! "pthread_key_create" = A 0x10000b := by lbl 22
theorem l_errno : Kraken.label! "__errno_location" = A 0x10000c := by lbl 24
theorem l_free : Kraken.label! "free" = A 0x10000d := by lbl 26
theorem l_malloc : Kraken.label! "malloc" = A 0x10000e := by lbl 28
theorem l_calloc : Kraken.label! "calloc" = A 0x10000f := by lbl 30
theorem l_realloc : Kraken.label! "realloc" = A 0x100010 := by lbl 32
theorem l_memalign : Kraken.label! "posix_memalign" = A 0x100011 := by lbl 34
theorem l_stop0 : Kraken.label! "stop0" = A 0x10001e := by lbl 39
theorem l_stop1 : Kraken.label! "stop1" = A 0x100023 := by lbl 42

/-- The labels' addresses, for `simp`. -/
theorem labels :
    Kraken.label! "memcpy" = A 0x100000 ∧ Kraken.label! "memmove" = A 0x100001 ∧ Kraken.label! "memset" = A 0x100002 ∧
    Kraken.label! "bcmp" = A 0x100003 ∧ Kraken.label! "__tls_get_addr@PLT" = A 0x100004 ∧
    Kraken.label! "syscall" = A 0x100005 ∧ Kraken.label! "__cxa_thread_atexit_impl" = A 0x100006 ∧
    Kraken.label! "pthread_self" = A 0x100007 ∧ Kraken.label! "pthread_setname_np" = A 0x100008 ∧
    Kraken.label! "pthread_setspecific" = A 0x100009 ∧ Kraken.label! "pthread_key_delete" = A 0x10000a ∧
    Kraken.label! "pthread_key_create" = A 0x10000b ∧ Kraken.label! "__errno_location" = A 0x10000c ∧
    Kraken.label! "free" = A 0x10000d ∧ Kraken.label! "malloc" = A 0x10000e ∧ Kraken.label! "calloc" = A 0x10000f ∧
    Kraken.label! "realloc" = A 0x100010 ∧ Kraken.label! "posix_memalign" = A 0x100011 :=
  ⟨l_memcpy, l_memmove, l_memset, l_bcmp, l_tls, l_syscall, l_atexit, l_self, l_setname, l_setspecific,
    l_keydelete, l_keycreate, l_errno, l_free, l_malloc, l_calloc, l_realloc, l_memalign⟩

/-- The numbers of the addresses below `2 ^ 63`. -/
theorem small {l : List Nat} (h : ∀ m ∈ l, m < 0x200000) : ∀ m ∈ l, m < 2 ^ 63 := fun m hm ↦
  Nat.lt_trans (h m hm) (by decide)

theorem libApart : LibApart := by
  unfold LibApart
  rw [l_memcpy, l_memmove, l_memset, l_bcmp, l_tls, l_syscall]
  refine ⟨nodup_mapA (l := [0x100000, 0x100003, 0x100002, 0x100004, 0x100005]) (small (by decide)) (by decide),
    fun h ↦ ?_⟩
  exact absurd ((mem_mapA (l := [0x100003, 0x100002, 0x100004, 0x100005]) (by decide) (small (by decide))).1 h)
    (by decide)

theorem startHeap_eq : startHeapAddrs glibcAlloc = [0x100006, 0x100007, 0x100008, 0x100009, 0x10000a, 0x10000b,
    0x10000c, 0x10000d, 0x10000e, 0x10000f, 0x100010, 0x100011].map A := by
  show [Kraken.label! "__cxa_thread_atexit_impl", Kraken.label! "pthread_self", Kraken.label! "pthread_setname_np",
    Kraken.label! "pthread_setspecific", Kraken.label! "pthread_key_delete", Kraken.label! "pthread_key_create",
    Kraken.label! "__errno_location", Kraken.label! "free", Kraken.label! "malloc", Kraken.label! "calloc",
    Kraken.label! "realloc", Kraken.label! "posix_memalign"] = _
  rw [l_atexit, l_self, l_setname, l_setspecific, l_keydelete, l_keycreate, l_errno, l_free, l_malloc, l_calloc,
    l_realloc, l_memalign]
  rfl

theorem startApart : StartApart glibcAlloc := by
  unfold StartApart
  rw [startHeap_eq, l_memcpy, l_memmove, l_memset, l_bcmp, l_tls, l_syscall]
  have key : ∀ n ∈ ([0x100006, 0x100007, 0x100008, 0x100009, 0x10000a, 0x10000b, 0x10000c, 0x10000d, 0x10000e,
      0x10000f, 0x100010, 0x100011] : List Nat), n ∉ ([0x100000, 0x100001, 0x100002, 0x100003, 0x100004, 0x100005] :
        List Nat) := by decide
  refine ⟨nodup_mapA (small (by decide)) (by decide), fun a ha h ↦ ?_⟩
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
  have hb : n < 2 ^ 63 := small (by decide) n hn
  exact absurd ((mem_mapA (l := [0x100000, 0x100001, 0x100002, 0x100003, 0x100004, 0x100005]) hb
    (small (by decide))).1 h) (key n hn)

/-- The C library's places: its entries and the two stop places. -/
def libNats : List Nat :=
  [0x100000, 0x100001, 0x100002, 0x100003, 0x100004, 0x100005, 0x100006, 0x100007, 0x100008, 0x100009, 0x10000a,
    0x10000b, 0x10000c, 0x10000d, 0x10000e, 0x10000f, 0x100010, 0x100011, 0x10001e, 0x100023]

/-- The C library's places, as addresses. -/
def libAddrs : List Int64 := libNats.map A

/-- `lib` of the example. -/
def exLib (pc : Int64) : Prop := pc ∈ libAddrs

/-- An address of the example is a place of the library exactly when its number is one. -/
theorem exLib_A {n : Nat} (hn : n < 0x200000) : exLib (A n) ↔ n ∈ libNats :=
  mem_mapA (Nat.lt_trans hn (by decide)) (small (by decide))

theorem lib_syscall : exLib (Kraken.label! "syscall") := by rw [l_syscall, exLib_A (by decide)]; decide

/-! ## The instructions -/

/-- **The program's instructions**: the two calls and the two stores, at directives 36, 37, 38 and 41. -/
theorem instr_at {k : Nat} {i : Instr} {sz : Nat} (h : Host.exe.program[k]? = some { directive := .instr i, size := sz }) :
    (k = 36 ∧ .instr i = callTo "malloc") ∨ (k = 37 ∧ .instr i = Pool.storeZero .rax 0) ∨
      (k = 38 ∧ .instr i = callTo "free") ∨ (k = 41 ∧ .instr i = Pool.storeZero .rbx 0) := by
  rw [exe_prog] at h
  obtain ⟨d, hd, he⟩ := Option.map_eq_some_iff.1 h
  cases he
  have hk : k < 44 := by
    by_contra hk
    unfold prog at hd
    rw [List.getElem?_append_right (by rw [pre_length]; omega)] at hd
    rcases List.mem_append.1 (List.mem_of_getElem? hd) with h | h
    · obtain ⟨l, -, h⟩ := List.mem_map.1 h
      cases h
    · simp only [List.mem_singleton] at h; cases h
  have : ∀ k < 44, ∀ d, prog[k]? = some d → ∀ i, d = .instr i →
      (k = 36 ∧ d = callTo "malloc") ∨ (k = 37 ∧ d = Pool.storeZero .rax 0) ∨ (k = 38 ∧ d = callTo "free") ∨
        (k = 41 ∧ d = Pool.storeZero .rbx 0) := by
    intro k hk d hd' i hi
    subst hi
    unfold prog at hd'
    rw [List.getElem?_append_left (by rw [pre_length]; exact hk)] at hd'
    revert hd'
    interval_cases k <;> simp [code, libNames, callTo, Pool.storeZero] <;> exact fun h ↦ h.symm
  exact this k hk _ hd i rfl

theorem not_flushAt (st : MachineState) : ¬ FlushAt Host.exe st := by
  rintro ⟨k, i, sz, hk, -, -, hP⟩
  rcases instr_at hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;>
    (simp only [callTo, Pool.storeZero] at e; cases e) <;>
    rcases hP with ⟨_, _, h⟩ | h <;> exact h

theorem ntAt_false (pc : Int64) : ntAt pc = false := by
  unfold ntAt
  rw [decide_eq_false_iff_not]
  rintro ⟨k, i, sz, hk, -, hn⟩
  rcases instr_at hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;>
    (simp only [callTo, Pool.storeZero] at e; cases e) <;> exact hn

theorem sfAt_false (pc : Int64) : sfAt pc = false := by
  unfold sfAt
  rw [decide_eq_false_iff_not]
  rintro ⟨k, i, sz, hk, -, hn⟩
  rcases instr_at hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;>
    (simp only [callTo, Pool.storeZero] at e; cases e) <;> exact hn

/-! ## The image -/

theorem image_bounds : ∀ k < 89, 0x100000 ≤ (Host.addrOf k).toBitVec.toNat ∧
    (Host.addrOf k).toBitVec.toNat + layout.size k ≤ 0x100025 := by decide +kernel

/-- **The program's image lies in `[0x100000, 0x100025)`.** -/
theorem image_lt {q : BitVec 64} (h : HostImage q) : 0x100000 ≤ q.toNat ∧ q.toNat < 0x100025 := by
  obtain ⟨k, x, hk, hq⟩ := h
  rw [exe_prog] at hk
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hk
  have hk' : k < 89 := by
    by_contra hk'
    rw [List.getElem?_eq_none (by rw [prog_length]; omega)] at hd
    cases hd
  obtain ⟨h1, h2⟩ := image_bounds k hk'
  unfold InRange at hq
  change (q - (Host.addrOf k).toBitVec).toNat < layout.size k at hq
  generalize (Host.addrOf k).toBitVec = a at h1 h2 hq
  constructor <;> bv_omega

/-! ## The stop places -/

theorem stop_idx : ∀ l ∈ stopLabels,
    (prog.findIdx? (· = .label l)).any (fun k ↦ decide (44 ≤ k ∧ k < 88)) = true := by decide +kernel

theorem stop_addr : ∀ k < 44, Host.addrOf (44 + k) = A 0x100024 := by decide +kernel

/-- **Every stop label is at `0x100024`.** -/
theorem label_stop {l : String} (h : l ∈ stopLabels) : Kraken.label! l = A 0x100024 := by
  have hi := stop_idx l h
  cases hk : prog.findIdx? (· = .label l) with
  | none => rw [hk] at hi; cases hi
  | some k =>
    rw [hk] at hi
    have hb : 44 ≤ k ∧ k < 88 := by simpa using hi
    rw [label_eq_addrOf hk, show k = 44 + (k - 44) by omega]
    exact stop_addr _ (by omega)

theorem abort_sub : ∀ l ∈ abortEntries, l ∈ stopLabels := by decide +kernel
theorem rawVec_mem : rawVecHandleErrorLabel ∈ stopLabels := by decide +kernel
theorem keyFail_mem : Spawn.keyFailLabel ∈ stopLabels := by decide +kernel
theorem stderr_mem : Spawn.stderrFmtLabel ∈ stopLabels := by decide +kernel

theorem abort_mem : "abort" ∈ stopLabels := by decide +kernel

/-- **A thread at a stop of `DrainEnds` stands at `0x100024`**, whatever the library's places. -/
theorem stops_pc {lib : Int64 → Prop} {st : MachineState} (h : EndStop lib st ∨ PanicStop lib st) :
    st.pc = A 0x100024 := by
  rcases h with ((((⟨l, hl, e⟩ | ⟨e, -⟩) | ⟨e, -⟩) | (e | ⟨e, -⟩)) | ⟨⟨l, hl, e⟩, -⟩)
  · exact e.trans (label_stop (abort_sub l hl))
  · exact e.trans (label_stop rawVec_mem)
  · exact e.trans (label_stop abort_mem)
  · exact e.trans (label_stop keyFail_mem)
  · exact e.trans (label_stop stderr_mem)
  · exact e.trans (label_stop (List.mem_append_left _ hl))

end ProverAsm.Threads.Example
