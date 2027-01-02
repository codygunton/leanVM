module

public import Kraken.X64.FsBase
public import Kraken.X64.OmniSemantics
public import Bridge.Elf.Infix

/-!
# A program laid out in memory, for x86-64

Kraken's x86-64 reasoned about a program through `Host` (`Kraken/X64/WP/Host.lean`): a program,
its layout, and the fact that two directives at one address are at one offset. Kraken removed it
(upstream pull request 339) and made its layout a class on the program (`Kraken.Layout p`). This is
its transcription to that layout, with the one-directive step `Host.eventually_of_interp` (Kraken's
`WP/Basic.lean`), as `Bridge.Elf.Arm.Host` is for AArch64. A step of the program is
`step1 Host.exe`; its labels are the program's (`Kraken.Executable.labels`), a GOT slot among them
(`gotLabel`, `Bridge.Elf.X64.Spec.Got`).
-/

open Kraken (Labels)

private theorem takeWhile_eq_take_of {α : Type _} {p : α → Bool} {l : List α} {n : Nat}
    (hprior : ∀ k, k < n → ∀ c, l[k]? = some c → p c = true)
    (hhead : ∀ c, l[n]? = some c → p c = false) :
    l.takeWhile p = l.take n := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    cases n with
    | zero => simp [hhead a rfl]
    | succ n =>
      simp [hprior 0 (Nat.zero_lt_succ n) a rfl,
        ih (fun k hk => hprior (k + 1) (Nat.succ_lt_succ hk)) hhead]

private theorem exists_least_le {P : Nat → Prop} {n : Nat} (h : P n) :
    ∃ j, j ≤ n ∧ P j ∧ ∀ k, k < j → ¬P k := by
  induction n using Nat.strongRecOn with
  | ind n ih => grind

namespace NativeRustcX64

@[expose] public section

/-- RSP's value. -/
def rspOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsp

/-- Where `ret` goes from `m`: the 8 bytes at RSP, as Kraken's `ret` reads them. -/
def retOf (m : MachineData) : Int64 :=
  Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt m.dmem (rspOf m) 8).getD 0))

end

end NativeRustcX64

/-- Bytes that the machine does not run. -/
@[expose] public def IsData : Directive → Prop
  | .byteArray _ | .word _ _ => True
  | _ => False

/-- **The C library beside a program, as abstract steps.** The library has no code in the program. A call entered at one of its entries is one step, to any of its answers.
What the answers are is a premise of each theorem that uses a contract of the library. -/
public structure HostLib (p : Program) (l : Kraken.Layout p) where
  /-- The library's entries. -/
  entry : Int64 → Prop
  /-- The call entered at the first state can come back, or end, in the second one. -/
  ans : MachineState → MachineState → Prop
  /-- The program has no code at an entry: what has bytes there is data, which the machine does not run. An import's label stands before the bytes of the library's section. -/
  off : ∀ k d, p[k]? = some d → 0 < l.size k → entry ((l.apply p).addrOf k) → IsData d
  /-- An answer keeps the thread's FS base. -/
  fs : ∀ s t, ans s t → t.data.fsBase = s.data.fsBase

/-- **Each call of the library gives some answer**, if it does not return to an entry of the library. A call that never comes back has the state at its entry as its answer. This is a fact on the real library.
The end theorems do not take it as a premise. A library that never answers meets each contract, also one that no call can meet: so a theorem says nothing on a host whose library is mute on a call that the run reaches.
It is no field of `HostLib`, as no proof of the prover's code needs it, and the proof of a failure's cause uses a library that gives no answer where memory is full. -/
@[expose] public def HostLib.Live {p : Program} {l : Kraken.Layout p} (L : HostLib p l) : Prop :=
  ∀ s, L.entry s.pc → ¬ L.entry (NativeRustcX64.retOf s.data) → ∃ t, L.ans s t

/-- No library: the program is all there is. -/
@[expose] public def HostLib.none (p : Program) (l : Kraken.Layout p) : HostLib p l where
  entry _ := False
  ans _ _ := False
  off _ _ _ _ h := h.elim
  fs _ _ h := h.elim

/-- A program and its layout, in which two directives at the same address are at the same offset, and the C library beside it. -/
public class Host where
  /-- The program. -/
  prog : Program
  /-- Its layout. -/
  layout : Kraken.Layout prog
  /-- Two directives at the same address have the same offset in the executable. -/
  addr_determines_offset : ∀ j k, (layout.apply prog).addrOf j = (layout.apply prog).addrOf k →
    (layout.apply prog).sizeBefore j = (layout.apply prog).sizeBefore k
  /-- The C library beside the program. There is no default: who gives a host says what library it has. -/
  library : HostLib prog layout
  /-- What a refused request for memory proves: the contracts of the allocator give it with a null answer. It is a fact of the host, not of a run. `MallocSpec` also takes requests that no library can grant, so `refuses` is true on
  each host that meets `MallocSpec` and whose library answers. An end that names `Host.refuses` has a cause only at a host whose `refuses` is a fact of the run (`Host.second`). No default: who gives a host says it. -/
  refuses : Prop
  /-- The base of FS, the thread pointer, in the thread that runs the program. No default: a host made from another one must say that it keeps it. -/
  tp : UInt64
  /-- The program's sections, each as its address and its length in bytes: the file's sections that the layout places and that have a byte. The directives that only fill a gap between two sections
  (`flattenProg`'s `.word`s) are in none. No default: who gives a host says its sections; a host that gives none says `[]`. The end theorems' host is `mkX64HostExt`, whose sections are
  `flatSecRanges` of the file's sorted sections. -/
  secs : List (Nat × Nat)
  /-- **The sections are the program's bytes**: each has a byte, and is the bytes of directives `k` to `k + n` of the program, the first at the section's address, their sizes adding up to its
  length. So a host names no byte outside its program as a section's. That is all the law guards: it does not say that the list holds every section, nor that no filler is one; a longer or a
  shorter list only makes the clauses that name the image say less. -/
  secs_law : ∀ s ∈ secs, 0 < s.2 ∧ ∃ k n, k + n ≤ prog.length ∧ (layout.apply prog).addrOf k = Int64.ofNat s.1 ∧
    (layout.apply prog).sizeBefore (k + n) = (layout.apply prog).sizeBefore k + s.2

public instance [Host] : Kraken.Layout Host.prog := Host.layout

/-- The laid out program. -/
@[expose] public def Host.exe [Host] : Executable := Host.prog.toExecutable

/-- **A step of the program `exe` with the C library beside it**: at an entry of the library each of its answers, elsewhere the machine's. -/
@[expose] public def Host.stepOn [Host] (exe : Executable) (s : MachineState) (Q : MachineState → Prop) : Prop :=
  (Host.library.entry s.pc ∧ ∀ t, Host.library.ans s t → Q t) ∨ (¬ Host.library.entry s.pc ∧ _root_.step1 exe s Q)

/-- A step of the host: its laid out program, with the C library beside it. -/
public abbrev Host.step [Host] : MachineState → (MachineState → Prop) → Prop := Host.stepOn Host.exe

/-- **A step of the host in the thread whose FS base is `Host.tp`**: as `Host.stepOn`, the machine's step with the C library beside the program. **From a state with another base it holds for every set `Q`**, the empty one
too. So a theorem for one `tp` speaks only of the states with that base, and an end theorem is for each `tp`, or names `fsBase = Host.tp` at its start. From such a state the guard hides nothing: no instruction changes
the base (Kraken's `step1_fsBase`) and no answer of the library does (`HostLib.fs`), so the run keeps it. In the namespaces below, `step1` is this one; the machine's own, with no library and no guard, is `_root_.step1`. -/
public abbrev NativeRustcX64.step1 [Host] (exe : Executable) (s : MachineState) (Q : MachineState → Prop) : Prop := s.data.fsBase = Host.tp → Host.stepOn exe s Q

namespace ProverAsm export NativeRustcX64 (step1) end ProverAsm
namespace ProverX64V3Clmul export NativeRustcX64 (step1) end ProverX64V3Clmul
namespace NativeRustcVmX64 export NativeRustcX64 (step1) end NativeRustcVmX64
namespace Deployment export NativeRustcX64 (step1) end Deployment
namespace ProverEnd export NativeRustcX64 (step1) end ProverEnd
namespace Frozen export NativeRustcX64 (step1) end Frozen
namespace ProverFVDraft export NativeRustcX64 (step1) end ProverFVDraft
namespace SphincsAsm export NativeRustcX64 (step1) end SphincsAsm
namespace XmssAsm export NativeRustcX64 (step1) end XmssAsm
namespace VmAsm export NativeRustcX64 (step1) end VmAsm
namespace Wave0 export NativeRustcX64 (step1) end Wave0
namespace NativeRustcProverX64 export NativeRustcX64 (step1) end NativeRustcProverX64

/-- The address of the program's `k`th directive. -/
@[expose] public def Host.addrOf [Host] (k : Nat) : Int64 := Host.exe.addrOf k

public instance [Host] : Labels := Kraken.Executable.labels Host.exe

public theorem Host.sizeBefore_eq_of_addrOf_eq [Host] {j k : Nat}
    (h : Host.addrOf j = Host.addrOf k) : Host.exe.sizeBefore j = Host.exe.sizeBefore k :=
  Host.addr_determines_offset j k h

public theorem Host.exe_getElem? [Host] (i : Nat) :
    Host.exe.program[i]? =
      Host.prog[i]?.map (fun d => {directive := d, size := Host.layout.size i}) :=
  Kraken.Layout.apply_getElem? _ _

public theorem Host.addrOf_succ [Host] {k : Nat} {d : Directive} (hd : Host.prog[k]? = some d) :
    Host.addrOf (k + 1) = Host.addrOf k + .ofNat (Host.layout.size k) :=
  Kraken.Executable.addrOf_succ _ (c := {directive := d, size := Host.layout.size k})
    (by rw [Host.exe_getElem?, hd]; rfl)

section
variable [Host]

/-- At the address of a directive of positive size, the directives are zero-size ones and then it. -/
public theorem Host.directivesAtAddress_addrOf {k : Nat} {d : Directive}
    (hd : Host.prog[k]? = some d) (hz : 0 < Host.layout.size k) :
    Kraken.ZeroSizePrefix (Host.exe.directivesAtAddress (Host.addrOf k))
      [{directive := d, size := Host.layout.size k}] := by
  let e := Host.exe
  have hc : e.program[k]? = some {directive := d, size := Host.layout.size k} := by
    simp [e, Host.exe_getElem?, hd]
  obtain ⟨j, hjk, hj, hmin⟩ := exists_least_le (P := fun i => e.addrOf i = e.addrOf k) rfl
  have hsize : e.sizeBefore j = e.sizeBefore k := Host.sizeBefore_eq_of_addrOf_eq hj
  have hpre (c') (hc' : c' ∈ (e.program.drop j).take (k - j)) : c'.size = 0 := by
    have := e.sizeBefore_add j (k - j)
    rw [Nat.add_sub_cancel' hjk] at this
    have hsum : (((e.program.drop j).take (k - j)).map (·.size)).sum = 0 := by omega
    exact List.sum_eq_zero_iff_forall_eq_nat.mp hsum _ (List.mem_map_of_mem hc')
  have haddr (m : Nat) (hjm : j ≤ m) (hmk : m ≤ k) : e.addrOf m = e.addrOf k := by
    grind [Kraken.Executable.addrOf, e.sizeBefore_mono hjm, e.sizeBefore_mono hmk]
  have hnext : e.addrOf (k + 1) ≠ e.addrOf k := fun h => by
    have : e.sizeBefore (k + 1) = e.sizeBefore k := Host.sizeBefore_eq_of_addrOf_eq h
    grind
  refine ⟨(e.program.drop j).take (k - j), ?_, hpre⟩
  rw [Kraken.Executable.directivesAtAddress, Host.addrOf,
    Kraken.Executable.withAddresses_dropWhile_addrOf _ j k hj hmin]
  rw [takeWhile_eq_take_of (n := k - j + 1)]
  · rw [List.map_take, List.map_drop, Kraken.Executable.withAddresses_map_snd, List.take_add_one,
      List.getElem?_drop, Nat.add_sub_cancel' hjk, hc, Option.toList]
  · grind [Kraken.Executable.getElem?_withAddresses_eq, Kraken.Executable.sizeBefore_mono]
  · grind [Kraken.Executable.getElem?_withAddresses_eq]

/-- One directive of the program, run from its address: the machine inevitably reaches what the
directive's semantics leads to. -/
public theorem Host.eventually_of_interp {k : Nat} {d : Directive} {p : Program}
    (hdp : (d :: p).IsInfixAt Host.prog k) {post : @Post MachineState} {s : MachineData}
    (h : (d.interp s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All post) :
    Eventually (NativeRustcX64.step1 Host.exe) post ⟨s, Host.addrOf k⟩ := by
  have hd := hdp.cons.1
  have hsucc := Host.addrOf_succ hd
  match hsize : Host.layout.size k with
  | 0 =>
    apply Eventually.done
    have haddr : Host.addrOf (k + 1) = Host.addrOf k := by simpa [hsize] using hsucc
    simpa [haddr, inert_of_size_zero hd hsize _ ⟨_, _⟩ rfl, Kraken.Effects.All] using h
  | _ + 1 =>
    have hz : 0 < Host.layout.size k := by rw [hsize]; exact Nat.succ_pos _
    refine .step _ post (fun _ ↦ .inr ⟨fun he ↦ ?_, ?_⟩) fun _ => .done _
    · -- At an entry of the library stands data, which does not run.
      have hdt := Host.library.off k d hd hz he
      unfold Kraken.Layout.size at hz
      rw [hd] at hz
      revert h hdt hz
      cases d with
      | byteArray b =>
        intro h hz _
        have hb : b.isEmpty = false := by
          simp only [ByteArray.isEmpty, beq_eq_false_iff_ne, ne_eq]
          exact Nat.ne_of_gt hz
        simp only [Directive.interp, hb, Bool.false_eq_true, ↓reduceIte] at h
        exact h.elim
      | word n c =>
        intro h hz _
        have hb : (n == 0) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          exact Nat.ne_of_gt hz
        simp only [Directive.interp, hb, Bool.false_eq_true, ↓reduceIte] at h
        exact h.elim
      | _ => exact fun _ _ h => h.elim
    unfold _root_.step1 Executable.step
    dsimp only
    rw [show Host.exe = Host.prog.toExecutable from rfl,
      Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
        (Host.directivesAtAddress_addrOf hd (by grind only))]
    simp only [Directives.interp, hsucc, hsize] at h ⊢
    exact h

end
