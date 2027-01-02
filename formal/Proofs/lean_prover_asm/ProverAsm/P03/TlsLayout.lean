import ProverAsm.P03.StartHost
import ProverAsm.P02Cert.End
import ProverAsm.P02Cert.Library
import ProverAsm.P02CertSrc.TlsOld
import ProverX64V3Clmul.Runtime.Threads.DrainEndsEx

/-!
# The threads' TLS layout at the recorded host (example with two threads)

x86-64 places a thread's block of the program's thread-local storage directly below its block pointer
(`PoolLayout.tb`, the end of `PoolLayout.tls`). At the host of the linked test file with the recorded library:

- `dtpoffIn_recorded`: every label of the program whose name ends in `@DTPOFF` (all of them, read off the
  certificate's sections, none written here) is within 160 bytes below the block pointer, the file's `PT_TLS` size
  (`Examples.DtpoffIn 160`);
- `startTlsFit_recorded`: `start_safe`'s premise on the labels `StartTlsFit`: each thread-local word of a worker's
  start lies between its place and the block pointer;
- `threads_two_recorded`: `DrainEnds`' premises (`ThreadsAt`, with `LayoutApart` and `TlsIn`, `LibModel`,
  `OwnApart (ThreadsOwn L)`, `SpawnOk`) at one state with two threads in `Examples.exL`, whose blocks have the real
  size (160) and whose `errno` words and `rseq` areas are at the recorded processes' offsets (-264, -352).
-/

set_option maxRecDepth 100000

namespace ProverAsm.P03.Recorded

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Runtime.X64 ProverAsm.P03 ProverAsm.Contract.Prove.EntryImage ProverAsm.P02CertSrc _root_.Cert Wave.L
open ProverAsm.Threads ProverAsm.Threads.X64 ProverAsm.Threads.Examples

/-- A label of a flattened program is a label of one of its sections (the gaps are `.word`s). -/
theorem label_mem_flatten {z : ConstExpr} {l : Kraken.Label} :
    ∀ secs : List (FlatSec Instr ConstExpr), Kraken.Directive.label l ∈ flattenProg z secs →
      ∃ s ∈ secs, Kraken.Directive.label l ∈ s.prog
  | [], h => by simp [flattenProg] at h
  | [s], h => ⟨s, List.mem_cons_self, h⟩
  | s₁ :: s₂ :: rest, h => by
    simp only [flattenProg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (h | h) | h
    · exact ⟨s₁, List.mem_cons_self, h⟩
    · cases h
    · obtain ⟨s, hs, h'⟩ := label_mem_flatten (s₂ :: rest) h
      exact ⟨s, List.mem_cons_of_mem _ hs, h'⟩

/-- A label of one of the sections is a label of the flattened program. -/
theorem mem_flatten_of {z : ConstExpr} {l : Kraken.Label} :
    ∀ secs : List (FlatSec Instr ConstExpr), ∀ s ∈ secs, Kraken.Directive.label l ∈ s.prog →
      Kraken.Directive.label l ∈ flattenProg z secs
  | [], _, hs, _ => by cases hs
  | [_], s, hs, h => by
    rw [List.mem_singleton] at hs
    subst hs
    exact h
  | s₁ :: s₂ :: rest, s, hs, h => by
    simp only [flattenProg, List.mem_append]
    rcases List.mem_cons.mp hs with rfl | hs
    · exact .inl (.inl h)
    · exact .inr (mem_flatten_of (s₂ :: rest) s hs h)

/-- **A thread-local's place is within the block below the thread pointer**: the file's binding of a `@DTPOFF`
label at `a` (`TlsBinding`: the symbol's value, in the one `PT_TLS` segment, is `a` plus the block's size `k`, modulo
`2 ^ 64`) puts `a` at most `k` below `0`. -/
theorem tls_off_le {f : File} {l : Label} {a : Nat} (h : TlsBinding f l a) (ha : a < 2 ^ 64) :
    ∃ k, tlsBlock f = some k ∧ (2 ^ 64 - a) % 2 ^ 64 ≤ k := by
  obtain ⟨s, p, k, -, -, -, -, -, hp, hsz, hk, hv⟩ := h
  refine ⟨k, ?_⟩
  obtain ⟨i, p0, u, hi, hp0, -, -, hke, -, -, -⟩ := block_inv hk
  have hi' : i ∈ (List.range f.phdrs.length).filter (fun i ↦ f.phdrs[i]?.any (·.pType == 7)) := by
    rw [hi]; exact List.mem_singleton_self i
  have ht : (p0.pType == 7) = true := by
    have := (List.mem_filter.mp hi').2
    rw [hp0] at this
    exact this
  have hm : p0 ∈ f.phdrs.filter (·.pType == 7) := List.mem_filter.mpr ⟨List.mem_of_getElem? hp0, ht⟩
  rw [hp] at hm
  obtain rfl := List.mem_singleton.mp hm
  have hle : p0.pMemsz ≤ k := by
    rw [hke]
    split
    · exact Nat.le_refl _
    · rename_i hu
      have h1 := Nat.mod_add_div (p0.pMemsz + u.toNat - 1) u.toNat
      have h2 := Nat.mod_lt (p0.pMemsz + u.toNat - 1) (show 0 < u.toNat by omega)
      generalize (p0.pMemsz + u.toNat - 1) / u.toNat = q at h1 ⊢
      generalize (p0.pMemsz + u.toNat - 1) % u.toNat = r at h1 h2
      rw [Nat.mul_comm] at h1
      generalize q * u.toNat = c at h1 ⊢
      omega
  exact ⟨hk, by omega⟩

/-- **Every thread-local of the program is within 160 bytes below the block pointer**, in the recorded host: each
`@DTPOFF` label of the layout has the file's own binding (`names_of_check`, with the library: `library_names`), in
the file's one thread-local block of 160 bytes (`linked_file`). -/
theorem dtpoffIn_recorded {Lb Rf tp} :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
    DtpoffIn 160 := by
  let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
  intro l a hl ha
  have F := linked_file (bs := ProverAsm.Runtime.X64.img S.C.t S.C.n) rfl
  obtain ⟨f, hf, -⟩ := F.parse
  obtain ⟨d, hd, hdl⟩ := List.mem_filterMap.mp (Kraken.label?_eq_some_mem (p := Host.prog) ha)
  have e : d = .label l := by cases d <;> simp_all
  subst e
  obtain ⟨s, hs, hsl⟩ := label_mem_flatten _ hd
  have hm : l ∈ secLabels ((layOf fs ts).rawSectionsExt (specOf fs ts) (Xs ++ lib)) :=
    List.mem_flatMap.mpr ⟨s, (mem_sortByVaddr _ _).mp hs, List.mem_filterMap.mpr ⟨.label l, hsl, rfl⟩⟩
  obtain ⟨-, -, a', hb, haddr⟩ := (names_of_check lib_layout (library_names rfl lib_addrs f hf)).2.2.1 l hm hl
  have ea : addrOf l = a.toBitVec := congrArg Int64.toBitVec (Kraken.Labels.label!_of_label? ha)
  rw [ea] at haddr
  subst haddr
  obtain ⟨k, hk, hle⟩ := tls_off_le hb a.toBitVec.isLt
  rw [F.block f hf] at hk
  obtain rfl := Option.some.inj hk
  rw [BitVec.toNat_sub]
  simpa using hle

/-- The start's thread-local words in the recording: each label's place, the word's width at most its distance below
`0`. -/
theorem tlsFit_ok : Start.startTlsWords.all (fun w ↦ (lk (labelKey w.1)).any fun a ↦
    decide (w.2 ≤ (0#64 - BitVec.ofNat 64 a).toNat)) = true := by
  decide +kernel

/-- **A worker's start's thread-locals lie below the block pointer** (`StartTlsFit`, `start_safe`'s premise on the
labels), in the recorded host: each label is in a section of the certificate, at its place there. -/
theorem startTlsFit_recorded {Lb Rf tp} :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
    Start.StartTlsFit := by
  let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
  intro w hw
  obtain ⟨n, hn, hle⟩ := opt_any (List.all_eq_true.mp tlsFit_ok w hw)
  obtain ⟨⟨s, hs, j, hj, rfl⟩, hlt⟩ := layoutAddr_at ((address w.1).trans hn)
  have hs' : s ∈ (layOf fs ts).rawSectionsExt (specOf fs ts) (Xs ++ lib) := by
    rw [raw_secs] at hs ⊢
    simp only [List.mem_append] at hs ⊢
    rcases hs with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  have hm : w.1 ∈ Kraken.Program.labels Host.prog :=
    List.mem_filterMap.mpr ⟨.label w.1, mem_flatten_of _ s ((mem_sortByVaddr _ _).mpr hs')
      (List.mem_of_getElem? hj), rfl⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Kraken.label?_isSome_of_mem (p := Host.prog) hm)
  refine ⟨a, ha, ?_⟩
  have e := labelAt_addr (Lb := Lb) (Rf := Rf) (tp := tp) lib_layout ⟨s, hs', j, hj, rfl⟩ hlt
  have ea : addrOf w.1 = a.toBitVec := congrArg Int64.toBitVec (Kraken.Labels.label!_of_label? ha)
  rw [ea] at e
  have e' : a.toBitVec = BitVec.ofNat 64 (s.vaddr + secOffset s j) := by
    apply BitVec.eq_of_toNat_eq
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [e']
  exact of_decide_eq_true hle

#guard_axioms startTlsFit_recorded

/-- **Two threads with the real TLS layout at the recorded host**: `DrainEnds`' premises (`ThreadsAt` with its
layout's clauses, `LibModel`, `OwnApart (ThreadsOwn L)`, `SpawnOk`) at one state with two threads, thread 0 running at
`replicate`'s entry, the worker parked, in `exL` (blocks of 160 bytes, the recorded offsets of `errno` and `rseq`). -/
theorem threads_two_recorded {Lb Rf tp} (rt : Runtime) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
    ∃ (G : Type) (C : LibCalls G) (S0 : Sys MachineState DataMem Ent G),
      exL.T = 2 ∧ (exL.tls 0).2 = 160 ∧
      (∃ t, S0.thr 0 = some t ∧ t.st.pc = Kraken.label! ProverX64V3Clmul.Ntt.SourceReplicate.entryLabel ∧
        t.mode = .run) ∧
      (∃ t, S0.thr 1 = some t ∧ t.mode = .asleep exL.p) ∧
      ThreadsAt (LibEntry lib) C noSpawn exL S0 ∧ LibModel rt C (LibEntry lib) exL.errnoOff ∧
      OwnApart C (ThreadsOwn exL) ∧ SpawnOk C noSpawn rt exL :=
  letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
  let ⟨G, C, S0, h1, h2, h3, h4, h5, h6, h7⟩ := drainEnds_premises_of lib_apart start_apart other_apart _ text_ok
    dtpoffIn_recorded rt _ (Kraken.label! ProverX64V3Clmul.Pool.Closure0Closure1Closure12.entryLabel) exL.p
  ⟨G, C, S0, h1, rfl, h2, h3, h4, h5, h6, h7⟩

#guard_axioms threads_two_recorded

end ProverAsm.P03.Recorded
