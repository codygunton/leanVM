import ProverX64V3Clmul.Runtime.Threads.Design.X64
import ProverAsm.P02CertSrc.LibPart
import Elf.X64.HostExt
import ProverAsm.P02CertSrc.FrozenPlaced
import ProverAsm.Runtime.LibcWitness.NoReturn

/-!
# The thread model's fixed premises on P.02's host (threads)

The thread model (`Design/*`, `DrainEnds`, `StartSafe`, the `Start/*` and `Pool/*` lemmas) takes fixed premises about
the real machine. This file puts them on P.02's host: `mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) hX`, the
certified layout of the linked file (`fs` the functions, `ts` the tables, `Xs` the other sections of the image) with the
C library in its gap (`LibAddrs imps wk E lib`, `P02CertSrc/LibPart.lean`). Here it is stated for every `fs ts X lib`
of that form; `ProverAsm/P03/Threads.lean` takes the certificate's own `fs ts Xs` (it needs the linked file), and the
recorded process's `lib` is `ProverAsm/P03Rec/Library.lean`'s (it needs the recording).

| premise | instantiated how | status |
|---|---|---|
| `hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = []` (`NoCodeAt lib`) | any `lib` with a place at a label of a section of the host | **FALSE**: `not_noCodeAt_import` (a library entry, `syscall` among them: `StartLibs.sys`); the model takes `LibOffProg lib` in its place |
| `lib` apart from the program's segments (`LibOffSecs`) | `lib := InSecs libSecs`, the library's sections | proved: `libCode_apart`, from the layout's check alone |
| `lib (label! "__tls_get_addr")` (`TextOk.entries`, through `StartLibs.tlsLib`; `TlsCalls`, `Start/TlsCall.lean`) with `LibOffProg`, the stub `__tls_get_addr@PLT` a placed program directive (`Placed P03.stubCode ks`, an internal premise of the start) | the stub is a section of the image (`Code.stubSec ∈ Xs`, placed: P03's `plt_one_step`); the TLS call is keyed at glibc's `__tls_get_addr`, a place of `lib` | consistent: the stub is program code, one instruction step (`Start.stub_stepA`, from P03's `plt_step`), and `not_lib_of_image` / P03's `stub_not_lib` show it outside `lib`, as `LibOffProg` wants; `lib (label! "__tls_get_addr")` is the library's entry, trusted with `TlsCalls` |
| `LibModel rt Call lib L.errnoOff` (`LibContracts`) | `libApart`, `startApart`, `otherApart`: the recorded host's `lib_apart`, `start_apart`, `other_apart` (`P03Rec/Library.lean`) | the three apart clauses proved (recorded host); the contract clauses (`mem` to `alloc`, `mapsKept`, `others`) OPEN: trusted of glibc, no `Call : LibCalls G` defined (no model of the library's state `G`); one library meets them all at once (`Start.libModel_exists`) |
| `TextOk lib` (`LibContracts.text`) | `lib := LibEntry libSecs`, the library's sections' addresses, each section labels and data (`libSecOk`) | `off` proved (`libEntry_off`: a directive with bytes at a library entry is data); `entries` and the whole of `TextOk` at the recorded host: `P03Rec/Library.lean`'s `text_ok` (`scripts/p03record/library.lean.in`) |
| `OwnApart Call (ThreadsOwn L)` | — | OPEN: no `Call`, no `L` |
| `ThreadsAt lib Call Spawn L S0` | — | OPEN: no `S0`, `Spawn` or `L`; the threads' stacks, blocks and `fs` bases are the recorded process's (the real-run kit, branch `realrun-kit`), not the certificate's |
| `HostImage` | the host's directives | a definition, instantiated by the host; at P.02's host it holds the library's placeholder sections too (`LibPart`: one byte per function), not only the program's image |
| `PoolLayout` (`p`, `wp`, `T`, `record`, `tls`, `stack`, `errnoOff`, `statics`), `IdleBytes L` | — | OPEN: the pool's heap addresses, the threads' blocks and stacks and `errnoOff` are the recorded process's (not in the certificate); `statics` is named by labels (`startStatics`, the GOT slots of `threadSyms`) but no definition of `L.statics` from them exists; no `tp` field |
| `hlib` over the program's part only (`LibOffSecs progSecs lib`) WITH the sequential contracts (`MemcpySpec`, `MemsetSpec`, `MemSpecs`, the allocator's, `RuntimeContracts`) on one host | P.02's host with a library part `lib` | the first proved for every `lib` (`libCode_apart`); the contracts hold vacuously at most where `lib` is the recorded placeholders (`spec_data_sec`); with glibc's code as `lib` (which `LibAddrs` allows, its code being free) they are OPEN: no `lib` with the library's code exists (the library's constant bytes: `Runtime.Fixes`, `Runtime/X64/CallRule.lean`), and the contracts are trusted or lane B's |

**The two on one host.** A host without the library's code makes `hlib` true and the contracts false (a step at a
directive-free place stays put). P.02's host has the library's sections, so `hlib` as `NoCodeAt lib` is false there
(`not_noCodeAt_import`), and as `LibOffSecs`, over the program's sections, it holds (`libCode_apart`). The contracts then
rest on what code `lib` carries: with the recorded placeholders they fail (`spec_data_sec`, given a state of the
precondition that returns elsewhere); with glibc's code they are the open obligation.
-/

namespace ProverAsm.Threads.Instance

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime.X64 ProverAsm.Runtime
open ProverAsm.P02CertSrc

/-! ## `hlib` -/

/-- **The premise `hlib`** of the thread proofs (`Start/*`, `Pool/*`): at no place of the library does the host have a
directive. -/
def NoCodeAt [Host] (lib : Int64 → Prop) : Prop := ∀ pc, lib pc → Host.exe.directivesAtAddress pc = []

theorem takeWhile_dropWhile_ne_nil {α : Type} (f : α → Int64) (a : Int64) {w : List α} {x : α} (hx : x ∈ w)
    (hxa : f x = a) : (w.dropWhile fun z ↦ decide (f z ≠ a)).takeWhile (fun z ↦ decide (f z = a)) ≠ [] := by
  induction w with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases hy : f y = a
    · simp [hy]
    · rw [List.dropWhile_cons_of_pos (by simpa using hy)]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hxa hy
      · exact ih hx

/-- **At the address of each directive the host has a directive.** -/
theorem dirs_ne_nil [Host] {i : Nat} (hi : i < Host.prog.length) :
    Host.exe.directivesAtAddress (Host.addrOf i) ≠ [] := by
  have hw := Kraken.Executable.getElem?_withAddresses_eq (e := Host.exe) i
  rw [Host.exe_getElem?, List.getElem?_eq_getElem hi, Option.map_some, Option.map_some] at hw
  intro h
  unfold Kraken.Executable.directivesAtAddress at h
  exact takeWhile_dropWhile_ne_nil (w := Host.exe.withAddresses) (fun z ↦ z.addr) (Host.addrOf i)
    (List.mem_of_getElem? hw) rfl (List.map_eq_nil_iff.mp h)

/-- **A label of a placed function has a directive at its address.** -/
theorem placed_label_dirs [Host] {F : List Directive} {k j : Nat} {l : Label} (hP : Placed F k)
    (hj : F[j]? = some (.label l)) : Host.exe.directivesAtAddress (Kraken.label! l) ≠ [] := by
  rw [hP.label hj]
  apply dirs_ne_nil
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨t, ht⟩ := hP.1
  have : (Host.prog.drop k).length = F.length + t.length := by rw [← ht, List.length_append]
  rw [List.length_drop] at this
  omega

theorem not_noCodeAt [Host] {F : List Directive} {k j : Nat} {l : Label} (hP : Placed F k)
    (hj : F[j]? = some (.label l)) {lib : Int64 → Prop} (hl : lib (Kraken.label! l)) : ¬ NoCodeAt lib :=
  fun h ↦ placed_label_dirs hP hj (h _ hl)

/-- **`hlib` is false at a label of any section of an extended host**, for every `lib` with a place there. -/
theorem not_noCodeAt_sec {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}
    {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {s : FlatSec Instr ConstExpr} (hs : s ∈ lay.rawSectionsExt spec X)
    {j : Nat} {l : Label} (hj : s.prog[j]? = some (.label l)) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∀ lib : Int64 → Prop, lib (Kraken.label! l) → ¬ NoCodeAt lib := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨k, hP, -⟩ := X64ElfLayout.structuralOkExt_addrOf hX hs
  exact fun _ hl ↦ not_noCodeAt hP hj hl

/-- **`hlib` is false at each function of the C library in P.02's host**: an import `l` that the loader's list `E`
binds (`syscall`, which `StartLibs.sys` and `Pool/Off`'s `hsys` put among the library's places, is one) is a label of
a section of `lib`, so the host has directives at its address. -/
theorem not_noCodeAt_import {fs : List FnAt} {ts : List TabAt} {X lib : List (FlatSec Instr ConstExpr)}
    {imps wk : List Kraken.Label} {E : List (Kraken.Label × Option Nat)}
    {Lb Rf tp} (hX : (layOf fs ts).structuralOkExt (specOf fs ts) (X ++ lib) = true) (h : LibAddrs imps wk E lib) {l : Label}
    {a : Nat} (hE : (l, some a) ∈ E) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf tp
    ∀ p : Int64 → Prop, p (Kraken.label! l) → ¬ NoCodeAt p := by
  obtain ⟨⟨l', hl', e1⟩, -⟩ := codeTab_entry h.own (h.here l a hE)
  obtain rfl := labelKey_inj e1
  obtain ⟨s, hs, hl⟩ := List.mem_flatMap.mp hl'
  obtain ⟨d, hd, hdl⟩ := List.mem_filterMap.mp hl
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hd
  cases d <;> simp only [labelOf, reduceCtorEq, Option.some.injEq] at hdl
  subst hdl
  have hs' : s ∈ (layOf fs ts).rawSectionsExt (specOf fs ts) (X ++ lib) := by
    rw [raw_gap]
    exact List.mem_append_right _ hs
  exact not_noCodeAt_sec hX hs' hj

/-! ## The library's code apart from the program's -/

/-- The address `pc` is a byte of one of the sections `ss`. -/
def InSecs (ss : List (FlatSec Instr ConstExpr)) (pc : Int64) : Prop :=
  ∃ s ∈ ss, s.vaddr ≤ pc.toBitVec.toNat ∧ pc.toBitVec.toNat < s.vaddr + s.byteLen

/-- **The places `lib` are apart from the sections `ss`** (the coming premise, with `ss` the program's sections). -/
def LibOffSecs (ss : List (FlatSec Instr ConstExpr)) (lib : Int64 → Prop) : Prop := ∀ pc, lib pc → ¬ InSecs ss pc

/-- **The library's sections are apart from the program's** in P.02's host, by the layout's check alone
(`structuralOkExt_pairwise`): `lib := InSecs lib` meets `LibOffSecs`. -/
theorem libCode_apart {fs : List FnAt} {ts : List TabAt} {X lib : List (FlatSec Instr ConstExpr)}
    (hX : (layOf fs ts).structuralOkExt (specOf fs ts) (X ++ lib) = true) :
    LibOffSecs (fs.map fnSec ++ (ts.map tabSec ++ X)) (InSecs lib) := by
  have hp := X64ElfLayout.structuralOkExt_pairwise hX
  rw [raw_gap, List.pairwise_append] at hp
  rintro pc ⟨t, ht, t1, t2⟩ ⟨s, hs, s1, s2⟩
  rcases hp.2.2 s hs t ht with h | h <;> omega

/-- **A section of the program that begins with a label has it among its bytes**: so no `lib` apart from the
program's sections (`LibOffSecs`) has a place at that label. -/
theorem not_lib_of_image {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}
    {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {s : FlatSec Instr ConstExpr} (hs : s ∈ lay.rawSectionsExt spec X)
    {l : Label} {rest : Program} (hp : s.prog = .label l :: rest) (hb : 0 < s.byteLen) (hv : s.vaddr < 2 ^ 64)
    {ss : List (FlatSec Instr ConstExpr)} (hss : s ∈ ss) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∀ lib : Int64 → Prop, LibOffSecs ss lib → ¬ lib (Kraken.label! l) := by
  intro lib hoff hl
  refine hoff _ hl ⟨s, hss, ?_⟩
  rw [X64ElfLayout.structuralOkExt_label hX hs hp, Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  omega

/-! ## The sequential contracts need the library's code -/

/-- **A data block does not step**: at a directive `.byteArray bs` with bytes, the machine's own step ends in `unimplemented`. -/
theorem stuck_of_data [Host] {k : Nat} {bs : ByteArray} (hd : Host.prog[k]? = some (.byteArray bs))
    (hz : 0 < Host.layout.size k) (hb : 0 < bs.size) {s : MachineData} {P : MachineState → Prop} :
    ¬ _root_.step1 Host.exe ⟨s, Host.addrOf k⟩ P := fun h ↦ by
  have := LibcWitness.interp_of_step1 hd hz h
  simp [Directive.interp, ByteArray.isEmpty, Nat.pos_iff_ne_zero.mp hb, Kraken.Effects.All] at this

/-- **A contract at a data block that is no entry of the library holds, in the host's thread, only of states that return where they start**: no run
from it takes a step, so `Spec`'s `Eventually` holds only at once. -/
theorem spec_at_data [Host] {k : Nat} {bs : ByteArray} (hd : Host.prog[k]? = some (.byteArray bs))
    (hz : 0 < Host.layout.size k) (hb : 0 < bs.size) {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hl : ¬ Host.library.entry (Host.addrOf k)) (h : Spec (Host.addrOf k) P Q) {m : MachineData} (hm : P m) (hbase : m.fsBase = Host.tp) : retOf m = Host.addrOf k := by
  cases h m hm with
  | done _ h => exact h.1.symm
  | step _ mid h1 _ => exact absurd ((h1 hbase).resolve_left fun h ↦ hl h.1).2 (stuck_of_data hd hz hb)

/-- **A library function whose section has only a data block after its label, and which is no entry of the host's library, meets no contract but vacuously**, in
an extended host: each state of the thread with the base `tp` of the precondition has its return address at the function's entry. So P.02's host
with the recorded library's placeholders (`P03Rec/Library.lean`'s `body`, one byte `0xcc` per function) meets
`MemcpySpec`, `MemsetSpec` and the other contracts of `RuntimeContracts` only if their preconditions hold of no
state that returns elsewhere: the contracts need the library's code in the host. -/
theorem spec_data_sec {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}
    {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {s : FlatSec Instr ConstExpr} (hs : s ∈ lay.rawSectionsExt spec X)
    {j : Nat} {l : Label} {bs : ByteArray} (hj : s.prog[j]? = some (.label l))
    (hj1 : s.prog[j + 1]? = some (.byteArray bs)) (hn : j + 1 < s.dirSizes.length) (hb : 0 < bs.size) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ¬ Host.library.entry (Kraken.label! l) → ∀ (P : MachineData → Prop) (Q : MachineData → MachineData → Prop), Spec (Kraken.label! l) P Q →
      ∀ m, P m → m.fsBase = tp → retOf m = Kraken.label! l := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨k, hP, -, hsz⟩ := X64ElfLayout.structuralOkExt_addrOf_size hX hs
  have hl1 := (List.getElem?_eq_some_iff.mp hj1).1
  have hget : ∀ i, i < s.prog.length → Host.prog[k + i]? = s.prog[i]? := by
    obtain ⟨t, ht⟩ := hP.1
    intro i hi
    rw [← List.getElem?_drop, ← ht, List.getElem?_append_left hi]
  have h0 : Host.layout.size (k + j) = 0 := by
    rw [hsz j (by omega) (by omega), (List.getElem?_eq_some_iff.mp hj).2]
    rfl
  have h1 : Host.layout.size (k + (j + 1)) = bs.size := by
    rw [hsz (j + 1) hl1 hn, (List.getElem?_eq_some_iff.mp hj1).2]
    rfl
  have ha : Kraken.label! l = Host.addrOf (k + (j + 1)) := by
    rw [hP.label hj, ← Nat.add_assoc, Host.addrOf_succ ((hget j (by omega)).trans hj), h0]
    simp
  intro he P Q h m hm hbase
  rw [ha] at he h ⊢
  exact spec_at_data ((hget (j + 1) hl1).trans hj1) (h1 ▸ hb) hb he h hm hbase

/-! ## The program has no code at an entry of the library (`TextOk.off`) -/

/-- The entries of a library whose sections are `lib`: the address of each. -/
def LibEntry (lib : List (FlatSec Instr ConstExpr)) (a : Int64) : Prop := ∃ s ∈ lib, a = Int64.ofNat s.vaddr

/-- A section of the library beside the program: labels and data, with at least one byte. It has no instruction, as
the library is no code of the machine (P.02's placeholders, one byte per function, are such sections). -/
def libSecOk (s : FlatSec Instr ConstExpr) : Bool :=
  s.prog.all (fun | .label _ | .byteArray _ | .word _ _ => true | _ => false) && decide (0 < secOffset s s.prog.length)

/-- **The program has no code at an entry of `lib`**, in P.02's host with the library's sections `lib` beside the
program: a directive with bytes at a library section's address is data (`TextOk.off` of `LibEntry lib`). The first
directive with bytes of the section is there, and two directives with bytes at one address are one. Ported from the
rebuild (`HostExt.lean`'s `libEntry_off`, branch `prover-fv/worker/b/rebuild2`). -/
theorem libEntry_off {spec : X64ElfSpec} {lay : X64ElfLayout} {X lib : List (FlatSec Instr ConstExpr)}
    (hX : lay.structuralOkExt spec (X ++ lib) = true) (hlib : lib.all libSecOk = true) :
    letI : Host := mkX64HostExt spec lay (X ++ lib) hX
    ∀ k d, Host.prog[k]? = some d → 0 < Host.layout.size k → LibEntry lib (Host.addrOf k) →
      ProverAsm.Threads.X64.IsData d := by
  let host : Host := mkX64HostExt spec lay (X ++ lib) hX
  intro k d hd hk ⟨s, hs, ha⟩
  obtain ⟨hdata, hpos⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hlib s hs)
  have hpos := of_decide_eq_true hpos
  have hsr : s ∈ lay.rawSectionsExt spec (X ++ lib) := List.mem_append_right _ (List.mem_append_right _ hs)
  obtain ⟨k0, hP, hA⟩ := X64ElfLayout.structuralOkExt_addrOf hX hsr
  -- The first directive of the section that has bytes.
  have key : ∀ n, n ≤ s.prog.length → 0 < secOffset s n → ∃ j < n, secOffset s j = 0 ∧ 0 < secOffset s (j + 1) := by
    intro n
    induction n with
    | zero => intro _ h; simp [secOffset] at h
    | succ n ih =>
      intro hn h
      by_cases h0 : secOffset s n = 0
      · exact ⟨n, n.lt_succ_self, h0, h⟩
      · obtain ⟨j, hj, h1, h2⟩ := ih (by omega) (Nat.pos_of_ne_zero h0)
        exact ⟨j, by omega, h1, h2⟩
  obtain ⟨j, hj, h0, h1⟩ := key _ (Nat.le_refl _) hpos
  have hg := List.isInfixAt_iff_getElem?.mp hP.1 j hj
  have a0 := hA j (Nat.le_of_lt hj)
  rw [h0, Nat.add_zero] at a0
  have hsz : 0 < Host.layout.size (k0 + j) := by
    refine Nat.pos_of_ne_zero fun hz ↦ ?_
    have hl : s.dirSizes.length = s.prog.length := dirSizes_ext hX s ((mem_sortByVaddr _ _).mpr hsr)
    have hs1 : secOffset s (j + 1) = secOffset s j + directiveBytes s.prog[j] (s.dirSizes[j]'(by omega)) := by
      unfold secOffset
      rw [List.take_add_one, List.sum_append, List.getElem?_zipWith, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem (by omega)]
      simp
    have hb : Host.layout.size (k0 + j) = directiveBytes s.prog[j] (s.dirSizes[j]'(by omega)) := by
      change ((lay.flatLayoutExt spec (X ++ lib)).toLayout (lay.flatProgExt spec (X ++ lib))).size _ = _
      have hd' := List.all_eq_true.mp hdata _ (List.getElem_mem hj)
      rw [Sizes.toLayout_size _ _ hg]
      revert hd'
      generalize s.prog[j] = e
      cases e <;> first | exact fun _ ↦ rfl | (intro h; cases h)
    omega
  -- Two directives with bytes at one address are one.
  have he : Host.exe.sizeBefore k = Host.exe.sizeBefore (k0 + j) :=
    Host.sizeBefore_eq_of_addrOf_eq (ha.trans a0.symm)
  have hne : ∀ {a b : Nat} {c}, Host.prog[a]? = some c → 0 < Host.layout.size a →
      Host.exe.sizeBefore a = Host.exe.sizeBefore b → ¬ a < b := by
    intro a b c hc hp e hlt
    have h2 := Host.exe.sizeBefore_mono (show a + 1 ≤ b from hlt)
    have h3 : Host.exe.sizeBefore (a + 1) = Host.exe.sizeBefore a + Host.layout.size a :=
      Kraken.Executable.sizeBefore_succ _ (c := {directive := c, size := Host.layout.size a})
        (by rw [Host.exe_getElem?, hc]; rfl)
    omega
  have hkj : k = k0 + j :=
    Nat.le_antisymm (Nat.le_of_not_lt (hne hg hsz he.symm)) (Nat.le_of_not_lt (hne hd hk he))
  subst hkj
  have hdj : d = s.prog[j] := Option.some.inj (hd.symm.trans hg)
  have hd' := List.all_eq_true.mp hdata _ (List.getElem_mem hj)
  rw [← hdj] at hd'
  cases d with
  | label l => simp [Kraken.Layout.size, hd] at hk
  | byteArray _ | word _ _ => trivial
  | _ => cases hd'

#guard_axioms libEntry_off
#guard_axioms not_noCodeAt_sec
#guard_axioms not_noCodeAt_import
#guard_axioms libCode_apart
#guard_axioms not_lib_of_image
#guard_axioms spec_data_sec

end ProverAsm.Threads.Instance
