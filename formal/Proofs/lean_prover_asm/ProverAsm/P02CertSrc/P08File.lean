import ProverAsm.P02CertSrc.P02Fixed
import ProverAsm.P02CertSrc.StopsHost
import ProverAsm.P02CertSrc.LibStops
import ProverAsm.P02CertSrc.ListsOfFile
import ProverAsm.P02CertSrc.OldGot
import ProverAsm.Runtime.X64.LinkedAppend
import ProverAsm.Runtime.X64.ProverLayout
import ProverX64V3Clmul.Shim.P08.PublicationFirst
import ProverAsm.Heavy

/-!
# P.08's `file`, from the linked-file facts and the library

The program that P.08 speaks of is the linked file **with the C library** at the loader's addresses: `abort` and `_Unwind_Resume`, which the file imports, have an address only there. `file_of_layout`: the structure `FileFacts kp ke kl` of the publication
(`Frozen.P08`) for any checked layout with `proverLayoutOk`, `LabelsAlone stopLabels` and `TOPOLOGY`, `POOL` off `0`, beside a library that is `QuietAt` the stop entries.

For the layout `X ++ lib` of `LibAddrs` the rest is here:

- `labelsAlone_stopLabels`: `stopsApart`, the sections' own numbers (`ownOk`) and an address for each of the two imported entries give `LabelsAlone stopLabels` (`labelsAlone_of_stopsApart`);
- `ends_of_lib`: `endsApart` of the layout with the library gives `LabelsAlone poolEnds` (`labelsAlone_poolEnds`), the same three functions of std as `poolEndLabels`, where `POOL`'s setup can end;
- `imported_isSome`: each import that is not weak has an address in the layout with the library;
-/

namespace Frozen.P08

open ProverX64V3Clmul
open NativeRustcX64 NativeRustcX64.Sym.Cfg NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove.EntryImage hiding ImageHere readyVocab
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced layoutCode)
open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustcX64.BinaryBridge ProverAsm.Runtime.X64 ProverAsm.Statement.X64 ProverAsm.P02CertSrc
open ProverX64V3Clmul.DispKit (stopLabels)

attribute [local instance high] instLabelsOfHost

/-- The labels of the text, for the generated module. -/
abbrev topologyL : Label := topologyLabel
abbrev poolL : Label := poolLabel
abbrev stopsL : List Label := stopLabels

section
variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

theorem find_placed {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) (h : proverLayoutOk spec lay X = true) {code}
    (hc : ((proverFunctions ++ proverFunctionsMain).any fun f ↦ decide (f.2 = code)) = true) :
    letI : _root_.Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ k, NativeRustcX64.Placed code k := by
  obtain ⟨hl, hm, -⟩ := proverLayout_facts hX h
  obtain ⟨f, hf, e⟩ := List.any_eq_true.mp hc
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨k, hk⟩ := hl f hf
    exact ⟨k, of_decide_eq_true e ▸ hk⟩
  · obtain ⟨k, hk⟩ := hm f hf
    exact ⟨k, of_decide_eq_true e ▸ hk⟩

theorem build_link {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) (h : proverLayoutOk spec lay X = true) :
    letI : _root_.Host := mkX64HostExt spec lay X hX Lb Rf tp
    BuildRunLink := by
  let host : _root_.Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨-, -, hlf, -⟩ := proverLayout_facts hX h
  exact ⟨hlf.build, hlf.path⟩

theorem layout_secs {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) (h : proverLayoutOk spec lay X = true) :
    letI : _root_.Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ szs secs p q v, LayoutSecs szs secs p q v := by
  let host : _root_.Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨-, -, -, p, q, v, h1, h2, h3, h4, e1, e2, e3, p1, p2, l1, l2⟩ := proverLayout_facts hX h
  exact ⟨_, _, p, q, v, ⟨h1, h2, h3, h4, e1, e2, e3, p1, p2, l1, l2⟩⟩

theorem label_ne_zero {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {l : Label}
    (ht : ∃ a, layoutAddr spec lay X l = some a ∧ 0 < a) :
    letI : _root_.Host := mkX64HostExt spec lay X hX Lb Rf tp
    addrOf l ≠ 0 := by
  let host : _root_.Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨a, ha, h0⟩ := ht
  have e := layoutAddr_host (Lb := Lb) (Rf := Rf) (tp := tp) hX l a ha
  intro h
  rw [h] at e
  have z : (0 : BitVec 64).toNat = 0 := rfl
  omega

theorem pos_of_any {o : Option Nat} (h : o.any (0 < ·) = true) : ∃ a, o = some a ∧ 0 < a := by
  cases o <;> simp_all

theorem cpu_prove_in : ((proverFunctions ++ proverFunctionsMain).any fun f ↦ decide (f.2 = Prove.CpuProve.code)) = true :=
  List.any_eq_true.2 ⟨_, (by mem_by_index : (Prove.CpuProve.entryLabel, Prove.CpuProve.code) ∈ proverFunctions ++ proverFunctionsMain), decide_eq_true rfl⟩
theorem cpu_execution_in : ((proverFunctions ++ proverFunctionsMain).any fun f ↦ decide (f.2 = Prove.CpuProveExecution.code)) = true :=
  List.any_eq_true.2 ⟨_, (by mem_by_index : (Prove.CpuProveExecution.entryLabel, Prove.CpuProveExecution.code) ∈ proverFunctions ++ proverFunctionsMain), decide_eq_true rfl⟩
theorem pool_closure_in : ((proverFunctions ++ proverFunctionsMain).any fun f ↦ decide (f.2 = Pool.ParallelPoolClosure02.code)) = true :=
  List.any_eq_true.2 ⟨_, (by mem_by_index : (Pool.ParallelPoolClosure02.entryLabel, Pool.ParallelPoolClosure02.code) ∈ proverFunctions ++ proverFunctionsMain), decide_eq_true rfl⟩
theorem stops_in_entries : ∀ l ∈ stopLabels, l ∈ stopEntries := by heavy_decide

theorem mk_file [_root_.Host] {kp ke kl : Nat} (hkp : Placed Prove.CpuProve.code kp) (hke : Placed Prove.CpuProveExecution.code ke)
    (hl : ListPlaced) (hm : MorePlaced) (hb : BuildRunLink) (hs : ∃ szs secs p q v, LayoutSecs szs secs p q v) (hst : LabelsAlone stopLabels)
    (hq : QuietAt (stopLabels.map fun l ↦ Kraken.label! l)) (hkl : Placed Pool.ParallelPoolClosure02.code kl) (h1 : addrOf topologyLabel ≠ 0) (h2 : addrOf poolLabel ≠ 0) : FileFacts kp ke kl :=
  ⟨hkp, hke, hl, hm, hb, hs, hst, hq, hkl, h1, h2⟩

/-- **The linked file's part of the publication**, for a checked layout. -/
theorem file_of_layout (hX : lay.structuralOkExt spec X = true) (hl : proverLayoutOk spec lay X = true)
    {Lb Rf tp} (hs : letI : _root_.Host := mkX64HostExt spec lay X hX Lb Rf tp; LabelsAlone stopLabels)
    (hq : letI : _root_.Host := mkX64HostExt spec lay X hX Lb Rf tp; QuietAt (stopLabels.map fun l ↦ Kraken.label! l))
    (ht : (∃ a, layoutAddr spec lay X topologyLabel = some a ∧ 0 < a) ∧ ∃ a, layoutAddr spec lay X poolLabel = some a ∧ 0 < a) :
    letI : _root_.Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ kp ke kl, FileFacts kp ke kl := by
  let host : _root_.Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨kp, hkp⟩ := find_placed hX hl cpu_prove_in
  obtain ⟨ke, hke⟩ := find_placed hX hl cpu_execution_in
  obtain ⟨kl, hkl⟩ := find_placed hX hl pool_closure_in
  have hp := (proverLayout_facts (Lb := Lb) (Rf := Rf) (tp := tp) hX hl).1
  have hm := (proverLayout_facts (Lb := Lb) (Rf := Rf) (tp := tp) hX hl).2.1
  exact ⟨kp, ke, kl, mk_file hkp hke hp hm (build_link hX hl) (layout_secs hX hl) hs hq hkl (label_ne_zero hX ht.1) (label_ne_zero hX ht.2)⟩

/-- **`LabelsAlone` for all the stop entries**, if the two imported ones have an address in the layout. -/
theorem labelsAlone_stopLabels {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) (hown : ∀ s ∈ lay.rawSectionsExt spec X, ownOk s = true)
    (h : stopsApart spec lay X = true) (hi : ∀ s ∈ importedStops, (layoutAddr spec lay X s).isSome = true) :
    letI : _root_.Host := mkX64HostExt spec lay X hX Lb Rf tp
    LabelsAlone stopLabels := by
  let host : _root_.Host := mkX64HostExt spec lay X hX Lb Rf tp
  refine labelsAlone_of_stopsApart hX hown h fun l hl ↦ ⟨stops_in_entries l hl, ?_⟩
  by_cases hm : l ∈ importedStops
  · exact hi l hm
  · have h1 := List.all_eq_true.mp h l (stops_in_entries l hl)
    cases ha : layoutAddr spec lay X l with
    | some _ => rfl
    | none =>
      rw [ha] at h1
      exact absurd (List.contains_iff_mem.mp h1) hm

end

section
variable {imps wk : List Kraken.Label} {E : List (Kraken.Label × Option Nat)} {lib : List (FlatSec Instr ConstExpr)}

/-- **An import that is not weak has an address in the layout with the library.** -/
theorem imported_isSome {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {B : List (FlatSec Instr ConstExpr)}
    (h : LibAddrs imps wk E lib) (hr : lay.rawSectionsExt spec X = B ++ lib) (hown : ∀ s ∈ lay.rawSectionsExt spec X, ownOk s = true)
    {s : Label} (hs : s ∈ imps) (hnw : s ∉ wk) : (layoutAddr spec lay X s).isSome = true := by
  have hm : s ∈ E.map (·.1) := h.once.mem_iff.mpr hs
  obtain ⟨⟨s', o⟩, he, rfl⟩ := List.mem_map.mp hm
  cases o with
  | none => exact absurd (h.weak _ he).1 hnw
  | some a =>
    have hc := h.here _ a he
    refine layoutAddr_isSome hown (a := a) ?_
    have hc' : codeTab (B ++ lib) = codeTab B ++ codeTab lib := List.flatMap_append
    rw [hr, hc']
    exact List.mem_append_right _ hc


/-- **`FileFacts` for the linked file with the library**: from `LibAddrs` and the facts that the certificate shows of the file. `hownB`: the sections of the file's part agree with themselves; `hst`: the two imported stop entries are imports and not weak;
`htop`: `TOPOLOGY` and `POOL` are off `0` in the file's part; `hne`: no import is either. `hq` speaks of the library's answers, which no file shows: it does not come back from `abort` or `_Unwind_Resume`. -/
theorem file_of_lib {bs : ByteArray} {fs : List FnAt} {ts : List TabAt} {Xs : List (FlatSec Instr ConstExpr)} {k top : Nat}
    {E : List (Kraken.Label × Option Nat)} {lib : List (FlatSec Instr ConstExpr)} {imps wk : List Kraken.Label}
    (F : LinkedFileFacts bs fs ts Xs k top) {Lb Rf tp} (hL : LibraryFacts fs ts Xs E lib) (h : LibAddrs imps wk E lib)
    (hownB : ∀ s ∈ fs.map fnSec ++ (ts.map tabSec ++ Xs), ownOk s = true)
    (hst : ∀ s ∈ importedStops, s ∈ imps ∧ s ∉ wk)
    (htop : (∃ a, layoutAddr (specOf fs ts) (layOf fs ts) Xs topologyLabel = some a ∧ 0 < a) ∧ ∃ a, layoutAddr (specOf fs ts) (layOf fs ts) Xs poolLabel = some a ∧ 0 < a)
    (hne : (∀ i ∈ imps, labelKey i ≠ labelKey topologyLabel) ∧ ∀ i ∈ imps, labelKey i ≠ labelKey poolLabel)
    (hq : letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) hL.choose Lb Rf tp; QuietAt (stopLabels.map fun l ↦ Kraken.label! l)) :
    letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) hL.choose Lb Rf tp
    ∃ kp ke kl, FileFacts kp ke kl := by
  obtain ⟨-, hstops⟩ := hL.choose_spec
  have hr := raw_gap (fs := fs) (ts := ts) (X := Xs) (Y := lib)
  have hr' : (layOf fs ts).rawSectionsExt (specOf fs ts) (Xs ++ lib) = (layOf fs ts).rawSectionsExt (specOf fs ts) Xs ++ lib := by
    rw [hr, raw_secs]
  have hown : ∀ s ∈ (layOf fs ts).rawSectionsExt (specOf fs ts) (Xs ++ lib), ownOk s = true := by
    rw [hr]
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hownB s hs
    · exact h.own s hs
  have hi : ∀ s ∈ importedStops, (layoutAddr (specOf fs ts) (layOf fs ts) (Xs ++ lib) s).isSome = true := fun s hs ↦
    imported_isSome h hr hown (hst s hs).1 (hst s hs).2
  have hl := proverLayoutOk_append (dataSecs_gap (fs := fs) (ts := ts) (X := Xs) (Y := lib)) F.layout.2.1
  have move : ∀ l, (∃ a, layoutAddr (specOf fs ts) (layOf fs ts) Xs l = some a ∧ 0 < a) → (∀ i ∈ imps, labelKey i ≠ labelKey l) →
      ∃ a, layoutAddr (specOf fs ts) (layOf fs ts) (Xs ++ lib) l = some a ∧ 0 < a := fun l ⟨a, ha, h0⟩ hn ↦ by
    have hk := lib_keys_ne h hn
    exact ⟨a, layoutAddr_append (dataSecs_gap (fs := fs) (ts := ts) (X := Xs) (Y := lib)) hr' ha hk.1 hk.2, h0⟩
  exact file_of_layout hL.choose hl (labelsAlone_stopLabels hL.choose hown hstops.1 hi) hq ⟨move _ htop.1 hne.1, move _ htop.2 hne.2⟩

/-- **`LabelsAlone poolEnds` for the linked file with the library**: the three functions of std at which `POOL`'s setup can end are each alone at their address in the host of `Xs ++ lib`. -/
theorem ends_of_lib {fs : List FnAt} {ts : List TabAt} {Xs : List (FlatSec Instr ConstExpr)}
    {E : List (Kraken.Label × Option Nat)} {lib : List (FlatSec Instr ConstExpr)} {imps wk : List Kraken.Label}
    {Lb Rf tp} (hL : LibraryFacts fs ts Xs E lib) (h : LibAddrs imps wk E lib) (hownB : ∀ s ∈ fs.map fnSec ++ (ts.map tabSec ++ Xs), ownOk s = true) :
    letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) hL.choose Lb Rf tp
    LabelsAlone poolEnds := by
  obtain ⟨-, hstops⟩ := hL.choose_spec
  have hr := raw_gap (fs := fs) (ts := ts) (X := Xs) (Y := lib)
  have hown : ∀ s ∈ (layOf fs ts).rawSectionsExt (specOf fs ts) (Xs ++ lib), ownOk s = true := by
    rw [hr]
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hownB s hs
    · exact h.own s hs
  exact labelsAlone_poolEnds hL.choose hown hstops.2.1

/-- A label that the library defines, or an import that is not weak, has an entry in the library. -/
theorem lib_entry {imps wk : List Kraken.Label} {E : List (Kraken.Label × Option Nat)} {lib : List (FlatSec Instr ConstExpr)}
    (h : LibAddrs imps wk E lib) {l : Label} (hl : l ∈ imps) (hw : l ∉ wk ∨ l ∈ secLabels lib) : ∃ a, (labelKey l, a) ∈ codeTab lib := by
  obtain ⟨⟨s', o⟩, he, rfl⟩ := List.mem_map.mp (h.once.mem_iff.mpr hl)
  cases o with
  | none => exact hw.elim (fun hw ↦ absurd (h.weak _ he).1 hw) fun hw ↦ absurd hw (h.weak _ he).2
  | some a => exact ⟨a, h.here _ _ he⟩

/-- **`TopoEndsOff` for the linked file with the library**: no instruction of `cpu::prove` before 67 or of `prove_execution` before 69 is at the address of a function at which `TOPOLOGY`'s setup can end. The two functions of std are alone at their addresses (`topoStd`, apart in the file's part); the requests to the C library are imports that the recording gives an address (`hE`; `statx` is weak, so `LibAddrs` alone does not say so), in the gap, and every label there is a label of the library (`LibClosed`), not a label of these functions (`hno`, a test on the imports). -/
theorem topo_of_lib {fs : List FnAt} {ts : List TabAt} {Xs : List (FlatSec Instr ConstExpr)}
    {E : List (Kraken.Label × Option Nat)} {lib : List (FlatSec Instr ConstExpr)} {imps wk : List Kraken.Label}
    {Lb Rf tp} (hL : LibraryFacts fs ts Xs E lib) (h : LibAddrs imps wk E lib) (hownB : ∀ s ∈ fs.map fnSec ++ (ts.map tabSec ++ Xs), ownOk s = true)
    (hE : ∀ l ∈ topoRequests, ∃ a, (l, some a) ∈ E)
    (hno1 : ProverX64V3Clmul.Execute.ExecOnce.noLabels Prove.CpuProve.code (topoStd ++ imps) = true)
    (hno2 : ProverX64V3Clmul.Execute.ExecOnce.noLabels Prove.CpuProveExecution.code (topoStd ++ imps) = true) :
    letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) hL.choose Lb Rf tp
    ∀ {kp ke : Nat}, Placed Prove.CpuProve.code kp → Placed Prove.CpuProveExecution.code ke →
      ProverX64V3Clmul.Execute.ExecOnce.TopoEndsOff kp ke := by
  let host : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) hL.choose Lb Rf tp
  obtain ⟨-, -, -, hT, hC⟩ := hL.choose_spec
  have hr := raw_gap (fs := fs) (ts := ts) (X := Xs) (Y := lib)
  have hr' : (layOf fs ts).rawSectionsExt (specOf fs ts) (Xs ++ lib) = (layOf fs ts).rawSectionsExt (specOf fs ts) Xs ++ lib := by
    rw [hr, raw_secs]
  have hown : ∀ s ∈ (layOf fs ts).rawSectionsExt (specOf fs ts) (Xs ++ lib), ownOk s = true := by
    rw [hr]
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hownB s hs
    · exact h.own s hs
  have hsome : ∀ l ∈ secLabels lib, (layoutAddr (specOf fs ts) (layOf fs ts) (Xs ++ lib) l).isSome = true := fun l hl ↦ by
    obtain ⟨a, ha⟩ := lib_entry h (h.known l hl) (Or.inr hl)
    refine layoutAddr_isSome hown (a := a) ?_
    have hc' : codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) Xs ++ lib) = codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) Xs) ++ codeTab lib := List.flatMap_append
    rw [hr', hc']
    exact List.mem_append_right _ ha
  have hA : LabelsAlone topoStd := by
    refine labelsAlone_of_apart hL.choose hown hT fun l hl ↦ ⟨hl, ?_⟩
    have h1 := List.all_eq_true.mp hT l hl
    cases ha : layoutAddr (specOf fs ts) (layOf fs ts) (Xs ++ lib) l with
    | some _ => rfl
    | none =>
      rw [ha] at h1
      exact absurd h1 (by simp)
  have hB : LabelsAlone (secLabels lib) := labelsAlone_of_closed hL.choose hown hsome hC
  have hsub : ∀ l ∈ ProverX64V3Clmul.Execute.ExecOnce.topoEndLabels, l ∈ topoStd ++ secLabels lib := fun l hl ↦ by
    rcases List.mem_append.mp hl with hl | hl
    · exact List.mem_append_left _ hl
    · refine List.mem_append_right _ ?_
      obtain ⟨a, hEa⟩ := hE l hl
      have ha := h.here _ _ hEa
      obtain ⟨⟨l', hl', e1⟩, -⟩ := codeTab_entry h.own ha
      exact labelKey_inj e1 ▸ hl'
  have hmono : ∀ {F : List Directive}, ProverX64V3Clmul.Execute.ExecOnce.noLabels F (topoStd ++ imps) = true →
      ProverX64V3Clmul.Execute.ExecOnce.noLabels F (topoStd ++ secLabels lib) = true := fun {F} hF ↦
    ProverX64V3Clmul.Execute.ExecOnce.noLabels_mono hF fun l hl ↦ (List.mem_append.mp hl).elim (List.mem_append_left _)
      fun hl ↦ List.mem_append_right _ (h.known l hl)
  exact fun {kp ke} hkp hke ↦ ProverX64V3Clmul.Execute.ExecOnce.topoEndsOff_of (hA.append hB) hsub hkp hke (hmono hno1) (hmono hno2)

end

end Frozen.P08
