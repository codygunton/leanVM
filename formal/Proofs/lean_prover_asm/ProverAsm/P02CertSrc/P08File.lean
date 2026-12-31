import ProverAsm.P02CertSrc.P02Fixed
import ProverAsm.Runtime.X64.ProverLayout
import ProverX64V3Clmul.Shim.P08.PublicationFirst
import ProverAsm.Heavy

/-!
# P.08's `file`, from the linked-file facts

`file_of_facts`: the structure `FileFacts kp ke kl` of the publication (`Frozen.P08`), in the host of the layout, from `LinkedFileFacts` (its field `layout` has main's `proverLayoutOk`) and two premises that no field gives yet:
`LabelsAlone stopLabels`, and the addresses of `TOPOLOGY` and `POOL` off `0` (a kernel test on the layout's table).

`proverLayout_facts` gives the functions placed, `LinkedFacts` (`build`, `path`) and the body of `LayoutSecs`. The two entry functions and the pool's closure are found in the two lists of pinned functions.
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

variable {bs : ByteArray} {fs : List FnAt} {ts : List TabAt} {Xs : List (FlatSec Instr ConstExpr)} {k top : Nat}

theorem find_placed (hX : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true) (h : proverLayoutOk (specOf fs ts) (layOf fs ts) Xs = true) {code}
    (hc : ((proverFunctions ++ proverFunctionsMore).any fun f ↦ decide (f.2 = code)) = true) :
    letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX
    ∃ k, NativeRustcX64.Placed code k := by
  let host : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX
  obtain ⟨hl, hm, -⟩ := proverLayout_facts hX h
  obtain ⟨f, hf, e⟩ := List.any_eq_true.mp hc
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨k, hk⟩ := hl f hf
    exact ⟨k, of_decide_eq_true e ▸ hk⟩
  · obtain ⟨k, hk⟩ := hm f hf
    exact ⟨k, of_decide_eq_true e ▸ hk⟩

theorem build_link (hX : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true) (h : proverLayoutOk (specOf fs ts) (layOf fs ts) Xs = true) :
    letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX
    BuildRunLink := by
  let host : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX
  obtain ⟨-, -, hlf, -⟩ := proverLayout_facts hX h
  exact ⟨hlf.build, hlf.path⟩

theorem layout_secs (hX : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true) (h : proverLayoutOk (specOf fs ts) (layOf fs ts) Xs = true) :
    letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX
    ∃ szs secs p q v, LayoutSecs szs secs p q v := by
  let host : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX
  obtain ⟨-, -, -, p, q, v, h1, h2, h3, h4, e1, e2, e3, p1, p2, l1, l2⟩ := proverLayout_facts hX h
  exact ⟨_, _, p, q, v, ⟨h1, h2, h3, h4, e1, e2, e3, p1, p2, l1, l2⟩⟩

theorem label_ne_zero (hX : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true) {l : Label}
    (ht : ∃ a, layoutAddr (specOf fs ts) (layOf fs ts) Xs l = some a ∧ 0 < a) :
    letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX
    addrOf l ≠ 0 := by
  let host : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX
  obtain ⟨a, ha, h0⟩ := ht
  have e : addrOf l = BitVec.ofNat 64 a := congrArg Int64.toBitVec (Kraken.Labels.label!_of_label? (label_of_layout hX l a ha))
  rw [e]
  intro h
  have := congrArg BitVec.toNat h
  have lt := (layoutAddr_at ha).2
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt] at this
  have z : (0 : BitVec 64).toNat = 0 := rfl
  omega

theorem cpu_prove_in : ((proverFunctions ++ proverFunctionsMore).any fun f ↦ decide (f.2 = Prove.CpuProve.code)) = true := by decide +kernel
theorem cpu_execution_in : ((proverFunctions ++ proverFunctionsMore).any fun f ↦ decide (f.2 = Prove.CpuProveExecution.code)) = true := by decide +kernel
theorem pool_closure_in : ((proverFunctions ++ proverFunctionsMore).any fun f ↦ decide (f.2 = Pool.ParallelPoolClosure02.code)) = true := by decide +kernel

theorem mk_file [_root_.Host] {kp ke kl : Nat} (hkp : Placed Prove.CpuProve.code kp) (hke : Placed Prove.CpuProveExecution.code ke)
    (hl : ListPlaced) (hm : MorePlaced) (hb : BuildRunLink) (hs : ∃ szs secs p q v, LayoutSecs szs secs p q v) (hst : LabelsAlone stopLabels)
    (hkl : Placed Pool.ParallelPoolClosure02.code kl) (h1 : addrOf topologyLabel ≠ 0) (h2 : addrOf poolLabel ≠ 0) : FileFacts kp ke kl :=
  ⟨hkp, hke, hl, hm, hb, hs, hst, hkl, h1, h2⟩

theorem pos_of_any {o : Option Nat} (h : o.any (0 < ·) = true) : ∃ a, o = some a ∧ 0 < a := by
  cases o <;> simp_all

/-- **The linked file's part of the publication.** -/
theorem file_of_facts (F : LinkedFileFacts bs fs ts Xs k top) (hX : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true)
    (hs : letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX; LabelsAlone stopLabels)
    (ht : (∃ a, layoutAddr (specOf fs ts) (layOf fs ts) Xs topologyLabel = some a ∧ 0 < a) ∧ ∃ a, layoutAddr (specOf fs ts) (layOf fs ts) Xs poolLabel = some a ∧ 0 < a) :
    letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX
    ∃ kp ke kl, FileFacts kp ke kl := by
  let host : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX
  have hl := F.layout.2.1
  obtain ⟨kp, hkp⟩ := find_placed hX hl cpu_prove_in
  obtain ⟨ke, hke⟩ := find_placed hX hl cpu_execution_in
  obtain ⟨kl, hkl⟩ := find_placed hX hl pool_closure_in
  have hp := (proverLayout_facts hX hl).1
  have hm := (proverLayout_facts hX hl).2.1
  exact ⟨kp, ke, kl, mk_file hkp hke hp hm (build_link hX hl) (layout_secs hX hl) hs hkl (label_ne_zero hX ht.1) (label_ne_zero hX ht.2)⟩

end Frozen.P08
