import ProverAsm.Wave0.Instance
import ProverAsm.Wave0.Compose

/-!
# P.02 and P.03 joined over one frozen `Host`

- `executeTable_noWrap`: `P03_of`'s premise that `TABLE` does not wrap around under the load bias, from two numbers.
- `P03_of_checks`: P.02's two executed checks in place of `P02`.
- `P03_of_runs`: the executed `instanceCheck` in place of `LinkedRuntimeInstance` too, for a file that needs no exempted
  name. The pinned spec's `proverExtern` refuses that check for every file with stripped assembler locals (H4), so for
  such a file this theorem says nothing yet.
-/

namespace Wave0.Join

open NativeRustcX64 NativeRustcX64.BinaryBridge NativeRustc.Binary.Elf64 NativeRustc.ElfWitness
open ProverAsm.Runtime ProverAsm.Statement.X64 ProverAsm.Statement Wave0.Host Wave0.LoadBind Wave0.Instance W0P02

variable {bs : ByteArray} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- `TABLE` ends below `2 ^ 32` in the file: an executed check of the layout. -/
def tableLow (lay : X64ElfLayout) : Bool :=
  (pinnedSpec.dataSecs.zip lay.dataAddrs).all fun t => t.1.1 != ExecuteTableLabel || decide (t.2 + 664 ≤ 2 ^ 32)

/-- **`hwrap`**: from `tableLow` and a load bias in the lower half of the addresses, where Linux puts a program. The second
is read off the captured map of the process. -/
theorem executeTable_noWrap (hX : lay.structuralOkExt pinnedSpec X = true) (ht : tableLow lay = true) {base : Nat}
    (hb : base < 2 ^ 63) :
    letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
    base + (addrOf ExecuteTableLabel).toNat + 664 ≤ 2 ^ 64 := by
  let _ : _root_.Host := mkX64HostExt pinnedSpec lay X hX
  obtain ⟨t, htm, hl⟩ := List.mem_map.mp dlogTable_mem
  have hlen := (layout_lengths hX).2
  rw [spec_dataSecs] at hlen
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp htm
  have hz := mem_zip_getD hj hlen
  have h := List.all_eq_true.mp ht _ (by rw [show pinnedSpec.dataSecs = proverData from spec_dataSecs]; exact hz)
  have hl : proverData[j].1 = ExecuteTableLabel := hl
  simp only [hl, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at h
  have hlab := structuralOkExt_data hX
  rw [show pinnedSpec.dataSecs = proverData from spec_dataSecs] at hlab
  have e : (addrOf ExecuteTableLabel).toNat = lay.dataAddrs.getD j 0 := by
    unfold addrOf
    rw [← hl, hlab j hj]
    exact Nat.mod_eq_of_lt (by omega)
  omega

/-- The thread-locals that the contracts name, and their sizes (`tlsCellOffs` by labels). -/
def tlsCells : List (Label × Nat) :=
  [(scratchDtpoffLabel, scratchCellBytes), (workerIdDtpoffLabel, 8), (inTaskDtpoffLabel, 1), (keysDtpoffLabel, keysBytes),
    (spawnHooksDtpoffLabel, 16)]

/-- Their windows in the layout do not overlap or wrap around: an executed check, since the checker does not compare the
thread-locals' ranges. -/
def tlsCellsCheck (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) : Bool :=
  let at' := fun c : Label × Nat => headAddr (lay.rawSectionsExt pinnedSpec X) c.1
  tlsCells.all (fun c => (at' c).any fun v => decide (v + c.2 ≤ 2 ^ 64)) &&
    decide (tlsCells.Pairwise fun a b => ∀ v ∈ at' a, ∀ w ∈ at' b, v + a.2 ≤ w ∨ w + b.2 ≤ v)

/-- **`ImageSectionsApart` from acceptance and the check of the thread-locals.** -/
theorem imageSectionsApart_of_checks (hok : verifyX64Elf pinnedSpec bs lay = .ok ())
    (hX : lay.structuralOkExt pinnedSpec X = true) (h : tlsCellsCheck lay X = true) :
    letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
    ImageSectionsApart := by
  let _ : _root_.Host := mkX64HostExt pinnedSpec lay X hX
  simp only [tlsCellsCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hat : ∀ c ∈ tlsCells, ∃ v, headAddr (lay.rawSectionsExt pinnedSpec X) c.1 = some v ∧ v + c.2 ≤ 2 ^ 64 ∧
      (c.2 ≠ 0 → (addrOf c.1).toNat = v) := fun c hc => by
    obtain ⟨v, hv, hb⟩ := of_any (h1 c hc)
    have hb : v + c.2 ≤ 2 ^ 64 := by simpa using hb
    refine ⟨v, hv, hb, fun hn => ?_⟩
    unfold addrOf
    rw [Kraken.Labels.label!_of_label? (label?_of_headAddr hX hv)]
    exact Nat.mod_eq_of_lt (by omega)
  have hsz : ∀ c ∈ tlsCells, c.2 ≠ 0 := by decide +kernel
  refine imageSectionsApart hok hX ?_
  rw [show tlsCellOffs = tlsCells.map fun c => (addrOf c.1, c.2) from rfl, List.pairwise_map]
  refine h2.imp_of_mem fun {a b} ha hb hab p hp => ?_
  obtain ⟨v, hv, bv, ev⟩ := hat a ha
  obtain ⟨w, hw, bw, ew⟩ := hat b hb
  have ev := ev (hsz a ha)
  have ew := ew (hsz b hb)
  refine not_both (a := addrOf a.1) (b := addrOf b.1) (n := a.2) (m := b.2) ?_ ?_ ?_ hp
  · unfold NoWrap
    omega
  · unfold NoWrap
    omega
  · unfold Apart
    rw [ev, ew]
    exact hab v hv w hw

/-- **P.03 from P.02's two executed checks and P.03's own suppliers.** -/
theorem P03_of_checks {e : Entry} {calls : Entry → CallSite} {hX : lay.structuralOkExt pinnedSpec X = true}
    {run : LoadedRun} {S n : Nat} {rt : Runtime} {σ : RtState} {L : ScratchList} {M Lv R : BitVec 64 → Prop}
    {buf : BitVec 64} {cap : Nat}
    (hacc : checkLinkedElfX64 pinnedSpec bs [] (foldRodata := true) = .ok lay) (hc : p02Check bs lay calls = true)
    (himg : ∃ elf : File, NativeRustc.Binary.Elf64.parse bs = .ok elf ∧
      run.image.bytes.data = bs.data ∧ run.image.header = elf.ehdr ∧ run.image.phdrs = elf.phdrs)
    (hi : LinkedRuntimeInstance bs lay X hX run.image.base run.bound)
    (ht : tableLow lay = true) (hb : run.image.base < 2 ^ 63) {cell : BitVec 64} {off : Nat} {m : MachineData} :
    letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
    Observed e bs lay calls run →
    Contracts rt S (BitVec.ofNat 64 (modelAddr run.image.base run.fsBase.toNat)) cell off →
    ModelMem bs lay (calls e).pc run σ m →
    EntryImg (BitVec.ofNat 64 (modelAddr run.image.base run.fsBase.toNat))
      (hostWorkerCell (BitVec.ofNat 64 (modelAddr run.image.base run.fsBase.toNat))) hostScratchOff L M Lv n e.unit R
      buf cap σ m →
    P03 e bs lay calls X hX run S n rt σ L M Lv R buf cap :=
  fun o hC hm hE => P03_of (p02_of_checks hacc hc hX) himg hi o (executeTable_noWrap hX ht hb) hC hm hE

/-- **P.03 from three executed checks**, the extension's instance among them, and the process's suppliers. -/
theorem P03_of_runs {e : Entry} {calls : Entry → CallSite} {hX : lay.structuralOkExt pinnedSpec X = true}
    {run : LoadedRun} {S n : Nat} {rt : Runtime} {σ : RtState} {L : ScratchList} {M Lv R : BitVec 64 → Prop}
    {buf : BitVec 64} {cap : Nat} {elf : File}
    (hacc : checkLinkedElfX64 pinnedSpec bs [] (foldRodata := true) = .ok lay) (hc : p02Check bs lay calls = true)
    (hp : NativeRustc.Binary.Elf64.parse bs = .ok elf) (hby : run.image.bytes.data = bs.data)
    (hh : run.image.header = elf.ehdr) (hph : run.image.phdrs = elf.phdrs)
    (hi : instanceCheck [] elf lay X run.image.base run.bound = true)
    (ht : tableLow lay = true) (hb : run.image.base < 2 ^ 63) {cell : BitVec 64} {off : Nat} {m : MachineData} :
    letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
    Observed e bs lay calls run →
    Contracts rt S (BitVec.ofNat 64 (modelAddr run.image.base run.fsBase.toNat)) cell off →
    ModelMem bs lay (calls e).pc run σ m →
    EntryImg (BitVec.ofNat 64 (modelAddr run.image.base run.fsBase.toNat))
      (hostWorkerCell (BitVec.ofNat 64 (modelAddr run.image.base run.fsBase.toNat))) hostScratchOff L M Lv n e.unit R
      buf cap σ m →
    P03 e bs lay calls X hX run S n rt σ L M Lv R buf cap :=
  P03_of_checks hacc hc ⟨elf, hp, hby, hh, hph⟩
    (linkedRuntimeInstance_of_check (checkLinkedElfX64_verify hacc) hp hX hi) ht hb

#print axioms P03_of_checks
#print axioms P03_of_runs
#print axioms imageSectionsApart_of_checks

end Wave0.Join
