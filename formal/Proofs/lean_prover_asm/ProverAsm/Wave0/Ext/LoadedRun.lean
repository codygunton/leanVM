import ProverAsm.Wave0.Instance
import ProverAsm.Placement
import ProverAsm.Wave0.Ext.Loaded
import ProverAsm.Wave0.Ext.NoStep
import ProverAsm.Wave0.Ext.PilotCall

/-!
# One process at its loaded addresses, and the pilot there (a held proposal, untrusted)

`LoadedInstance`: the checked file, its accepted layout and one load. The first two fields are at the link-time addresses,
as today. `check` is an executed check of the moved layout. `LoaderWords` is what the loader wrote: an observation of the
process, no consequence of the check.
-/

namespace Wave0.External

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host Wave0.Instance

/-- The sections at the loaded addresses. -/
def loadedSecs (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) (bias : Nat) (loaded : Label → Option Nat) :
    List (FlatSec Instr ConstExpr) :=
  (loadLay lay bias).rawSectionsExt proverX64ElfSpec (X.map (loadSec loaded bias))

/-- **The check of the moved layout**: nothing wraps around; the sections with the same sizes are apart and in order; each
loader symbol's label is at the ACTUAL address that the loader bound (`0` for a weak one without a definition); each GOT
label is at the file's slot plus the bias; no code of the image is at a runtime function's address. -/
def loadedCheck (elf : File) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) (bias : Nat)
    (loaded : Label → Option Nat) : Bool :=
  loadOk lay bias && (loadLay lay bias).structuralOkExt proverX64ElfSpec (X.map (loadSec loaded bias)) &&
    proverLoaderSyms.all (fun l => headAddr (loadedSecs lay X bias loaded) l == some ((loaded l).getD 0)) &&
    proverGotSyms.all (fun l => (slotOf elf l).any fun s =>
      headAddr (loadedSecs lay X bias loaded) (gotLabel l) == some (s + bias)) &&
    runtimeSyms.all fun l => noCodeAt (loadedSecs lay X bias loaded) l

/-- **One load of the checked file.** -/
structure LoadedInstance (bs : ByteArray) (elf : File) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr))
    (hX : lay.structuralOkExt proverX64ElfSpec X = true) (bias : Nat) (loaded : Label → Option Nat) : Prop where
  accepted : verifyX64Elf proverX64ElfSpec bs lay = .ok ()
  parsed : NativeRustc.Binary.Elf64.parse bs = .ok elf
  linked : LinkedRuntimeInstance bs lay X hX bias loaded
  check : loadedCheck elf lay X bias loaded = true

/-- **The words that the loader wrote**, in the memory `m` at the loaded addresses: each slot holds the actual address of
its function. A relocated word of a table holds its target's link-time address plus the bias, which is its label here
(`loaded_codeLabel`), so `ImageData` states it with no translation. -/
def LoaderWords (elf : File) (bias : Nat) (loaded : Label → Option Nat) (d : DataMem) : Prop :=
  ∀ l ∈ proverGotSyms, ∃ s, slotOf elf l = some s ∧ WordAt d (BitVec.ofNat 64 (s + bias)) 8 ((loaded l).getD 0)

section
variable {bs : ByteArray} {elf : File} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}
  {hX : lay.structuralOkExt proverX64ElfSpec X = true} {bias : Nat} {loaded : Label → Option Nat}

theorem LoadedInstance.placed (h : LoadedInstance bs elf lay X hX bias loaded) :
    (loadLay lay bias).structuralOkExt proverX64ElfSpec (X.map (loadSec loaded bias)) = true := by
  have h := h.check
  simp only [loadedCheck, Bool.and_eq_true] at h
  exact h.1.1.1.2

/-- **The host of the model**: the checked code at the addresses where the process has it. -/
@[reducible] def LoadedInstance.host (h : LoadedInstance bs elf lay X hX bias loaded) : _root_.Host :=
  mkX64HostExt proverX64ElfSpec (loadLay lay bias) (X.map (loadSec loaded bias)) h.placed

theorem LoadedInstance.places (h : LoadedInstance bs elf lay X hX bias loaded) :
    letI : _root_.Host := h.host
    AllPlaced ∧ LinkedPlaces := by
  have hb := h.check
  simp only [loadedCheck, Bool.and_eq_true] at hb
  exact ⟨allPlaced_loaded h.placed, linkedPlaces_loaded h.accepted hX h.placed hb.1.1.1.1⟩

/-- **A loader symbol's label is the address that the loader bound**, with no bias. -/
theorem LoadedInstance.sym (h : LoadedInstance bs elf lay X hX bias loaded) {l : Label} (hl : l ∈ proverLoaderSyms) :
    letI : _root_.Host := h.host
    Kraken.Labels.label? l = some (Int64.ofNat ((loaded l).getD 0)) := by
  have hb := h.check
  simp only [loadedCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hb
  exact label?_of_headAddr h.placed (hb.1.1.2 l hl)

/-- **The slot that the code reads holds its function's label**, from the loader's actual words. -/
theorem LoadedInstance.slot (h : LoadedInstance bs elf lay X hX bias loaded) (hlt : ∀ l a, loaded l = some a → a < 2 ^ 64)
    {d : DataMem} (hw : LoaderWords elf bias loaded d) {l : Label} (hl : l ∈ proverGotSyms) :
    letI : _root_.Host := h.host
    WordAt d (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat := by
  let _ : _root_.Host := h.host
  have hb := h.check
  simp only [loadedCheck, Bool.and_eq_true, List.all_eq_true] at hb
  have hs := hb.1.2 l hl
  obtain ⟨s, e, hw⟩ := hw l hl
  rw [e, Option.any_some, beq_iff_eq] at hs
  have hv : (loaded l).getD 0 < 2 ^ 64 := by
    cases e : loaded l with
    | none => exact Nat.two_pow_pos _
    | some a => exact hlt l a e
  unfold gotAddr
  rw [Kraken.Labels.label!_of_label? (label?_of_headAddr h.placed hs),
    Kraken.Labels.label!_of_label? (h.sym (List.mem_append_left _ (List.mem_append_left _ hl)))]
  have e2 : (Int64.ofNat ((loaded l).getD 0)).toBitVec.toNat = (loaded l).getD 0 := by
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  rw [e2]
  exact hw

/-- **A word that the loader relocated**: the file gives the link-time address `v` of the code label `l`, and the loader
wrote `v + bias`. That is `l`'s address on this host. -/
theorem LoadedInstance.relocated (h : LoadedInstance bs elf lay X hX bias loaded) {f : String × Program}
    (hf : f ∈ proverFunctions) {l : Label} (hl : (.label l : Directive) ∈ f.2) {v : Nat} (hv : v < 2 ^ 32)
    (hlink : @Kraken.Labels.label! (@instLabelsOfHost (mkX64HostExt proverX64ElfSpec lay X hX)) l = Int64.ofNat v)
    {d : DataMem} {a : BitVec 64} (hw : WordAt d a 8 (v + bias)) :
    letI : _root_.Host := h.host
    WordAt d a 8 (Kraken.label! l).toBitVec.toNat := by
  have hb := h.check
  simp only [loadedCheck, loadOk, Bool.and_eq_true, decide_eq_true_eq] at hb
  have hbias := hb.1.1.1.1.1.2
  have e := loaded_codeLabel hX h.placed hf hl
  rw [hlink, ← ofNat_shift] at e
  show WordAt d a 8 (@Kraken.Labels.label! (@instLabelsOfHost h.host) l).toBitVec.toNat
  rw [e, Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hw

theorem table_syms [Kraken.Labels] {rt : Runtime} {S0 : Nat} {e : BitVec 64} {l : Label} {c : Promise}
    (h : RuntimeTable rt S0 e l c) : l ∈ runtimeSyms ∧ l ∈ proverLoaderSyms := by
  cases h <;> decide

/-- **The bindings are bound**, for a table of loader symbols, each bound once by `run`. -/
theorem LoadedInstance.bound {run : LoadedRun} (h : LoadedInstance bs elf lay X hX bias run.bound) :
    letI : _root_.Host := h.host
    ∀ {E : Table}, (∀ l c, E l c → l ∈ proverLoaderSyms ∧ (run.bound l).isSome) →
      (run.bindings.Pairwise fun b b' => b.sym ≠ b'.sym) → Bound run E := by
  let _ : _root_.Host := h.host
  intro E hE hu
  refine ⟨fun l c hc => ?_, fun b hb ⟨c, hc⟩ => ?_⟩
  · obtain ⟨-, h⟩ := hE l c hc
    unfold LoadedRun.bound at h
    rw [Option.isSome_map] at h
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
    exact ⟨b, List.mem_of_find?_eq_some hb, by simpa using List.find?_some hb⟩
  · rw [h.sym (hE _ c hc).1]
    have key : ∀ bs : List Binding, bs.Pairwise (fun b b' => b.sym ≠ b'.sym) → b ∈ bs →
        bs.find? (·.sym == b.sym) = some b := by
      intro bs
      induction bs with
      | nil => intro _ h; cases h
      | cons x xs ih =>
        intro hp hm
        obtain ⟨hx, hp⟩ := List.pairwise_cons.mp hp
        rcases List.mem_cons.mp hm with rfl | hm
        · simp
        · rw [List.find?_cons_of_neg (by simpa using hx b hm)]
          exact ih hp hm
    unfold LoadedRun.bound
    rw [key _ hu hb]
    rfl

/-- **No function's own code is at an entry of the table.** -/
theorem LoadedInstance.clear (h : LoadedInstance bs elf lay X hX bias loaded) :
    letI : _root_.Host := h.host
    ∀ {rt S0 e} (k n), Clear (RuntimeTable rt S0 e) k n := by
  let _ : _root_.Host := h.host
  intro rt S0 e k n
  have hb := h.check
  simp only [loadedCheck, Bool.and_eq_true, List.all_eq_true] at hb
  refine clear_of_noCode (fun pc c ⟨l, h', ha⟩ d P hs => ?_) k n
  rw [← Kraken.Labels.label!_of_label? ha] at hs
  exact noStep_at h.placed (hb.2 l (table_syms h').1) d P hs

/-- **The pilot at the loaded addresses**: the drop of a `BitFold`, at its place in the checked file, over the new step. Its
only premise on the host is the instance. -/
theorem drop_loaded (h : LoadedInstance bs elf lay X hX bias loaded) :
    letI : _root_.Host := h.host
    ∀ {rt S0 S}, S0 ≤ S → ∀ {e tb v1 v2} (σ), Sym.Cfg.SpecR (stepX (RuntimeTable rt S0 e) tb fun _ => False)
      (Kraken.label! ProverX64V3Clmul.Field.BitFoldBitFoldBitFold.entryLabel)
      (ProverX64V3Clmul.BitFold.Drop.DropPre rt S σ v1 v2) (ProverX64V3Clmul.BitFold.Drop.DropPost rt S σ v1 v2) := by
  let _ : _root_.Host := h.host
  intro rt S0 S hS e tb v1 v2 σ
  obtain ⟨k, hp⟩ := ProverAsm.Placement.Field.placed_of_BitFoldBitFoldBitFold h.places.1
  exact ProverX64V3Clmul.BitFold.Drop.Ext.drop_stepX hp hS (h.clear k _) (by rw [h.sym (by decide)]; rfl) σ

/-- **The pilot in the deployed process**: from the function's entry there is an admitted execution, and every one returns,
with the postcondition. The premises left are on the process: `Quiet`, `ImageRuns`, `SitesRun`, `LibTotal`, `SomeRun`. -/
theorem drop_process {run : LoadedRun} (h : LoadedInstance bs elf lay X hX bias run.bound)
    (hu : run.bindings.Pairwise fun b b' => b.sym ≠ b'.sym) (hall : ∀ l ∈ runtimeSyms, (run.bound l).isSome) :
    letI : _root_.Host := h.host
    ∀ {rt S0 S}, S0 ≤ S → ∀ {e tb v1 v2} (σ) {Y : System} {Good : Y.State → Prop}, Quiet Y Good →
      ImageRuns Y Good (RuntimeTable rt S0 e) → SitesRun Y Good (RuntimeTable rt S0 e) tb →
      (∀ pc next, Site pc next → next = pc + 12) → LibTotal Y Good run (RuntimeTable rt S0 e) →
      SomeRun Y Good → ∀ {p}, Good p →
      (Y.view p).pc = Kraken.label! ProverX64V3Clmul.Field.BitFoldBitFoldBitFold.entryLabel →
      ProverX64V3Clmul.BitFold.Drop.DropPre rt S σ v1 v2 (Y.view p).data →
      Y.Sure p fun ρ n => Good (ρ n) ∧ (Y.view (ρ n)).pc = retOf (Y.view p).data ∧
        rspOf (Y.view (ρ n)).data = rspOf (Y.view p).data + 8#64 ∧
        ProverX64V3Clmul.BitFold.Drop.DropPost rt S σ v1 v2 (Y.view p).data (Y.view (ρ n)).data := by
  let _ : _root_.Host := h.host
  intro rt S0 S hS e tb v1 v2 σ Y Good hQ hI hT hlen hL hR p hg hpc hm
  obtain ⟨k, hp⟩ := ProverAsm.Placement.Field.placed_of_BitFoldBitFoldBitFold h.places.1
  exact ProverX64V3Clmul.BitFold.Drop.Ext.drop_deployed hp hS (h.clear k _) σ
    (h.bound (fun l c hc => ⟨(table_syms hc).2, hall l (table_syms hc).1⟩) hu) hQ hI hT hlen hL hR hg hpc hm

end

end Wave0.External
