module

public import ProverAsm.CommitLink
public import ProverAsm.Contract.Prove.ProveStatics
public import ProverX64V3Clmul.Execute.ExecOnce.EntryLink

/-!
# Who gives `ImageOpen` and the empty regions' place

`ImageOpen` holds the facts about the image that no premise of the end statements gives. Here they are in two parts:

* `LinkFacts`: facts of the linked file. `linkFacts_of_layout` proves all of them on the host of a layout that passes
  the structural check and five decidable checks of the layout alone: `lowOk`, `relroPlaceOk` for the assembly's
  alignments and for the slice tables' (`sliceAlign`), `floorOk`, `rodataAlignOk`. `verifyX64Elf` makes only the
  structural one, so a use takes the five beside the acceptance.
* `HostFacts`: what the layout does not place, so its host does not give it. A linked file has no `tls_index` (the
  linker relaxes the accesses) and not the C library: whoever builds the host gives these.

`imageOpen_of` puts them together. The other lemmas serve a callee's clauses at `prove_execution`'s call:

* `ProveStatics.empty_apart`: a region of no byte is apart from the read-only data (`hrw0` of `ProveStatics.ro`), if its
  address is low (an empty buffer's dangling address), at a live block or on the stack;
* `ProveStatics.withInTask`, `ProveStatics.tables_off_inTask`: the read-only data, and so each callee's tables, hold no
  byte of `IN_TASK`'s.
-/

namespace NativeRustcX64.BinaryBridge

open Kraken NativeRustc.ElfWitness NativeRustcX64

@[expose] public section

/-- **Every read-only table, relocated table and static of the layout is at `k` or above**, below `2 ^ 63`. -/
def X64ElfLayout.floorOk (lay : X64ElfLayout) (k : Nat) : Bool :=
  (lay.rodataAddrs ++ lay.relroAddrs ++ lay.dataAddrs).all fun a ↦ decide (k ≤ a ∧ a < 2 ^ 63)

/-- **The read-only tables of the labels `ls` are at multiples of `n`.** -/
def X64ElfLayout.rodataAlignOk (spec : X64ElfSpec) (lay : X64ElfLayout) (ls : List _root_.Label) (n : Nat) : Bool :=
  (List.range spec.rodataSecs.length).all fun j ↦
    decide ((spec.rodataSecs.getD j ("", [])).1 ∈ ls → lay.rodataAddrs.getD j 0 % n = 0)

end

public section

theorem getD_mem {as : List Nat} {j : Nat} (h : j < as.length) : as.getD j 0 ∈ as := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem X64ElfLayout.structuralOk_lengths {spec : X64ElfSpec} {lay : X64ElfLayout}
    (hst : lay.structuralOk spec = true) : lay.rodataAddrs.length = spec.rodataSecs.length ∧
      lay.relroAddrs.length = spec.relroSecs.length ∧ lay.dataAddrs.length = spec.dataSecs.length := by
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨⟨⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, _⟩, _⟩, _⟩ := hst
  exact ⟨h1, h2, h3⟩

/-- An address of a layout that passes `floorOk`, as its label's. -/
theorem X64ElfLayout.floorOk_addr {lay : X64ElfLayout} {k a : Nat} (hfl : lay.floorOk k = true)
    (ha : a ∈ lay.rodataAddrs ++ lay.relroAddrs ++ lay.dataAddrs) : k ≤ (Int64.ofNat a).toBitVec.toNat := by
  have h := of_decide_eq_true (List.all_eq_true.mp hfl a ha)
  rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact h.1

end

end NativeRustcX64.BinaryBridge

namespace ProverAsm.Contract.Prove

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.X64
open ProverX64V3Clmul.Execute.ExecOnce (RelroNear RelroPlaced relroNear_of_layout relroPlaced_of_layout)
open ProverAsm.Bus.X64.LayoutTables (strRefs)
open ProverAsm.Bus.X64.LayoutOf.StackOffsets (poolWords labelAddr)

@[expose] public section

/-- No dangling address of an empty buffer is above this: Rust's is the element's alignment, at most `128` here. -/
def emptyCeil : Nat := 128

/-- **The image is at `emptyCeil` or above.** -/
def ImageFloor [Kraken.Labels] : Prop := ∀ r ∈ imageRegions, emptyCeil ≤ r.1.toNat

/-- The slice tables' alignment, for `relroPlaceOk`. -/
def sliceAlign (l : Label) : Nat := if l ∈ sliceLabels then 8 else 1

/-- **The part of `ImageOpen` that the linked file decides**, and the floor of its sections (`linkFacts_of_layout`). -/
structure LinkFacts [Kraken.Labels] : Prop where
  relro : RelroApart
  rc : RcOffTables
  near : RelroNear
  placed : RelroPlaced
  pools : ∀ p ∈ poolWords, (labelAddr p.1).toNat % 8 = 0
  slices : ∀ l ∈ sliceLabels, (addrOf l).toNat % 8 = 0
  headEnd : (addrOf ProverAsm.Statement.Bus.keccakHeadLabel).toNat +
    16 * (strRefs ProverAsm.Statement.Bus.keccakHeadNames).length < 2 ^ 64
  floor : ∀ r ∈ tableRegions proverRodata ++ relroRegions proverRelro ++ relroRegions proverData,
    emptyCeil ≤ r.1.toNat

/-- **The part of `ImageOpen` that the linked file does not hold.** OPEN, each with its producer:
- `word`: the offset words of the three `tls_index`es are the loader's (`LoaderTls`, held);
- `tlsTables`, `tlsTls`, `tlsStatics`, `tlsFloor`: where the `tls_index`es lie, a choice of whoever builds the host;
- `cxa`: a fact of the C library (`cxaLinked_iff_slot`). -/
structure HostFacts [Kraken.Labels] (d : DataMem) : Prop where
  word : ∀ l ∈ commitTls ++ [workerIdTlsIndexLabel], ProverAsm.Runtime.WordAt d (addrOf l + 8#64) 8 0
  tlsTables : TlsOffTables
  tlsTls : Apart (addrOf inTaskTlsIndexLabel) 16 (addrOf scratchTlsIndexLabel) 16
  tlsStatics : ∀ l ∈ tlsIndexSyms, ∀ r ∈ relroRegions proverData, Apart (addrOf l) 16 r.1 r.2
  tlsFloor : ∀ l ∈ tlsIndexSyms, emptyCeil ≤ (addrOf l).toNat
  cxa : CxaThreadAtexitLinked

end

public section

/-! ## The two parts together -/

/-- **`ImageOpen` from its two parts.** -/
theorem imageOpen_of [Kraken.Labels] {d : DataMem} (hl : LinkFacts) (hh : HostFacts d) : ImageOpen d where
  commit := ⟨fun l h ↦ hh.word l (List.mem_append_left _ h), hl.relro, hl.rc, hh.tlsTables, hh.tlsTls⟩
  worker := hh.word _ (List.mem_append_right _ List.mem_cons_self)
  tlsStatics := hh.tlsStatics
  near := hl.near
  placed := hl.placed
  pools := hl.pools
  slices := hl.slices
  headEnd := hl.headEnd
  cxa := hh.cxa

/-- **The image's floor from the two parts.** -/
theorem imageFloor_of [Kraken.Labels] {d : DataMem} (hl : LinkFacts) (hh : HostFacts d) : ImageFloor := by
  intro r hr
  unfold imageRegions at hr
  rw [List.append_assoc, List.append_assoc] at hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨l, h, rfl⟩ := List.mem_map.mp ha
    exact hh.tlsFloor l h
  · exact hl.floor r (by rw [List.append_assoc]; exact hr)

/-! ## The linked file's part, on a checked layout -/

-- `dsimp` reads the fields off the spec: matching them by unfolding could evaluate `proverRodata`'s `eraseDups`.
private theorem spec_rodata : proverX64ElfSpec.rodataSecs = proverRodata := by
  dsimp only [proverX64ElfSpec]

private theorem spec_relro : proverX64ElfSpec.relroSecs = proverRelro := by
  dsimp only [proverX64ElfSpec]

private theorem spec_data : proverX64ElfSpec.dataSecs = proverData := by
  dsimp only [proverX64ElfSpec]

private theorem pools_balance : ∀ p ∈ poolWords,
    (p.1, ProverAsm.Statement.Bus.wordsLE p.2) ∈ ProverAsm.Statement.Bus.balanceRodata := by
  decide +kernel

private theorem pools_rodata {p : Label × List Nat} (hp : p ∈ poolWords) :
    (p.1, ProverAsm.Statement.Bus.wordsLE p.2) ∈ proverRodata := by
  rw [proverRodata, List.mem_eraseDups, List.mem_flatten]
  exact ⟨_, List.mem_of_getElem? (i := 0) rfl, pools_balance p hp⟩

private theorem slices_relro : ∀ l ∈ sliceLabels, ∃ t ∈ proverRelro, t.1 = l := by
  decide +kernel

private theorem head_length : (strRefs ProverAsm.Statement.Bus.keccakHeadNames).length = 18 := by
  decide +kernel

/-- **The linked file's part of `ImageOpen`** on the host of a layout that passes the structural check and the five
checks of the layout alone. -/
theorem linkFacts_of_layout (lay : X64ElfLayout) (hst : lay.structuralOk proverX64ElfSpec = true)
    (hlow : lay.lowOk proverX64ElfSpec = true)
    (hpl : lay.relroPlaceOk proverX64ElfSpec ProverAsm.Statement.tableAlign = true)
    (hsl : lay.relroPlaceOk proverX64ElfSpec sliceAlign = true) (hfl : lay.floorOk emptyCeil = true)
    (hal : lay.rodataAlignOk proverX64ElfSpec (poolWords.map (·.1)) 8 = true) :
    @LinkFacts (@instLabelsOfHost (mkX64Host proverX64ElfSpec lay hst)) := by
  let : Host := mkX64Host proverX64ElfSpec lay hst
  obtain ⟨hn1, hn2, hn3⟩ := X64ElfLayout.structuralOk_lengths hst
  refine ⟨relroApart_of_layout lay hst, rcOffTables_of_layout lay hst, relroNear_of_layout lay hst hlow,
    relroPlaced_of_layout lay hst hlow hpl, fun p hp ↦ ?_, fun l hl ↦ ?_, ?_, fun r hr ↦ ?_⟩
  · have hm := pools_rodata hp
    rw [← spec_rodata] at hm
    obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hm
    have h := of_decide_eq_true (List.all_eq_true.mp hal j (List.mem_range.mpr hj)) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, e]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩)
    have ha := (X64ElfLayout.structuralOk_layout proverX64ElfSpec lay hst).2.1 j hj
    rw [e] at ha
    show (Kraken.label! p.1).toBitVec.toNat % 8 = 0
    rw [ha, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
    omega
  · obtain ⟨t, ht, rfl⟩ := slices_relro l hl
    rw [← spec_relro] at ht
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
    have h := (X64ElfLayout.relro_place proverX64ElfSpec sliceAlign lay hst hlow hsl hj).2
    unfold sliceAlign at h
    rwa [ite_eq_left hl] at h
  · obtain ⟨t, ht, hl⟩ := slices_relro ProverAsm.Statement.Bus.keccakHeadLabel List.mem_cons_self
    rw [← spec_relro] at ht
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
    simp only [X64ElfLayout.lowOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hlow
    have h := toNat_ofNat_low (getD_low hlow.2 j)
    rw [← X64ElfLayout.structuralOk_relro proverX64ElfSpec lay hst j hj, hl] at h
    rw [head_length]
    show (Kraken.label! ProverAsm.Statement.Bus.keccakHeadLabel).toBitVec.toNat + 16 * 18 < 2 ^ 64
    omega
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
        rw [← spec_rodata] at ht
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
        show emptyCeil ≤ (Kraken.label! proverX64ElfSpec.rodataSecs[j].1).toBitVec.toNat
        rw [(X64ElfLayout.structuralOk_layout proverX64ElfSpec lay hst).2.1 j hj]
        exact X64ElfLayout.floorOk_addr hfl
          (List.mem_append_left _ (List.mem_append_left _ (getD_mem (by omega))))
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
        rw [← spec_relro] at ht
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
        show emptyCeil ≤ (Kraken.label! proverX64ElfSpec.relroSecs[j].1).toBitVec.toNat
        rw [X64ElfLayout.structuralOk_relro proverX64ElfSpec lay hst j hj]
        exact X64ElfLayout.floorOk_addr hfl
          (List.mem_append_left _ (List.mem_append_right _ (getD_mem (by omega))))
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      rw [← spec_data] at ht
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
      show emptyCeil ≤ (Kraken.label! proverX64ElfSpec.dataSecs[j].1).toBitVec.toNat
      rw [X64ElfLayout.structuralOk_data proverX64ElfSpec lay hst j hj]
      exact X64ElfLayout.floorOk_addr hfl (List.mem_append_right _ (getD_mem (by omega)))

/-! ## At `prove_execution`'s call -/

section
variable [Kraken.Labels] {E : PoolEnv} {S : Nat} {m : MachineData}

/-- **A region of no byte is apart from the read-only data** (`hrw0` of `ProveStatics.ro`): its address is an empty
buffer's dangling one, within a live block or at its end, or on the call's stack. `hlive` is `ProveState`'s. -/
theorem ProveStatics.empty_apart (h : ProveStatics E S m) (hf : ImageFloor) {σ : RtState}
    (hlive : ∀ r ∈ proveRo, ∀ b ∈ σ.live, Apart r.1 r.2 b.1 b.2) {rw : List (BitVec 64 × Nat)}
    (hrw : ∀ r ∈ rw, r.2 = 0 → r.1.toNat ≤ emptyCeil ∨
      (∃ b ∈ σ.live, b.1.toNat ≤ r.1.toNat ∧ r.1.toNat ≤ b.1.toNat + b.2) ∨ scratchRet m S r.1) :
    ∀ t ∈ proveRo, ∀ r ∈ rw, r.2 = 0 → Apart t.1 t.2 r.1 r.2 := by
  intro t ht r hr h0
  rcases hrw r hr h0 with hlo | ⟨b, hb, h1, h2⟩ | hs
  · have hfl := hf t (proveRo_image t ht).2
    exact .inr (by omega)
  · have ha := hlive t ht b hb
    unfold Apart at ha ⊢
    omega
  · have hn := h.offStack t ht r.1
    rw [NativeRustcX64.Sym.inRange_iff (h.place t ht).2.1] at hn
    have hnot : ¬ (t.1.toNat ≤ r.1.toNat ∧ r.1.toNat < t.1.toNat + t.2) := fun hin ↦ hn hin hs
    unfold Apart
    omega

/-- **No byte of the read-only data is `IN_TASK`'s**, the dispatcher's thread-local (`StaticsMemSafe`, at the entry). -/
theorem ProveStatics.inTask_off (h : ProveStatics E S m) {p : BitVec 64} (hp : InRegions proveRo p) :
    ¬ InRange (E.tb + addrOf inTaskDtpoffLabel) 1 p := by
  obtain ⟨r, hr, hin⟩ := hp
  have hno := h.inTask r (proveRo_image r hr).2
  intro hq
  generalize E.tb + addrOf inTaskDtpoffLabel = a at hno hq
  unfold InRange at hq
  have e : p = a := by bv_omega
  exact hno (e ▸ hin)

/-- **The read-only data off a call's regions and `IN_TASK`'s byte** (`hrw` of `ProveStatics.ro`), from the data off its
regions. `htb` is `ProveState`'s first clause. -/
theorem ProveStatics.withInTask (h : ProveStatics E S m) (htb : E.sc.tbs 0 = E.tb) {rs : List (BitVec 64 × Nat)}
    (hrs : ∀ p, InRegions proveRo p → ¬ InRegions rs p) :
    ∀ p, InRegions proveRo p → ¬ InRegions (rs ++ [(E.sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)]) p := by
  intro p hp ⟨r, hr, hin⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact hrs p hp ⟨r, hr, hin⟩
  · rw [List.mem_singleton.mp hr, htb] at hin
    exact h.inTask_off hp hin

/-- **A callee's tables are apart from `IN_TASK`'s byte** (`RodataPre`), if `prove_execution` reads them. -/
theorem ProveStatics.tables_off_inTask (h : ProveStatics E S m) (htb : E.sc.tbs 0 = E.tb)
    {ts : List (Label × List UInt8)} (hts : ∀ t ∈ ts, t ∈ proveTables) :
    RegionsApart (tableRegions ts) [(E.sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] := by
  intro p ⟨r, hr, hp⟩ ⟨q, hq, hpq⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  rw [List.mem_singleton.mp hq, htb] at hpq
  refine h.inTask_off ⟨_, ?_, hp⟩ hpq
  unfold proveRo
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, hts t ht, rfl⟩))))))

/-- The table sumcheck's tables are `prove_execution`'s. -/
theorem tableRodata_prove : ∀ t ∈ ProverAsm.Statement.Bus.tableRodata, t ∈ proveTables := fun _ ht ↦
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ht))

/-- `prove_balance`'s tables are `prove_execution`'s. -/
theorem balanceRodata_prove : ∀ t ∈ ProverAsm.Statement.Bus.balanceRodata, t ∈ proveTables := fun _ ht ↦
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ht)))

end

#guard_axioms imageOpen_of
#guard_axioms linkFacts_of_layout
#guard_axioms ProveStatics.empty_apart
#guard_axioms ProveStatics.withInTask

end

end ProverAsm.Contract.Prove
