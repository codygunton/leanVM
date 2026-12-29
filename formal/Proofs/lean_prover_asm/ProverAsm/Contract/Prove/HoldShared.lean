module

public import ProverAsm.Contract.Prove.WarmRestart
public import ProverAsm.Contract.Prove.HoldEntry
import ProverAsm.Heavy

/-!
# From Prove's entry to `cpu::prove`'s, with the shared memory's state

`cpu_prove_shared` and `cpu_prove_ready` ask at `cpu::prove`'s entry: the state of the memory that the prover's calls
share (`readyVocab`), off the call's stack and objects; the program's and the witness's blocks off it; and the hole
unmapped. This file gives them from Prove's entry.

- `sharedMem`: that memory at Prove's entry: `M` of the ready state, the statics, and `bounded_dlog`'s `TABLE` with its
  blocks. `readyVocab_entry`: its state there, from the legal call's `ReadyState`.
- `sharedHold`: the held set of the image's fixed bytes, this memory with its live blocks, and the hole. No code before
  `cpu::prove` dispatches or writes it (`entry_held`).
- `sharedCall_of_held`: what `cpu_prove_ready` asks at the call, and what `warmBase_shared` asks of `cpu::prove`'s entry
  (the image, and that the call may write no byte that the image fixes).
- **`prove_to_cpu_prove`**: the run from Prove's entry to `cpu::prove`'s with all of this.

**Cold and warm.** Nothing here asks that the pool, `TOPOLOGY` or `TABLE` is set up: `ReadyState` has both cases. The
first use of a warm pool is `hwarm` of `warmBase_shared`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Hints (tableLabel tableBytes DlogTableAt GPowHdr TableMem)
open ProverX64V3Clmul.Shim (EntryHyp frameSize)
open LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

/-- **The memory that the prover's calls share**, at Prove's entry: `M` of its ready state,
    the statics that a call reads
or a set-up writes, and `TABLE` with its blocks `t`. -/
def sharedMem [Kraken.Labels] (tb : BitVec 64) (M : BitVec 64 → Prop) (t : Option GPowHdr) (q : BitVec 64) : Prop :=
  (M q ∨ StatByte tb q) ∨ TableMem t q

open Classical in
/-- **What the code before `cpu::prove` holds**, from the memory `d` with the runtime at `σ`: the hole, the bytes that
the image fixes, and the shared memory `H` with the live blocks that have a byte of it. -/
noncomputable def sharedHold [Kraken.Labels] (σ : RtState) (H : BitVec 64 → Prop) (d : DataMem) : HoldSet where
  F q := InHole q ∨ InRegions proveImageAll.fixed q ∨ HeldMem σ H q
  L := σ.live.filter fun b ↦ decide (Meets H b)
  d₀ := d
  tls := σ.tls
  thr := σ.thr

section
variable [Kraken.Labels] {σ σ0 : RtState} {tb cell : BitVec 64} {off n unit S : Nat} {R M H : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {m m0 : MachineData} {t : Option GPowHdr} {q : BitVec 64}

omit [Kraken.Labels] in
theorem mem_shared [Kraken.Labels] {d : DataMem} {b : BitVec 64 × Nat} :
    b ∈ (sharedHold σ H d).L ↔ b ∈ σ.live ∧ Meets H b := by
  classical
  simp [sharedHold]

omit [Kraken.Labels] in
theorem ready_listed : (∀ l ∈ readyStatics, l ∈ proveImageAll.statics) ∧
    (∀ l ∈ startStatics, l ∈ proveImageAll.statics) ∧
    (statxStateLabel, 1) ∈ proveImageAll.statics ∧ (hrkOsFunctions, 8) ∈ proveImageAll.statics ∧
      (tableLabel, tableBytes) ∈ proveImageAll.statics ∧ (keysDtpoffLabel, 24) ∈ proveImageAll.locals ∧
        (spawnHooksDtpoffLabel, 16) ∈ proveImageAll.locals := by decide +kernel

/-- **The statics of the shared memory are the image's.** -/
theorem stat_image (h : StatByte tb q) : InRegions (proveImageAll.writable ++ proveImageAll.cells tb) q := by
  obtain ⟨l1, l2, l3, l4, -, l6, l7⟩ := ready_listed
  have st : ∀ {l : Label × Nat}, l ∈ proveImageAll.statics → InRange (addrOf l.1) l.2 q →
      InRegions (proveImageAll.writable ++ proveImageAll.cells tb) q := fun hl hx ↦
    ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨_, hl, rfl⟩), hx⟩
  have lc : ∀ {l : Label × Nat}, l ∈ proveImageAll.locals → InRange (tb + addrOf l.1) l.2 q →
      InRegions (proveImageAll.writable ++ proveImageAll.cells tb) q := fun hl hx ↦
    ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨_, hl, rfl⟩), hx⟩
  have rd : ∀ {l : Label × Nat}, l ∈ readyStatics → InRange (addrOf l.1) l.2 q →
      InRegions (proveImageAll.writable ++ proveImageAll.cells tb) q := fun hl ↦ st (l1 _ hl)
  rcases h with ⟨l, hl, hx⟩ | ⟨l, hl, hx⟩ | ⟨r, hr, hx⟩ | ⟨r, hr, hx⟩
  · exact rd hl hx
  · exact st (l2 l hl) hx
  · simp only [topoStatics, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rd (l := (envLockLabel, 12)) (by simp [readyStatics]) hx
    · exact st l3 hx
    · exact lc l6 hx
    · exact st l4 hx
    · exact rd (l := (hrkDevice, 8)) (by simp [readyStatics]) hx
    · exact rd (l := (hrkAvail, 1)) (by simp [readyStatics]) hx
    · exact rd (l := (hrkInsecure, 1)) (by simp [readyStatics]) hx
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact rd (l := (spawnMinLabel, 8)) (by simp [readyStatics]) hx
      · exact rd (l := (minStackDlsymLabel, 8)) (by simp [readyStatics]) hx
      · exact rd (l := (envLockLabel, 12)) (by simp [readyStatics]) hx
      · exact lc l7 hx
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact st (l2 l hl) hx

/-- A byte of the image's statics or of the dispatcher's thread-locals. -/
theorem writable_facts (h : CallImage proveImageAll σ tb off n unit R buf cap m)
    (hq : InRegions (proveImageAll.writable ++ proveImageAll.cells tb) q) :
    ((m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1) ∧ ¬ InRegions proveImageAll.fixed q := by
  have got : ∀ {r : BitVec 64 × Nat}, GotApart r.1 r.2 → InRange r.1 r.2 q → GotApart q 1 := fun hg hx l hl i hi hin ↦
      by
    rw [← BarFix.one hin] at hx
    exact hg l hl i hi hx
  obtain ⟨r, hr, hx⟩ := hq
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨h1, h2⟩ := h.held.held r (List.mem_append_right _ hr)
    exact ⟨⟨BarFix.mapped h1 hx, (h2 q hx).1, got (h.link.got r (List.mem_append_right _ hr)) hx⟩,
      fun ⟨r', hr', hx'⟩ ↦ h.link.off r' hr' r hr q hx' hx⟩
  · obtain ⟨h1, h2⟩ := h.held.cells r hr
    exact ⟨⟨BarFix.mapped h1 hx, (h2 q hx).1, got (h.held.cellsGot r hr) hx⟩,
      fun ⟨r', hr', hx'⟩ ↦ h.held.cellsOff r' (List.mem_append_left _ hr') r hr q hx' hx⟩

omit [Kraken.Labels] in
private theorem table_ne : (∀ l ∈ readyStatics, l ≠ (tableLabel, tableBytes)) ∧ (∀ l ∈ startStatics, l ≠ (tableLabel, tableBytes)) ∧
    (statxStateLabel, 1) ≠ (tableLabel, tableBytes) ∧ (hrkOsFunctions, 8) ≠ (tableLabel, tableBytes) := by decide +kernel

/-- **`TABLE` is none of the other statics** of the shared memory, and none of these is in its blocks. -/
theorem stat_table (h : CallImage proveImageAll σ tb off n unit R buf cap m) (ht : DlogTableAt σ m.dmem t)
    (hq : StatByte tb q) : ¬ TableMem t q := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := ready_listed
  obtain ⟨n1, n2, n3, n4⟩ := table_ne
  rintro (hx | ⟨g, rfl, b, hb, hx⟩)
  swap
  · -- no live block has a byte of the image
    obtain ⟨-, -, -, -, -, -, -, hbl, -⟩ := ht
    have hl := (hbl b hb).1
    obtain ⟨r, hr, hin⟩ := stat_image hq
    rcases List.mem_append.mp hr with hr | hr
    · exact ((h.held.held r (List.mem_append_right _ hr)).2 q hin).2.1 b hl hx
    · exact ((h.held.cells r hr).2 q hin).2.1 b hl hx
  have st : ∀ {l : Label × Nat}, l ∈ proveImageAll.statics → l ≠ (tableLabel, tableBytes) →
    InRange (addrOf l.1) l.2 q → False := fun hl hne hin ↦
    Fragment.not_apart (h.link.noWrap _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hl, rfl⟩)))
      (h.link.noWrap _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, l5, rfl⟩))) hin hx (h.link.apart _ hl _ l5 hne)
  have lc : ∀ {l : Label × Nat}, l ∈ proveImageAll.locals → InRange (tb + addrOf l.1) l.2 q → False := fun hl hin ↦
    h.held.cellsOff _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, l5, rfl⟩)) _ (List.mem_map.mpr ⟨_, hl, rfl⟩) q hx hin
  have rd : ∀ {l : Label × Nat}, l ∈ readyStatics → InRange (addrOf l.1) l.2 q → False := fun hl ↦ st (l1 _ hl) (n1 _ hl)
  rcases hq with ⟨l, hl, hx⟩ | ⟨l, hl, hx⟩ | ⟨r, hr, hx⟩ | ⟨r, hr, hx⟩
  · exact rd hl hx
  · exact st (l2 l hl) (n2 l hl) hx
  · simp only [topoStatics, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rd (l := (envLockLabel, 12)) (by simp [readyStatics]) hx
    · exact st l3 n3 hx
    · exact lc l6 hx
    · exact st l4 n4 hx
    · exact rd (l := (hrkDevice, 8)) (by simp [readyStatics]) hx
    · exact rd (l := (hrkAvail, 1)) (by simp [readyStatics]) hx
    · exact rd (l := (hrkInsecure, 1)) (by simp [readyStatics]) hx
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact rd (l := (spawnMinLabel, 8)) (by simp [readyStatics]) hx
      · exact rd (l := (minStackDlsymLabel, 8)) (by simp [readyStatics]) hx
      · exact rd (l := (envLockLabel, 12)) (by simp [readyStatics]) hx
      · exact lc l7 hx
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact st (l2 l hl) (n2 l hl) hx

/-- **The ready state at a first call**: `TABLE` is not built, and its static is none of the ready state's memory. -/
theorem ReadyCall.first (hr : ReadyState σ tb cell off M m.dmem) (hs : MemSafe proveImageAll σ M)
    (ht : DlogTableAt σ m.dmem none) :
    ReadyCall σ tb cell off M none m.dmem :=
  { hr with
    table := ht
    tableApart := fun p hp hx ↦ hx.elim (fun hx ↦ (hs p hp).2.2 ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨_, ready_listed.2.2.2.2.1, rfl⟩), hx⟩) fun ⟨_, h, _⟩ ↦ nomatch h }

/-- `TABLE`'s bytes and its blocks. -/
theorem table_facts (ht : DlogTableAt σ m.dmem t)
    (hq : TableMem t q) :
    InRegions (proveImageAll.writable ++ proveImageAll.cells tb) q ∨ ∃ b ∈ σ.live, InRange b.1 b.2 q := by
  rcases hq with hq | ⟨g, rfl, b, hb, hq⟩
  · exact .inl ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨_, ready_listed.2.2.2.2.1, rfl⟩), hq⟩
  · obtain ⟨-, -, -, -, -, -, -, hbl, -⟩ := ht
    exact .inr ⟨b, (hbl b hb).1, hq⟩

/-- **The shared memory's state at Prove's entry**, from the ready state of a legal call. `hm`: the ready state's memory
is data memory. -/
theorem readyVocab_entry (h : CallImage proveImageAll σ tb off n unit R buf cap m)
    (hr : ReadyCall σ tb cell off M t m.dmem) (hs : MemSafe proveImageAll σ M) (hm : ∀ p, M p → (m.dmem.get? p).isSome)
    (hla : LiveApart σ m.dmem) (hg : GotSlots σ m.dmem)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel) :
    (readyVocab tb cell off σ m).Sh.At σ m.dmem (sharedMem tb M t) := by
  refine ⟨fun q ↦ M q ∨ StatByte tb q, TableMem t, ⟨⟨M, hr.toReadyState, fun _ ↦ Iff.rfl⟩, fun p hp ↦ ?_, hcw,
    ThreadsStep.refl⟩, ⟨t, hr.table, fun _ ↦ Iff.rfl, fun p hp ↦ ?_⟩,
    fun p hp ↦ hp.elim (hr.tableApart p) (stat_table h hr.table), fun _ ↦ Iff.rfl⟩
  · rcases hp with hp | hp
    · exact ⟨hm p hp, (hs p hp).1, (hs p hp).2.1⟩
    · exact (writable_facts h (stat_image hp)).1
  · rcases table_facts (tb := tb) hr.table hp with hp | ⟨b, hb, hp⟩
    · exact (writable_facts h hp).1
    · obtain ⟨i, hi, rfl⟩ := range_offset hp
      refine ⟨(hla.2.2 b hb).1 i hi, hla.1 b hb i hi, fun l hl j hj hin ↦ ?_⟩
      rw [← BarFix.one hin] at hp
      exact hg.2.1 b hb l hl j hj hp

/-- No byte of the shared memory is one that the image fixes. -/
theorem shared_fixed (h : CallImage proveImageAll σ tb off n unit R buf cap m) (hs : MemSafe proveImageAll σ M)
    (ht : DlogTableAt σ m.dmem t) (hq : HeldMem σ (sharedMem tb M t) q) : ¬ InRegions proveImageAll.fixed q := by
  have hl : ∀ b ∈ σ.live, InRange b.1 b.2 q → ¬ InRegions proveImageAll.fixed q := fun b hb hx ⟨r, hr, hx'⟩ ↦
    ((h.held.held r (List.mem_append_left _ hr)).2 q hx').2.1 b hb hx
  rcases hq with ((hq | hq) | hq) | ⟨b, hb, -, hx⟩
  · exact fun ⟨r, hr, hx⟩ ↦ (hs q hq).2.2 ⟨r, List.mem_append_left _ hr, hx⟩
  · exact (writable_facts h (stat_image hq)).2
  · exact (table_facts (tb := tb) ht hq).elim (fun hq ↦ (writable_facts h hq).2) fun ⟨b, hb, hx⟩ ↦ hl b hb hx
  · exact hl b hb hx

/-- **The set is held where it starts.** -/
theorem sharedHold_held {V : ExecVocab} (h : CallImage proveImageAll σ tb off n unit R buf cap m)
    (hA : V.Sh.At σ m.dmem H)
    (hla : LiveApart σ m.dmem) (hh : HoleUnmapped m.dmem) :
    ProverAsm.Runtime.Held (sharedHold σ H m.dmem) σ m.dmem := by
  have hfix : ∀ {q}, InRegions proveImageAll.fixed q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧
      ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun ⟨r, hr, hx⟩ ↦
    have hk := h.held.held r (List.mem_append_left _ hr)
    ⟨BarFix.mapped hk.1 hx, (hk.2 _ hx).1, (hk.2 _ hx).2.1⟩
  have hsh : ∀ {q}, HeldMem σ H q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := by
    rintro q (hq | ⟨b, hb, -, hx⟩)
    · exact ⟨(V.Sh.off hA q hq).1, (V.Sh.off hA q hq).2.1⟩
    · obtain ⟨i, hi, rfl⟩ := range_offset hx
      exact ⟨(hla.2.2 b hb).1 i hi, hla.1 b hb i hi⟩
  exact {
    same := fun _ _ ↦ rfl
    mapped := fun q hq hn ↦ hq.elim (absurd · hn) fun hq ↦ hq.elim (fun hq ↦ (hfix hq).1) fun hq ↦ (hsh hq).1
    hole := fun q _ hq ↦ hh q hq
    own := fun q hq hn ↦ hq.elim (absurd · hn) fun hq ↦ hq.elim (fun hq ↦ (hfix hq).2.1) fun hq ↦ (hsh hq).2
    vis := fun b hb hL i hi hq ↦ by
      have hx : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 i) := inRange_offset hi
      rcases hq with hq | hq | hq
      · exact hole_isSome hh ((hla.2.2 b hb).1 i hi) hq
      · exact (hfix hq).2.2 b hb hx
      · exact free_off hla hb (fun hm ↦ hL (mem_shared.mpr ⟨hb, hm⟩)) hx hq
    hid := fun b hb ↦
      have hb' := mem_shared.mp hb
      ⟨hb'.1, (hla.2.2 b hb'.1).2, fun i hi ↦ ⟨.inr (.inr (.inr ⟨b, hb'.1, hb'.2, inRange_offset hi⟩)),
        hole_isSome hh ((hla.2.2 b hb'.1).1 i hi)⟩⟩
    disj := hla.2.1
    threads := ⟨rfl, rfl⟩ }

/-- **The set is off the runtime's GOT slots.** -/
theorem sharedHold_got {V : ExecVocab} (h : CallImage proveImageAll σ tb off n unit R buf cap m)
    (hA : V.Sh.At σ m.dmem H) (hla : LiveApart σ m.dmem) (hg : GotSlots σ m.dmem) (hh : HoleUnmapped m.dmem) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ (sharedHold σ H m.dmem).F (gotAddr l + BitVec.ofNat 64 i) := by
  rintro l hl i hi (hq | ⟨r, hr, hq⟩ | hq)
  · exact hole_isSome hh ((hg.1 l hl).1.1 i hi) hq
  · exact h.link.got r (List.mem_append_left _ hr) l hl i hi hq
  · exact (heldMem_off hA hla hg.2.1 hq).2.2 l hl (inRange_offset hi)

/-- **What `cpu::prove`'s call has**, `m` its entry with the runtime at `σ`, `σs`, `ms` Prove's entry:

- `shared`, `inputs`, `hole`: what `cpu_prove_ready` asks beside `CpuProvePreGot`;
- `image`: the loaded image, at this call;
- `off`: the call's stack, its objects and the shared memory have no byte that the image fixes. -/
structure SharedCall (PR : ProgramRepr) (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData)
    (H : BitVec 64 → Prop) (S : Nat) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock)
    (m : MachineData) : Prop where
  shared : SharedAt (readyVocab tb cell off σs ms) S σ H
    [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)] m
  inputs : InputsOff PR H (fun _ ↦ False) S σ program bl m
  hole : HoleUnmapped m.dmem
  image : CallImage proveImageAll σ tb off S 0 (fun _ ↦ False) 0 0 m
  off : ∀ q, (scratchRet m S q ∨ ∃ o ∈ [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)], InRange o.1 o.2 q) ∨
    HeldMem σ H q → ¬ InRegions proveImageAll.fixed q
  live : ∀ q, (scratchRet m S q ∨ ∃ o ∈ [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)], InRange o.1 o.2 q) →
    ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q

end

section
variable [Host] {σ σ0 : RtState} {tb cell : BitVec 64} {off n unit S : Nat} {R H : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {m m0 : MachineData}

/-- **`SharedCall` from the held set**, which starts at Prove's entry `m0` with the runtime at `σ0`. -/
theorem sharedCall_of_held {PR : ProgramRepr} {rt : Runtime} {x : ProverAsm.Statement.Input}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}
    (h : CallImage proveImageAll σ0 tb off n unit R buf cap m0)
    (hA : (readyVocab tb cell off σ0 m0).Sh.At σ0 m0.dmem H) (hh0 : HoleUnmapped m0.dmem)
    (hfix : ∀ q, HeldMem σ0 H q → ¬ InRegions proveImageAll.fixed q)
    (hp : CpuProveHeldPre (sharedHold σ0 H m0.dmem) PR rt S σ x program bl ρ m)
    (hl : ∀ q, (scratchRet m S q ∨ ∃ o ∈ [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)], InRange o.1 o.2 q) →
      ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) :
    SharedCall PR tb cell off σ0 m0 H S σ program bl m := by
  obtain ⟨hpre, hat, hobj, hbl, wbl, hw, hw'⟩ := hp
  have hla : LiveApart σ m.dmem := hpre.1.2.2.1
  have hH : ∀ {q}, H q → (sharedHold σ0 H m0.dmem).F q := fun hq ↦ .inr (.inr (.inl hq))
  have hHn : ∀ {q}, H q → ¬ InHole q := fun hq ↦ hole_isSome hh0 ((readyVocab tb cell off σ0 m0).Sh.off hA _ hq).1
  have hsame : ∀ {q}, (sharedHold σ0 H m0.dmem).F q → m.dmem.get? q = m0.dmem.get? q := fun hq ↦ hat.same _ hq
  -- a live block with a shared byte is hidden, so it was live at the start
  have hvis : ∀ {b}, b ∈ σ.live → Meets H b → b ∈ (sharedHold σ0 H m0.dmem).L := fun hb ⟨q, hq, hx⟩ ↦
    Classical.byContradiction fun hL ↦ hat.not_live hb hL (hH hq) hx
  have hmem : ∀ {q}, HeldMem σ H q → HeldMem σ0 H q := fun hq ↦ hq.imp_right fun ⟨b, hb, hm, hx⟩ ↦
    ⟨b, (mem_shared.mp (hvis hb hm)).1, hm, hx⟩
  have hF : ∀ {q}, HeldMem σ H q → (sharedHold σ0 H m0.dmem).F q := fun hq ↦ .inr (.inr (hmem hq))
  have hA' : (readyVocab tb cell off σ0 m0).Sh.At σ m.dmem H :=
    (readyVocab tb cell off σ0 m0).Sh.step hA hat.threads hla (fun p hp ↦ hsame (hH hp))
      (fun p hp ↦ hat.own p (hH hp) (hHn hp)) (fun b hb hm ↦ (hat.hid b (mem_shared.mpr ⟨hb, hm⟩)).1) fun b hb ↦
        (Classical.em (Meets H b)).imp (fun hm ↦ (mem_shared.mp (hvis hb hm)).1) id
  -- a byte of the image: held, and in no live block
  have himg : ∀ r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb, ∀ q, InRange r.1 r.2 q →
      (sharedHold σ0 H m0.dmem).F q ∧ (m0.dmem.get? q).isSome ∧ ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q := fun r hr q hx ↦ by
    rcases List.mem_append.mp hr with hr' | hr'
    · obtain ⟨h1, h2⟩ := h.held.held r hr'
      refine ⟨?_, BarFix.mapped h1 hx, (h2 q hx).2.1⟩
      rcases List.mem_append.mp hr' with hr' | hr'
      · exact .inr (.inl ⟨r, hr', hx⟩)
      · exact hH (image_shared h.loader.scratch hA ⟨r, List.mem_append_left _ hr', hx⟩)
    · obtain ⟨h1, h2⟩ := h.held.cells r hr'
      exact ⟨hH (image_shared h.loader.scratch hA ⟨r, List.mem_append_right _ hr', hx⟩), BarFix.mapped h1 hx,
        (h2 q hx).2.1⟩
  have hoff : ∀ {q}, (sharedHold σ0 H m0.dmem).F q → ¬ scratchRet m S q ∧
      ∀ o ∈ [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)], ¬ InRange o.1 o.2 q := fun hq ↦
    ⟨hat.stack _ hq, fun o ho hx ↦ hobj.range ho _ hq hx⟩
  have keep : ∀ r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb,
      Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ S 0 (fun _ ↦ False) 0 0 m q := fun r hr ↦ by
    refine ⟨fun i hi ↦ ?_, fun q hx ↦ ?_⟩
    · obtain ⟨h1, h2, -⟩ := himg r hr _ (inRange_offset hi)
      rw [hsame h1]
      exact h2
    · obtain ⟨h1, h2, h3⟩ := himg r hr q hx
      refine ⟨hat.own q h1 (hole_isSome hh0 h2), fun b hb hin ↦ ?_, ?_⟩
      · by_cases hL : b ∈ (sharedHold σ0 H m0.dmem).L
        · exact h3 b (mem_shared.mp hL).1 hin
        · exact hat.not_live hb hL h1 hin
      · rintro (hx | hx | hx | hx)
        · exact hx
        · exact (hoff h1).2 (reg m .rsi, 216) (by simp) (Nat.lt_of_lt_of_le hx (show 32 ≤ 216 by decide))
        · unfold InRange at hx
          omega
        · exact (hoff h1).1 hx
  have hfs : ∀ r ∈ proveImageAll.fixed, ∀ q, InRange r.1 r.2 q → m.dmem.get? q = m0.dmem.get? q := fun r hr q hx ↦
    hsame (.inr (.inl ⟨r, hr, hx⟩))
  exact {
    shared := ⟨hA', fun p hp ↦ hoff (hF hp)⟩
    inputs := ⟨fun b hb hm ↦ hbl b hb (hvis (hpre.2.2.2.1 b hb) hm), wbl, hw, fun b hb ↦
      ⟨(hw' b hb).1.1, fun hm ↦ (hw' b hb).1.2 (hvis (hw' b hb).1.1 hm), fun i hi ↦ ⟨(hw' b hb).2 i hi, id⟩⟩⟩
    hole := fun q hq ↦ by
      rw [hsame (.inl hq)]
      exact hh0 q hq
    image := {
      link := h.link
      file := h.file.of_same hfs
      loader := h.loader.of_same hfs
      held := {
        held := fun r hr ↦ keep r (List.mem_append_left _ hr)
        cells := fun r hr ↦ keep r (List.mem_append_right _ hr)
        cellsNoWrap := h.held.cellsNoWrap
        cellsGot := h.held.cellsGot
        cellsOff := h.held.cellsOff
        cellsApart := h.held.cellsApart } }
    off := fun q hq hx ↦ by
      have h1 : (sharedHold σ0 H m0.dmem).F q := .inr (.inl hx)
      rcases hq with (hq | ⟨o, ho, hq⟩) | hq
      · exact (hoff h1).1 hq
      · exact (hoff h1).2 o ho hq
      · exact hfix q (hmem hq) hx
    live := hl }

end

/-! ## The run -/

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop}

omit [Host] in
/-- The bytes of a list of words that lie in `R`. -/
theorem words_area {d : DataMem} {a : BitVec 64} {ws : List Nat} (h : ProverAsm.Statement.WordsAt R d a ws) {i : Nat}
    (hi : i < 8 * ws.length) : R (a + BitVec.ofNat 64 i) ∧ (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  have hl : i % 8 < (ProverAsm.Statement.leBytes 8 (ws[i / 8]'(by omega))).length := by
    simp only [ProverAsm.Statement.leBytes, List.length_map, List.length_range]
    omega
  have h1 := (h.2 (i / 8) (by omega)).2.2 (i % 8) hl
  have h2 := (h.2 (i / 8) (by omega)).2.1 (i % 8) hl
  rw [ProverAsm.Statement.at', ProverAsm.Statement.at', ProverAsm.Runtime.add_ofNat_add, Nat.div_add_mod] at h1
  rw [ProverAsm.Statement.at', ProverAsm.Runtime.add_ofNat_add, Nat.div_add_mod] at h2
  exact ⟨h1, by rw [h2]; rfl⟩

/-- **The set is held at Prove's entry.** `hcall`: no byte of the call's objects is in it. `hR`: the input's areas have
no byte of the hole. -/
theorem sharedHold_entry {V : ExecVocab} {H : BitVec 64 → Prop} {tb : BitVec 64} {off : Nat}
    (h : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hA : V.Sh.At b.σ₀ b.m0.dmem H) (hh : HoleUnmapped b.m0.dmem) (he : EntryHyp b x R) (hR : ∀ p, R p → ¬ InHole p)
    (hcall : ∀ q, HeldMem b.σ₀ H q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q) :
    HoldEntry b (sharedHold b.σ₀ H b.m0.dmem) R where
  mem := rfl
  held := sharedHold_held h hA he.rt.2.2.1 hh
  got := sharedHold_got h hA he.rt.2.2.1 he.rt.2.2.2.2.1 hh
  statics := startStatics_mapped h
  areas p hp _ := hR p hp
  objs := by
    have hw : ∀ i < 192, R (b.inp + BitVec.ofNat 64 i) ∧ (b.m0.dmem.get? (b.inp + BitVec.ofNat 64 i)).isSome := by
      intro i hi
      obtain ⟨-, -, -, A, pI, pH, pA, pNB, pNL, pS, pE, pV, -, hw, -⟩ := he.input
      refine words_area hw ?_
      have h6 : (ProverAsm.Statement.publicInputWords x.input).length = 6 := rfl
      simp only [List.length_append, List.length_cons, List.length_nil, h6]
      exact hi
    intro o ho i hi hq
    simp only [ProverX64V3Clmul.Shim.Ctx.callObjs, List.mem_cons, List.not_mem_nil, or_false] at ho
    have hc : ∀ q, (b.m0.dmem.get? q).isSome → (sharedHold b.σ₀ H b.m0.dmem).F q →
        ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q := fun q hm hq ↦ by
      rcases hq with hq | ⟨r, hr, hx⟩ | hq
      · exact absurd hq (hole_isSome hh hm)
      · exact ((h.held.held r (List.mem_append_left _ hr)).2 q hx).2.2
      · exact hcall q hq
    rcases ho with rfl | rfl | rfl | rfl
    · have hb : rspOf b.m0 - BitVec.ofNat 64 (frameSize + b.S) = b.base - BitVec.ofNat 64 b.S := by
        rw [ProverX64V3Clmul.Shim.Ctx.base, BitVec.ofNat_add, BitVec.sub_sub]
      refine hc _ ?_ hq (.inr (.inr (.inr ?_)))
      · have := he.stack.2.2 i (by omega)
        rwa [hb] at this
      · rw [scratchRet, hb, Nat.add_comm frameSize]
        exact inRange_offset hi
    · exact hc _ (hw i hi).2 hq (.inl (hw i hi).1)
    · refine hc _ ?_ hq (.inr (.inl (inRange_offset hi)))
      by_cases h16 : i < 16
      · exact (words_area he.output.2.2.1 (i := i) (by simpa using h16)).2
      · have := he.output.2.2.2.1 (i - 16) (by dsimp only at hi; omega)
        rwa [ProverAsm.Statement.at', ProverAsm.Runtime.add_ofNat_add, show 16 + (i - 16) = i by omega] at this
    · have hcap : b.cap ≠ 0 := by
        intro h0
        dsimp only at hi
        omega
      have hm := (he.output.2.2.2.2 hcap).2.2.1 i (by rw [Nat.one_mul]; exact hi)
      exact hc _ hm hq (.inr (.inr (.inl (by rw [Nat.one_mul]; exact inRange_offset hi))))

omit [Host] in
/-- No block live at the entry is on its stack: the caller's premise that the live blocks are off the call's bytes. -/
theorem offStack_of_callByte
    (h : ∀ q, CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q → ∀ l ∈ b.σ₀.live, ¬ InRange l.1 l.2 q) :
    b.OffStack b.σ₀ := fun l hl q hq hs ↦ by
  refine h q (.inr (.inr (.inr ?_))) l hl hq
  have hb : rspOf b.m0 - BitVec.ofNat 64 (frameSize + b.S) = b.base - BitVec.ofNat 64 b.S := by
    rw [ProverX64V3Clmul.Shim.Ctx.base, BitVec.ofNat_add, BitVec.sub_sub]
  rwa [scratchRet, hb, Nat.add_comm frameSize]

/-- **From Prove's entry to `cpu::prove`'s**, with the shared memory's state there: `cpu_prove_ready`'s premises on the
state (`CpuProvePreGot`, `SharedCall`), and the place of the program's 216 bytes (`ProgramApart`). Else the call returns with an error of the input, or an allocation fails (`Final`).

`he` to `ht` are the legal call's: `EntryHyp`; the loaded image; the ready state that the process or an earlier call
    left;
its memory `M`, safe and data memory, with `TABLE`, built or not (`ReadyCall`). `hcall`: the shared memory and its blocks are off the
call's objects. `hoff` (StackOffLive): the blocks live at the entry are off its stack. -/
theorem prove_to_cpu_prove {Trace Block : Type} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
    {tb cell : BitVec 64} {off : Nat} {M : BitVec 64 → Prop} {t : Option GPowHdr} (he : EntryHyp b x R)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hh : HoleUnmapped b.m0.dmem)
    (hr : ReadyCall b.σ₀ tb cell off M t b.m0.dmem) (hs : MemSafe proveImageAll b.σ₀ M)
    (hm : ∀ p, M p → (b.m0.dmem.get? p).isSome)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel) (hR : ∀ p, R p → ¬ InHole p)
    (hcall : ∀ q, HeldMem b.σ₀ (sharedMem tb M t) q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q)
    (hoff : b.OffStack b.σ₀) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hstart : StartSpecLive PR b.rt b.S)
    (hfree : FreeSpec b.rt b.S) (hdrop : ProverX64V3Clmul.Shim.ProgramDropSpec PR b.rt b.S) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧
      ∃ σ program bl, ProverX64V3Clmul.Shim.StartProgram x program ∧
        ProverX64V3Clmul.Shim.CpuProvePreGot PR b.rt b.S σ x program bl x.rho st.data ∧
        SharedCall PR tb cell off b.σ₀ b.m0 (sharedMem tb M t) b.S σ program bl st.data ∧
        ProverX64V3Clmul.Shim.ProgramApart bl st.data) ∨
      ProverX64V3Clmul.Shim.Final C b x st) ⟨b.m0, Host.addrOf b.k⟩ := by
  have hla := he.rt.2.2.1
  have ht := hr.table
  have hA := readyVocab_entry himg hr hs hm hla he.rt.2.2.2.2.1 hcw
  refine (entry_held (C := C) ⟨he, sharedHold_entry himg hA hh he hR hcall, hp, hstart, hfree, hdrop⟩).mono fun st hs' ↦
    hs'.imp_left fun ⟨hpc, σ, program, bl, h1, ha, ho, h2⟩ ↦ ⟨hpc, σ, program, bl, h1, h2.1,
      sharedCall_of_held himg hA hh (fun q hq ↦ shared_fixed himg hs ht hq) h2 (ho hoff), ha⟩

end

end

#guard_axioms readyVocab_entry
#guard_axioms ReadyCall.first
#guard_axioms sharedCall_of_held
#guard_axioms offStack_of_callByte
#guard_axioms prove_to_cpu_prove

end ProverAsm.Contract.Prove.EntryImage
