module

public import ProverAsm.Witness.TransformTwoOnce
import ProverAsm.Commit.X64.RegionsRo
import ProverAsm.Heavy

/-!
# A state with two threads whose call has live blocks of the library's heap

`TwoState.lean` has a memory `dT G C es` with a pool of two threads, one live block, and the call's data `es` in free bytes. A contract that frees blocks asks that they are live, and the model library (`wrt`) has a
live block only in its heap. `Near` is a memory `d` that is `dT G C es` but for the library's heap, where the runtime is at a state `σ` with the live blocks `L` besides those of `sT`. The lowest 8 bytes, which
`dT` has as data, are no data of `d`, as in a process.

The clauses of a call's precondition follow from `Near`, for arguments `ArgsN` and read-only objects `Read` of the image: the runtime (`Near.rtPre`), the pool (`Near.pool`, with a second thread), `Near.shared`,
`Near.regionsRo`, `Near.scratchPre`, `Near.rodata`, and the image's objects in `d`.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt rgN rgN')
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent)
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- The bytes where the memory can differ from `dT`: the lowest 8, the bump word, and the heap after `qT`. -/
def Zone (q : BitVec 64) : Prop :=
  q.toNat < 8 ∨ (0x10000000 ≤ q.toNat ∧ q.toNat < 0x10000008) ∨ (0x10000510 ≤ q.toNat ∧ q.toNat < 0x20000000)

/-- The bytes that are no data: a library can own them. -/
def Far (q : BitVec 64) : Prop := q.toNat < 8 ∨ 0x40001000 ≤ q.toNat

/-- **The memory `d` with the runtime `rt` at `σ`**: `dT G C es` off `Zone`, and the blocks `L` live in the heap. -/
structure Near [Kraken.Labels] [End] (G C : Label → Nat) (es : List Ent) (rt : Runtime) (L : List (BitVec 64 × Nat)) (σ : RtState) (d : DataMem) : Prop where
  data : Data es
  some : ∀ q : BitVec 64, 8 ≤ q.toNat → q.toNat < 0x40001000 → (d.get? q).isSome
  low : ∀ q : BitVec 64, q.toNat < 8 → (d.get? q).isNone
  top : ∀ q : BitVec 64, 0x40001000 ≤ q.toNat → (d.get? q).isNone
  same : ∀ q, ¬ Zone q → d.get? q = (dT G C es).get? q
  own : ∀ q, σ.own q → sT.own q ∨ Far q
  threads : SameThreads sT σ
  live : σ.live = L ++ sT.live
  place : ∀ b ∈ L, 0x10000510 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x20000000
  rt : RtAt rt σ d

/-- A byte of an argument: not the runtime's at `σ`, and no byte that a dispatch or a worker uses. -/
def CalmAt (σ : RtState) (q : BitVec 64) : Prop := ¬ Busy q ∧ ¬ σ.own q ∧ 0x10000000 ≤ q.toNat ∧ q.toNat < 0x28000000

/-- **A call's arguments and blocks**: calm bytes, off the stack from `lo` to the return address at `R`, pairwise apart. -/
structure ArgsN (σ : RtState) (rs : List (BitVec 64 × Nat)) (lo R : Nat) : Prop where
  calm : ∀ r ∈ rs, ∀ q, InRange r.1 r.2 q → CalmAt σ q
  place : ∀ r ∈ rs, 0x10000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000 ∧ (r.1.toNat + r.2 ≤ lo ∨ R + 8 ≤ r.1.toNat)
  apart : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2

/-- A region of the image that the program only reads, a GOT slot that the runtime does not use among them. -/
def Read [Kraken.Labels] (r : BitVec 64 × Nat) : Prop :=
  160 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x5000000 ∧ GotApart r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → ¬ Busy q

end

public section

variable [Kraken.Labels] {G C : Label → Nat} {es : List Ent} {rs ts : List (BitVec 64 × Nat)} {m : MachineData} {S lo R : Nat}

/-! ## The image's objects -/

omit [Kraken.Labels] in
theorem tables_calm : ∀ t ∈ proveImageAll.tables, ∀ s ∈ busyStatics, s.1 ≠ t.1 := by decide +kernel

omit [Kraken.Labels] in
theorem slots_calm : ∀ v ∈ proveImageAll.slots, ∀ s ∈ busyStatics, s.1 ≠ v.1 := by decide +kernel

omit [Kraken.Labels] in
theorem jumps_calm : ∀ j ∈ proveImageAll.jumps, (∀ s ∈ busyStatics, s.1 ≠ j.1) ∧ 4 * j.2.length ≤ 0x4000 := by decide +kernel

omit [Kraken.Labels] in
theorem tls_calm : ∀ l ∈ proveImageAll.tls, ∀ s ∈ busyStatics, s.1 ≠ l := by decide +kernel

/-- A part of an object that is no static of the pool. -/
theorem read_part (hF : HostFacts G C) {l : Label} (hl : l ∈ proveLabels) (hq : ∀ s ∈ busyStatics, s.1 ≠ l) {o n : Nat}
    (hn : o + n ≤ 0x4000) : Read (addrOf l + BitVec.ofNat 64 o, n) := by
  obtain ⟨e, h3, h4⟩ := part_at hF hl hn
  have key : ∀ q, InRange (addrOf l + BitVec.ofNat 64 o) n q → Win l q ∧ 0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000 := fun q h ↦
    ⟨win_of hF hl hn h, win_low hF (win_of hF hl hn h)⟩
  refine ⟨by dsimp only; omega, by dsimp only; omega, got_free hF fun q h ↦ ?_, fun q h ↦ busy_win hq (key q h).1 (key q h).2.2⟩
  have := (key q h).2.1
  omega

theorem read_obj (hF : HostFacts G C) {l : Label} (hl : l ∈ proveLabels) (hq : ∀ s ∈ busyStatics, s.1 ≠ l) {n : Nat}
    (hn : n ≤ 0x4000) : Read (addrOf l, n) := by
  have h := read_part hF hl hq (o := 0) (n := n) (by omega)
  rwa [show addrOf l + BitVec.ofNat 64 0 = addrOf l from BitVec.add_zero _] at h

theorem read_tables (hF : HostFacts G C) {tb : List (Label × List UInt8)} (h : ∀ t ∈ tb, t ∈ proveImageAll.tables) :
    ∀ r ∈ tableRegions tb, Read r := fun r hr ↦ by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  exact read_obj hF (table_label (h t ht)) (tables_calm t (h t ht)) (prove_fits.tables t (h t ht))

theorem read_vtables (hF : HostFacts G C) {vs : List (Label × Label)}
    (h : ∀ v ∈ vs, (v.1, vtableCall, v.2) ∈ proveImageAll.slots) : ∀ r ∈ vtableRegions (dispatchVtables vs), Read r :=
  fun r hr ↦ by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
  exact read_obj hF (slot_label (h v hv)) (slots_calm _ (h v hv)) (show vtableCall + 8 ≤ 0x4000 by decide)

theorem read_jump (hF : HostFacts G C) {j : Label × List Label} (h : j ∈ proveImageAll.jumps) :
    Read (addrOf j.1, 4 * j.2.length) := read_obj hF (jump_label h) (jumps_calm j h).1 (jumps_calm j h).2

theorem read_index (hF : HostFacts G C) {ls : List Label} (h : ∀ l ∈ ls, l ∈ proveImageAll.tls) :
    ∀ r ∈ tlsIndexRegions (ls.map addrOf), Read r := fun r hr ↦ by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
  exact read_obj hF (tls_label (h l hl)) (tls_calm l (h l hl)) (by decide)

/-- The GOT slot of `__errno_location`. -/
theorem errno_at (hF : HostFacts G C) : (gotAddr "__errno_location").toNat = G "__errno_location" ∧
    160 ≤ G "__errno_location" ∧ G "__errno_location" + 8 ≤ 4744 := by
  obtain ⟨e, h1, h2⟩ := hF.slot "__errno_location" (by decide +kernel)
  rw [e, nat_ofNat (by omega)]
  exact ⟨rfl, h1, h2⟩

theorem errno_read (hF : HostFacts G C) : Read (gotAddr "__errno_location", 8) := by
  obtain ⟨e, h1, h2⟩ := errno_at hF
  refine ⟨by dsimp only; omega, by dsimp only; omega, fun l hl i hi h ↦ ?_, fun q hq hb ↦ ?_⟩
  · obtain ⟨e', h3, h4⟩ := hF.slot l (List.mem_append_right _ hl)
    have hne : ("__errno_location" : Label) ≠ l := fun h ↦ absurd hl (h ▸ by decide +kernel)
    have h5 := (hF.slots "__errno_location" (by decide +kernel) l (List.mem_append_right _ hl)).resolve_left hne
    have := (NativeRustcX64.Sym.inRange_iff (by dsimp only; omega)).mp h
    rw [e', nat_add (by omega)] at this
    dsimp only at this
    omega
  · have := (NativeRustcX64.Sym.inRange_iff (by dsimp only; omega)).mp hq
    dsimp only at this
    rcases hb with (hb | hb | hb | hb) | hb | ⟨s, -, hw⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · have := (win_low hF hw).1
      omega

/-- What the program only reads is not at the lowest bytes. -/
theorem fixed_low (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : 160 ≤ q.toNat := by
  have hn := hF.few
  rcases fixed_inside (windows hF) prove_fits hr with ⟨l, hl, B, e, h1, h2⟩ | ⟨l, hl, rfl⟩
  · have hx : proveLabels.idxOf l < proveLabels.length := List.idxOf_lt_length_of_mem (fixed_labels hl)
    have h2 : B + r.2 ≤ idxAddr proveLabels l + 0x4000 := h2
    have h3 : 0x1000000 ≤ idxAddr proveLabels l ∧ idxAddr proveLabels l + 0x4000 ≤ 0x5000000 := by unfold idxAddr; omega
    rw [e] at hq
    have := rgN hq (by omega)
    omega
  · obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_left _ hl)
    have hq : InRange (gotAddr l) 8 q := hq
    rw [e] at hq
    have := rgN hq (by omega)
    omega

/-! ## The memory -/

variable [End] {rt : Runtime} {L : List (BitVec 64 × Nat)} {σ : RtState} {d : DataMem}

theorem Near.mapped (hN : Near G C es rt L σ d) {a : BitVec 64} {n : Nat} (h0 : 8 ≤ a.toNat) (h : a.toNat + n ≤ 0x40001000) :
    Mapped d a n := fun i hi ↦ by
  have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := a) hi)
  exact hN.some _ (by omega) (by omega)

omit [Kraken.Labels] [End] in
theorem zone_low {q : BitVec 64} (h1 : 8 ≤ q.toNat) (h2 : q.toNat < 0x10000000) : ¬ Zone q := by
  unfold Zone
  omega

omit [End] in
theorem zone_busy (hF : HostFacts G C) {q : BitVec 64} (h : Busy q) : ¬ Zone q := by
  unfold Zone
  rcases h with h | h | ⟨s, -, h⟩
  · omega
  · omega
  · have := win_low hF h
    omega

theorem Near.fixed (hF : HostFacts G C) (hN : Near G C es rt L σ d) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) : d.get? q = (dT G C es).get? q := by
  have h1 := fixed_low hF hr hq
  have h2 := (fixed_off hF hr hq).1
  exact hN.same q (zone_low (by omega) (by omega))

/-- **The image is loaded.** -/
theorem Near.file (hF : HostFacts G C) (hN : Near G C es rt L σ d) : FileAt proveImageAll d :=
  (file_at hF hN.data).of_same fun _ hr _ hq ↦ hN.fixed hF hr hq

theorem Near.loader (hF : HostFacts G C) (hN : Near G C es rt L σ d) (hm : m.dmem = d) :
    LoaderAt proveImageAll (C scratchDtpoffLabel) m :=
  (loader_at (m := { mW G C with dmem := dT G C es }) hF hN.data rfl).of_same fun _ hr _ hq ↦ by
    rw [hm]
    exact hN.fixed hF hr hq

/-- The runtime's bytes: of the heap, or no data. -/
theorem Near.own_at (hN : Near G C es rt L σ d) {q : BitVec 64} (h : σ.own q) :
    (0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000) ∨ q.toNat < 8 ∨ 0x40001000 ≤ q.toNat :=
  (hN.own q h).elim (fun h ↦ .inl (TwoState.own_at h).1) .inr

theorem Near.own_busy (hF : HostFacts G C) (hN : Near G C es rt L σ d) {q : BitVec 64} (hb : Busy q) : ¬ σ.own q := fun h ↦ by
  rcases hN.own q h with h | h
  · exact busy_own hb (fun _ h ↦ (win_low hF h).2) h
  · unfold Far at h
    rcases hb with hb | hb | ⟨s, -, hb⟩
    · omega
    · omega
    · have := win_low hF hb
      omega

theorem Near.hole (hN : Near G C es rt L σ d) : HoleUnmapped d := fun p hp ↦ hN.top p (by
  have hp : 2 ^ 62 ≤ p.toNat := hp.1
  omega)

/-! ## The pool -/

theorem Near.array (hN : Near G C es rt L σ d) {q : BitVec 64} (h : InRange wE (workerBytes * 2) q) :
    d.get? q = (dT G C es).get? q := by
  have := rgN (A := 0x10000310) (n := 48) (Nat.lt_of_lt_of_le h (by decide)) (by decide)
  refine hN.same q ?_
  unfold Zone
  omega

theorem Near.reads_iff (hN : Near G C es rt L σ d) {q : BitVec 64} :
    DispatchReads pE wE 2 cellW d q ↔ DispatchReads pE wE 2 cellW (dT G C es) q :=
  or_congr (ProverX64V3Clmul.Runtime.poolMem_congr (fun _ h ↦ hN.array h) q) Iff.rfl

theorem Near.once (hN : Near G C es rt L σ d) {i : Nat} (hi : i < 2) : ¬ ProverAsm.Runtime.WordAt d (onceAddr wE i) 4 0 := fun h ↦
  once_kept hN.data hi (h.of_agree fun j hj ↦ (hN.array (by
    have e : onceAddr wE i + BitVec.ofNat 64 j = wE + BitVec.ofNat 64 (workerBytes * i + workerOnce + j) := by
      show wE + BitVec.ofNat 64 (workerBytes * i + workerOnce) + BitVec.ofNat 64 j = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]
    refine ProverAsm.Runtime.inRange_add ?_
    have h1 : workerBytes = 24 := rfl
    have h2 : workerOnce + 4 ≤ 24 := by decide
    rw [h1]
    omega)).symm)

theorem Near.start_iff (hN : Near G C es rt L σ d) {q : BitVec 64} : StartMem σ 2 tbE q ↔ StartMem sT 2 tbE q := by
  unfold StartMem
  rw [hN.threads.2]

theorem Near.late_iff (hN : Near G C es rt L σ d) {q : BitVec 64} : LateMem σ 2 tbE q ↔ LateMem sT 2 tbE q :=
  or_congr hN.start_iff Iff.rfl

/-- What a dispatch reads and the threads use, as in `dT`. -/
theorem Near.uses (hN : Near G C es rt L σ d) {q : BitVec 64}
    (h : DispatchReads pE wE 2 cellW d q ∨ WorkerMem σ wE 2 tbE d q) :
    DispatchReads pE wE 2 cellW (dT G C es) q ∨ WorkerMem sT wE 2 tbE (dT G C es) q := by
  rcases h with h | ⟨i, hi, ⟨-, -, h, -⟩ | h⟩ | ⟨h2, h⟩
  · exact .inl (hN.reads_iff.mp h)
  · exact absurd h (hN.once hi)
  · exact .inr (.inl ⟨i, hi, .inr h⟩)
  · exact .inr (.inr ⟨h2, hN.start_iff.mp h⟩)

theorem Near.busy (hF : HostFacts G C) (hT : ThreadFacts C) (hN : Near G C es rt L σ d) {q : BitVec 64}
    (h : DispatchReads pE wE 2 cellW d q ∨ WorkerMem σ wE 2 tbE d q) : Busy q := busy_at hF hT hN.data (hN.uses h)

omit [End] in
/-- A thread's own bytes. -/
theorem tls_byte (hT : ThreadFacts C) {i : Nat} (hi : i < 2) {q : BitVec 64} (h : TlsByte (scW C) i q) :
    (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) := by
  rcases h with h | h
  · have h : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes q := h
    rw [cell_eq hT] at h
    exact local_block hT hi scratch_mem h
  · obtain ⟨l, hl, -, h⟩ := word_local h
    exact local_block hT hi hl h

/-- **The pool is ready**, with two threads. -/
theorem Near.pool (hF : HostFacts G C) (hT : ThreadFacts C) (hN : Near G C es rt L σ d) :
    PoolReady σ 2 pE wE cellW (scW C) d := by
  refine ProverAsm.Runtime.PoolReady.of_agree_lines (pool_readyT hF hT hN.data) hN.threads hN.rt.2.1
    (fun i hi q hq ↦ ?_) (fun q hq _ ↦ hN.same q (zone_busy hF ?_)) (fun _ _ h ↦ absurd h (Nat.lt_irrefl 0))
    (fun b hb _ ↦ by rw [hN.live]; exact List.mem_append_right _ hb) (fun q hq h ↦ .inl ((hN.own q h).resolve_right fun hf ↦ ?_)) (fun b hb ↦ ?_)
    fun q ⟨i, _, hi, hx⟩ ↦ hN.same q ?_
  · have := tls_byte hT hi (.inr hq)
    exact hN.some q (by omega) (by omega)
  · rcases hq with h | ⟨i, hi, h⟩
    · exact reads_busy hF hT hN.data h
    · exact scratch_busy hT ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h⟩
  · unfold Far at hf
    rcases hq with hq | ⟨i, hi, hq⟩
    · have := pool_at hN.data hq
      omega
    · have := tls_byte hT hi hq
      omega
  · rw [hN.live] at hb
    rcases List.mem_append.mp hb with hb | hb
    · refine .inr fun i hi q hq h ↦ ?_
      have h1 := tls_byte hT hi hq
      have h2 := hN.place b hb
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp h
      omega
    · exact .inl hb
  · have := tls_byte hT hi (.inr (.inl hx))
    unfold Zone
    omega

/-! ## The clauses of a call -/

/-- **`RtPre`.** -/
theorem Near.rtPre (hF : HostFacts G C) (hN : Near G C es rt L σ d) (hm : m.dmem = d) (hs : StackAt m S lo R) : RtPre rt S σ m := by
  have h1 := hs.room
  have h2 := hs.top
  have h3 := hs.low
  refine ⟨⟨by rw [hs.rsp, nat_ofNat (by omega)]; omega, by rw [hs.rsp, nat_ofNat (by omega)]; omega, fun i hi ↦ ?_⟩,
    by rw [hm]; exact hN.rt.1, by rw [hm]; exact hN.rt.2.1, fun q hq ho ↦ ?_, by rw [hm]; exact hN.rt.2.2, fun l hl i hi hq ↦ ?_⟩
  · rw [hm]
    have := hs.inside (ProverAsm.Runtime.inRange_add hi)
    exact hN.some _ (by omega) (by omega)
  · have := hs.inside hq
    have := hN.own_at ho
    omega
  · obtain ⟨e, h4, h5⟩ := hF.slot l (List.mem_append_right _ hl)
    have h6 := hs.inside hq
    rw [e, nat_add (by omega)] at h6
    omega

theorem Near.ready_start (hF : HostFacts G C) (hT : ThreadFacts C) (hN : Near G C es rt L σ d) : StartReady σ 2 tbE d := by
  intro h2
  obtain ⟨-, h3, -⟩ := start_ready hF hT hN.data h2
  have hl := hN.loader (m := { mW G C with dmem := d }) hF rfl
  have h4 := (hN.file hF).slot _ start_slots.1
  have h5 := (hN.file hF).slot _ start_slots.2
  refine ⟨fun q hq ↦ ?_, ⟨fun q hq ↦ h3.1 q (hN.start_iff.mp hq), h3.2⟩, fun l hm ↦ hl.got l (got_syms l hm), h4, h5, fun l hm ↦ hl.tls l (thread_tls l hm)⟩
  rcases hq with hq | hq
  · have hb : Busy q := late_busy hF hT (.inl (hN.start_iff.mp hq))
    have hz := zone_busy hF hb
    have hw : q.toNat < 0x40001000 := by
      rcases hb with h | h | ⟨s, -, h⟩
      · omega
      · omega
      · have := win_low hF h
        omega
    unfold Zone at hz
    exact hN.some q (by omega) hw
  · obtain ⟨r, hr, h⟩ := ro_fixed hq
    have h1 := (fixed_off hF hr h).1
    have h2 := fixed_low hF hr h
    exact hN.some q (by omega) (by omega)

/-- **`SharedApart`.** -/
theorem Near.shared (hF : HostFacts G C) (hT : ThreadFacts C) (hN : Near G C es rt L σ d) (hm : m.dmem = d) (hs : StackAt m S lo R)
    (hr : ∀ r ∈ rs, ∀ q, InRange r.1 r.2 q → CalmAt σ q) : SharedApart σ S pE wE 2 cellW (scW C) rs m [] := by
  have hs0 : StackAt { m with dmem := dT G C es } S lo R := ⟨hs.rsp, hs.room, hs.low, hs.top⟩
  obtain ⟨-, s2, s3, -, s5, -⟩ := FreeRegs.shared (rs := []) hF hT hN.data rfl (fun _ h ↦ absurd h List.not_mem_nil) hs0
  unfold SharedApart
  rw [hm]
  refine ⟨fun q hq ↦ ?_, s2, s3, fun q hq ↦ ?_, fun h2 q hq ↦ ?_, hN.ready_start hF hT⟩
  · obtain ⟨h1, h2⟩ := (((hN.pool hF hT).1.2.1 (Nat.le_refl _)).statics q hq)
    rintro (h | h | h | h)
    · exact h1 (.inl h)
    · exact h1 (.inr (.inl h))
    · exact h1 (.inr (.inr h))
    · exact h2 h
  · have hb := hN.busy hF hT hq
    refine ⟨fun h ↦ busy_area (fun _ h ↦ (win_low hF h).2) hb (hs.area h), hN.own_busy hF hb, busy_got hF hb, ?_⟩
    rintro ⟨r, h, hin⟩
    rcases List.mem_append.mp h with h | h
    · exact reads_cell hF hT hN.data (hN.uses hq) ⟨r, h, hin⟩
    · exact (hr r h q hin).1 hb
  · obtain ⟨h1, h3, h4, h5, -⟩ := s5 h2 q hq
    obtain ⟨r0, hr0, hin0⟩ := ro_fixed hq
    have h6 := (fixed_off hF hr0 hin0).1
    have h8 := fixed_low hF hr0 hin0
    refine ⟨h1, fun h ↦ ?_, h4, h5, fun r h hin ↦ ?_⟩
    · have := hN.own_at h
      omega
    have h7 := (hr r h q hin).2.2.1
    omega

omit [End] in
/-- **`PanicFree`**, with the scratches. -/
theorem Near.panic (hF : HostFacts G C) (hT : ThreadFacts C) (hs : StackAt m S lo R)
    (hr : ∀ r ∈ rs, ∀ q, InRange r.1 r.2 q → CalmAt σ q) : PanicFree S (rs ++ (scW C).regions 2) m := by
  have h := FreeRegs.panic (rs := []) hF hT (fun _ h ↦ absurd h List.not_mem_nil) hs
  refine ⟨h.1, fun q hq ⟨r, h', hin⟩ ↦ ?_⟩
  rcases List.mem_append.mp h' with h' | h'
  · obtain ⟨r0, hr0, hq⟩ := hq
    obtain rfl := List.mem_singleton.mp hr0
    exact (hr r h' q hin).1 (.inr (.inr (static_win hF dispatch_mem.2.2 hq)))
  · exact h.2 q hq ⟨r, h', hin⟩

/-- **`RegionsRo`.** -/
theorem Near.regionsRo (hF : HostFacts G C) (hN : Near G C es rt L σ d) (hr : ArgsN σ rs lo R) (hts : ∀ t ∈ ts, Read t) (hs : StackAt m S lo R) :
    RegionsRo σ m S rs ts := by
  have h2 := hs.top
  refine ⟨⟨fun r h ↦ ?_, hr.apart⟩, fun t ht ↦ ?_, fun t ht r h ↦ ?_⟩
  · obtain ⟨p1, p2, p3⟩ := hr.place r h
    exact ⟨hs.off (by unfold NoWrap; omega) p3, fun _ hi ↦ (hr.calm r h _ (ProverAsm.Runtime.inRange_add hi)).2.1,
      got_free hF fun q hq ↦ Nat.le_trans (by decide) (hr.calm r h q hq).2.2.1⟩
  · obtain ⟨h0, h1, h3, -⟩ := hts t ht
    refine ⟨hs.low_off h1, fun i hi ho ↦ ?_, h3⟩
    have h4 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := t.1) hi)
    have h5 := hN.own_at (q := t.1 + BitVec.ofNat 64 i) ho
    omega
  · obtain ⟨h0, h1, -⟩ := hts t ht
    obtain ⟨p1, p2, p3⟩ := hr.place r h
    exact .inl (by omega)

omit [End] in
/-- **`ScratchPre`** for arguments and read-only regions. -/
theorem scratch_near (hT : ThreadFacts C) (hr : ∀ r ∈ rs, (∀ q, InRange r.1 r.2 q → CalmAt σ q) ∨ Read r) : ScratchPre 2 (scW C) rs :=
  fun q hq ⟨r, h, hin⟩ ↦ (hr r h).elim (fun h ↦ (h q hin).1 (scratch_busy hT hq)) fun h ↦ h.2.2.2 q hin (scratch_busy hT hq)

/-- **`RodataSafe`.** -/
theorem Near.rodata (hN : Near G C es rt L σ d) (hts : ∀ t ∈ ts, 160 ≤ t.1.toNat ∧ t.1.toNat + t.2 ≤ 0x5000000) :
    RodataSafe σ pE wE 2 d ts := fun r hr ↦ by
  obtain ⟨h0, h1⟩ := hts r hr
  have key : ∀ i < r.2, (r.1 + BitVec.ofNat 64 i).toNat < 0x5000000 := fun i hi ↦ by
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := r.1) hi)
    omega
  refine ⟨hN.mapped (by omega) (by omega), fun i hi ↦ ⟨fun ho ↦ ?_, fun hp ↦ ?_⟩⟩
  · have := key i hi
    have h3 := hN.own_at ho
    have h4 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := r.1) hi)
    omega
  · have := key i hi
    have := pool_at hN.data ((ProverX64V3Clmul.Runtime.poolMem_congr (fun _ h ↦ hN.array h) _).mp hp)
    omega

omit [End] in
/-- **No scratch is on the stack**, region by region. -/
theorem scratch_offStack (hT : ThreadFacts C) (hs : StackAt m S lo R) : ∀ r ∈ (scW C).regions 2, OffStack m S r.1 r.2 :=
  fun r hr ↦ by
  have h1 := hs.low
  have h2 := hs.top
  have h3 := hs.room
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  have hi : i < 2 := List.mem_range.mp hi
  rcases List.mem_cons.mp hr with rfl | hr
  · have h := local_block hT hi scratch_mem (q := tbE i + addrOf scratchDtpoffLabel) (by
      unfold InRange
      rw [BitVec.sub_self]
      decide)
    rw [← cell_eq hT] at h
    have h : (0x30000000 ≤ (scratchCell ((scW C).tbs i) (scW C).off).toNat ∧ (scratchCell ((scW C).tbs i) (scW C).off).toNat < 0x30000098) ∨
      (0x10000390 ≤ (scratchCell ((scW C).tbs i) (scW C).off).toNat ∧ (scratchCell ((scW C).tbs i) (scW C).off).toNat < 0x10000428) := h
    have hc : scratchCellBytes = 40 := rfl
    exact hs.off (by unfold NoWrap; dsimp only; omega) (by dsimp only; omega)
  · obtain rfl := List.mem_singleton.mp hr
    have hl : lineBlock ((scW C).lines i) = (0x40#64, 0) := rfl
    rw [hl]
    exact hs.off (by unfold NoWrap; decide) (.inl (by
      have : (0x40#64).toNat = 0x40 := rfl
      dsimp only
      omega))

omit [End] in
/-- A scratch's region is apart from a region of the image. -/
theorem scratch_read (hT : ThreadFacts C) {r t : BitVec 64 × Nat} (hr : r ∈ (scW C).regions 2) (ht : Read t) :
    Apart r.1 r.2 t.1 t.2 := by
  have h1 := ht.1
  have h2 := ht.2.1
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  have hi : i < 2 := List.mem_range.mp hi
  rcases List.mem_cons.mp hr with rfl | hr
  · have h := local_block hT hi scratch_mem (q := tbE i + addrOf scratchDtpoffLabel) (by
      unfold InRange
      rw [BitVec.sub_self]
      decide)
    rw [← cell_eq hT] at h
    have h : (0x30000000 ≤ (scratchCell ((scW C).tbs i) (scW C).off).toNat ∧ (scratchCell ((scW C).tbs i) (scW C).off).toNat < 0x30000098) ∨
      (0x10000390 ≤ (scratchCell ((scW C).tbs i) (scW C).off).toNat ∧ (scratchCell ((scW C).tbs i) (scW C).off).toNat < 0x10000428) := h
    exact .inr (by dsimp only; omega)
  · obtain rfl := List.mem_singleton.mp hr
    have hl : lineBlock ((scW C).lines i) = (0x40#64, 0) := rfl
    rw [hl]
    exact .inl (show 0x40 + 0 ≤ _ by omega)

/-! ## The image in the memory -/

theorem Near.tables (hF : HostFacts G C) (hN : Near G C es rt L σ d) (hm : m.dmem = d) (hs : StackAt m S lo R)
    {tb : List (Label × List UInt8)} (ht : ∀ t ∈ tb, t ∈ proveImageAll.tables) : TablesAt m S tb := fun t h ↦ by
  have hr : Read (addrOf t.1, t.2.length) := read_obj hF (table_label (ht t h)) (tables_calm t (ht t h)) (prove_fits.tables t (ht t h))
  have ho : OffStack m S (addrOf t.1) t.2.length := hs.low_off hr.2.1
  have h0 := hr.1
  have h1 := hr.2.1
  dsimp only at h0 h1
  exact ⟨by rw [hm]; exact (hN.file hF).table t (ht t h), by rw [hm]; exact hN.mapped (a := addrOf t.1) (by omega) (by omega), ho.1, ho.2⟩

theorem Near.index (hF : HostFacts G C) (hN : Near G C es rt L σ d) {l : Label} (hl : l ∈ proveImageAll.tls) : TlsIndexAt d (addrOf l) := by
  obtain ⟨h1, h2, -⟩ := read_obj hF (tls_label hl) (tls_calm l hl) (n := 16) (by decide)
  dsimp only at h1 h2
  exact ⟨hN.mapped (by omega) (by omega), by unfold NoWrap; omega, (hN.loader (m := { mW G C with dmem := d }) hF rfl).tls l hl⟩

theorem Near.vtable (hF : HostFacts G C) (hN : Near G C es rt L σ d) {vs : List (Label × Label)} {o : Nat}
    (ho : ∀ v ∈ vs, (v.1, o, v.2) ∈ proveImageAll.slots) {v : Label × Label} (hv : v ∈ vs) :
    VtableSlotAt d (addrOf v.1) o (Kraken.label! v.2) := by
  obtain ⟨-, h1, -⟩ := read_obj hF (slot_label (ho v hv)) (slots_calm _ (ho v hv)) (prove_fits.slots (v.1, o, v.2) (ho v hv))
  dsimp only at h1
  exact ⟨(hN.file hF).slot (v.1, o, v.2) (ho v hv), by unfold NoWrap; omega⟩

/-- One slot, by its entry of the image. -/
theorem Near.slot (hF : HostFacts G C) (hN : Near G C es rt L σ d) {l f : Label} {o : Nat} (h : (l, o, f) ∈ proveImageAll.slots) : VtableSlotAt d (addrOf l) o (Kraken.label! f) :=
  hN.vtable hF (vs := [(l, f)]) (o := o) (v := (l, f)) (fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact h) List.mem_cons_self

/-- **A jump table of the image.** -/
theorem Near.jump (hF : HostFacts G C) (hN : Near G C es rt L σ d) {j : Label × List Label} (hj : j ∈ proveImageAll.jumps) :
    JumpTab d j.1 j.2.length fun i ↦ j.2.getD i "" := fun i hi ↦ by
  obtain ⟨v, h1, h2⟩ := (hN.file hF).jump j hj i hi
  refine ⟨v, h1, ?_⟩
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact h2

/-- **`OnceErrnoSlot`.** -/
theorem Near.errno (hF : HostFacts G C) (hN : Near G C es rt L σ d) (hm : m.dmem = d) (hs : StackAt m S lo R) : OnceErrnoSlot S m := by
  obtain ⟨e, h1, h2⟩ := errno_at hF
  refine ⟨by rw [hm]; exact hN.mapped (by omega) (by omega), by unfold NoWrap; omega, fun i hi h ↦ ?_⟩
  have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := gotAddr "__errno_location") hi)
  have h3 := hs.inside h
  have h4 := hs.low
  omega

/-- The dispatcher's `IN_TASK` is `0`. -/
theorem Near.inTask (hF : HostFacts G C) (hT : ThreadFacts C) (hN : Near G C es rt L σ d) : ProverAsm.Runtime.WordAt d itT 1 0 := by
  have hi := it_at hT
  refine ProverAsm.Witness.TranscriptTier.wordAt1 (b := 0) fun i h ↦ ?_
  obtain rfl : i = 0 := by
    have : i < 1 := h
    omega
  refine (congrArg _ (BitVec.add_zero itT)).trans ((hN.same itT ?_).trans (it_clear hF hT hN.data))
  unfold Zone
  omega

omit [End] in
theorem it_busy (hT : ThreadFacts C) : Busy itT := .inr (.inl (it_at hT))

end

#guard_axioms Near.pool
#guard_axioms Near.shared
#guard_axioms Near.regionsRo
#guard_axioms Near.rtPre

end ProverAsm.Witness.TwoState
