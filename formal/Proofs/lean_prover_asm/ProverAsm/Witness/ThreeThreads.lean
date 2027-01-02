module

public import ProverAsm.Witness.LaterCall
public import ProverAsm.Runtime.Witness
import ProverAsm.Heavy

/-!
# Three threads between two calls: worker 1 has started, worker 2 has not

`three_ready`: on a host with the addresses of `Witness/LaterCall.lean`, a state with `KeptState` whose pool has three threads. Worker `1` has published its handle and worker `2` has
not. `three_late`: worker `2` starts there (`Late`).

- The state is that of `LaterCall`, but `TOPOLOGY` says three, and the workers' array is a new one of three entries. Worker `1`'s record and block are as there, with its `CURRENT`, its
  number and its handle set.
- The new array is at `0x21000000`, worker `2`'s record at `0x21001000` and its block of thread-local storage at `0x21002000`, above the small host's heap. The old array of two
  entries stays a live block that nothing names.
- The runtime is `trivialRuntimeAt`: its invariant says only where the threads' blocks and records are, and `ThreadRec` of each worker. It does not say that the small host's allocator
  works on this memory.

**This shows consistency only. It says nothing of a real process**, and not that a run leads to this state.
-/

namespace ProverAsm.Witness.ThreeThreads

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Witness.EntryProve (HostFacts tbP cell_at region_at)
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.WarmProve (ThreadFacts warmLocals memW cellW)
open ProverAsm.Witness.LaterCall
open ProverAsm.Runtime.LibcWitness.Two (End σ2 tbE pE wE own2 live2 lines no_line)
open ProverAsm.Runtime.Witness (trivialRuntimeAt)
open ProverAsm.Statement.Commit.X64 (InRegions PoolReady Scratches)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)

local notation "WA" => ProverAsm.Runtime.WordAt

@[expose] public section

/-- The workers' array. -/
abbrev arr : BitVec 64 := 0x21000000#64
/-- Worker `2`'s record, its block of thread-local storage, and its start block. -/
abbrev rec2 : BitVec 64 := 0x21001000#64
abbrev tb2 : BitVec 64 := 0x21002000#64
abbrev arg2 : BitVec 64 := 0x210020A0#64

/-- Each thread's block of thread-local storage, and each worker's record. -/
def tbs3 (i : Nat) : BitVec 64 := if i = 2 then tb2 else tbE i
def thr3 (i : Nat) : BitVec 64 := if i = 2 then rec2 else σ2.thr i

/-- What the runtime owns: `CURRENT` of worker `2` and its start block too. -/
def Own3 (q : BitVec 64) : Prop := σL.own q ∨ (0x21002098 ≤ q.toNat ∧ q.toNat < 0x210020A8)

/-- The runtime's state. -/
def σ3 : RtState where
  own := Own3
  live := (arr, 72) :: (rec2, 48) :: σL.live
  tls := tbs3
  thr := thr3
  arg i := if i = 2 then arg2 else σL.arg i

/-- The runtime. -/
abbrev rt3 : Runtime := trivialRuntimeAt 0x98#64 tbs3 thr3

/-- The byte `i` of a word `v`. -/
def dig (v i : Nat) : UInt8 := UInt8.ofNat (v / 256 ^ i)

/-- **The bytes of the new blocks**, `o` from the array's address. `s`: worker `2` has started. -/
def win (s : Bool) (C : Label → Nat) (o : Nat) : UInt8 :=
  if o = 8 then 3
  else if 24 ≤ o ∧ o < 32 then dig 0x10000350 (o - 24)
  else if 48 ≤ o ∧ o < 56 then dig (if s then 0x21001000 else 0) (o - 48)
  else if 56 ≤ o ∧ o < 64 then dig (if s then 0 else 3) (o - 56)
  else if o = 0x2000 + C scratchDtpoffLabel + 16 then 0x40
  else if 0x2000 + C workerIdDtpoffLabel ≤ o ∧ o < 0x2000 + C workerIdDtpoffLabel + 8 then dig (if s then 2 else 0) (o - (0x2000 + C workerIdDtpoffLabel))
  else if 0x2098 ≤ o ∧ o < 0x20A0 then dig (if s then 0x21001010 else 0) (o - 0x2098)
  else if 0x20A0 ≤ o ∧ o < 0x20A8 then dig 0x21001000 (o - 0x20A0)
  else 0

variable [Kraken.Labels] [End]

open Classical in
/-- **The memory's byte at `p`**: `TOPOLOGY`'s first word, the pool's words on its workers, worker `1`'s number and `CURRENT`, the new blocks, and the bytes of `LaterCall`. -/
noncomputable def byt3 (s : Bool) (G C : Label → Nat) (p : BitVec 64) : UInt8 :=
  if InRange (addrOf topologyLabel) 8 p then dig 3 (p - addrOf topologyLabel).toNat
  else if 0x100002C0 ≤ p.toNat ∧ p.toNat < 0x100002C8 then dig 0x21000000 (p.toNat - 0x100002C0)
  else if 0x100002C8 ≤ p.toNat ∧ p.toNat < 0x100002D0 then dig 3 (p.toNat - 0x100002C8)
  else if 0x10000390 + C workerIdDtpoffLabel ≤ p.toNat ∧ p.toNat < 0x10000390 + C workerIdDtpoffLabel + 8 then dig 1 (p.toNat - (0x10000390 + C workerIdDtpoffLabel))
  else if 0x10000428 ≤ p.toNat ∧ p.toNat < 0x10000430 then dig 0x10000360 (p.toNat - 0x10000428)
  else if 0x21000000 ≤ p.toNat ∧ p.toNat < 0x21003000 then win s C (p.toNat - 0x21000000)
  else ((dL G C).get? p).getD 0

/-- The data memory. -/
noncomputable def d3 (s : Bool) (G C : Label → Nat) : DataMem := writeBytes ∅ 0#64 (fun i ↦ byt3 s G C (BitVec.ofNat 64 i)) 0x40001000

/-- The machine at the return, and after worker `2`'s start. -/
noncomputable def m3 (s : Bool) (G C : Label → Nat) : MachineData := { mL G C with dmem := d3 s G C }

/-- The three scratches, all empty. -/
def sc3 (C : Label → Nat) : Scratches := ⟨tbs3, C scratchDtpoffLabel, lines⟩

/-- The new bytes that the process keeps. -/
def New3 (p : BitVec 64) : Prop := (0x21000000 ≤ p.toNat ∧ p.toNat < 0x21000048) ∨ (0x21001000 ≤ p.toNat ∧ p.toNat < 0x21001030) ∨ (0x21002000 ≤ p.toNat ∧ p.toNat < 0x21002098)

end

@[expose] public section

/-- **The memory that the process keeps.** -/
def mem3 [Host] [End] (G C : Label → Nat) (p : BitVec 64) : Prop := memL G C p ∨ New3 p

end

/-- Takes each `if` by `omega`. -/
local macro "ites" : tactic => `(tactic| repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]))

public section

section
variable [Host] [End] {G C : Label → Nat} {s : Bool}

/-! ## The memory -/

theorem d3_get (p : BitVec 64) : (d3 s G C).get? p = if p.toNat < 0x40001000 then some (byt3 s G C p) else none := by
  rw [d3, get?_writeBytes _ _ _ _ _ (by decide), BitVec.sub_zero, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem d3_some {p : BitVec 64} (h : p.toNat < 0x40001000) : ((d3 s G C).get? p).isSome := by
  rw [d3_get, ite_eq_left h]
  rfl

theorem d3_mapped {A n : Nat} (h : A + n ≤ 0x40001000) : Mapped (d3 s G C) (BitVec.ofNat 64 A) n := fun i hi ↦
  d3_some (by rw [nat_add (by omega)]; omega)

omit [Host] [End] in
private theorem lt_of_some {d : DataMem} {f : BitVec 64 → UInt8} {p : BitVec 64} (e : d.get? p = if p.toNat < 0x40001000 then some (f p) else none) (h : (d.get? p).isSome) :
    p.toNat < 0x40001000 := by
  by_contra hc
  rw [e, ite_eq_right hc] at h
  cases h

theorem d3_kept : Kept (dL G C) (d3 s G C) := fun p h ↦ d3_some (lt_of_some (dL_get p) h)

theorem d3_late : Kept (d3 false G C) (d3 true G C) := fun p h ↦ d3_some (lt_of_some (d3_get p) h)

omit [Host] [End] in
theorem topo_static : ((topologyLabel, 24) : Label × Nat) ∈ proveImageAll.statics := WarmProve.dispatch_statics _ List.mem_cons_self

omit [End] in
theorem topo_low (hF : HostFacts G C) {p : BitVec 64} (h : InRange (addrOf topologyLabel) 24 p) : p.toNat < 0x5000000 := by
  have h1 := WarmProve.static_rg hF topo_static h
  have h2 := WarmProve.static_at hF topo_static
  dsimp only at h1 h2
  omega

omit [End] in
theorem wid_le (hT : ThreadFacts C) : C workerIdDtpoffLabel + 8 ≤ 152 ∧ C scratchDtpoffLabel + 40 ≤ 152 ∧
    (C workerIdDtpoffLabel + 8 ≤ C scratchDtpoffLabel ∨ C scratchDtpoffLabel + 40 ≤ C workerIdDtpoffLabel) :=
  ⟨(hT.addr _ WarmProve.worker_mem).2, (hT.addr _ WarmProve.scratch_mem).2, hT.apart _ WarmProve.worker_mem _ WarmProve.scratch_mem WarmProve.scratch_worker⟩

/-- The addresses from the heap on that are not as in `LaterCall`. -/
def Hit (C : Label → Nat) (n : Nat) : Prop := (0x100002C0 ≤ n ∧ n < 0x100002D0) ∨ (0x10000390 + C workerIdDtpoffLabel ≤ n ∧ n < 0x10000390 + C workerIdDtpoffLabel + 8) ∨
  (0x10000428 ≤ n ∧ n < 0x10000430) ∨ (0x21000000 ≤ n ∧ n < 0x21003000)

theorem d3_off {p : BitVec 64} (h : ¬ InRange (addrOf topologyLabel) 8 p) (h' : ¬ Hit C p.toNat) : (d3 s G C).get? p = (dL G C).get? p := by
  unfold Hit at h'
  rw [d3_get]
  by_cases hp : p.toNat < 0x40001000
  · rw [ite_eq_left hp]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (dL_some (bp := 0x10100750) (G := G) (C := C) hp)
    unfold byt3
    rw [ite_eq_right h, hx]
    ites
    rfl
  · rw [ite_eq_right hp]
    show none = (dB 0x10100750 G C).get? p
    rw [dL_get, ite_eq_right hp]

theorem d3_high (hF : HostFacts G C) {p : BitVec 64} (h : 0x5000000 ≤ p.toNat) (h' : ¬ Hit C p.toNat) : (d3 s G C).get? p = (dL G C).get? p :=
  d3_off (fun hx ↦ by have := topo_low hF (Nat.lt_of_lt_of_le hx (by decide)); omega) h'

theorem d3_low {p : BitVec 64} (h : ¬ InRange (addrOf topologyLabel) 8 p) (h' : p.toNat < 0x10000000) : (d3 s G C).get? p = (dL G C).get? p :=
  d3_off h (by unfold Hit; omega)

/-- A static but `TOPOLOGY` is as in `LaterCall`. -/
theorem d3_static (hF : HostFacts G C) {l : Label × Nat} (hl : l ∈ proveImageAll.statics) (hne : l ≠ (topologyLabel, 24)) {q : BitVec 64} (hq : InRange (addrOf l.1) l.2 q) :
    (d3 s G C).get? q = (dL G C).get? q := by
  have h1 := WarmProve.static_rg hF hl hq
  have h2 := WarmProve.static_at hF hl
  exact d3_low (fun hx ↦ hne (WarmProve.static_one hF hl topo_static hq (Nat.lt_of_lt_of_le hx (by decide)))) (by omega)

theorem st3 (hF : HostFacts G C) {l : Label} {k o n v : Nat} (hl : (l, k) ∈ proveImageAll.statics) (hne : (l, k) ≠ (topologyLabel, 24)) (hn : o + n ≤ k)
    (h : WA (dL G C) (addrOf l + BitVec.ofNat 64 o) n v) : WA (d3 s G C) (addrOf l + BitVec.ofNat 64 o) n v :=
  h.of_agree fun i hi ↦ by
    refine d3_static hF hl hne ?_
    show InRange (addrOf l) k _
    rw [ProverAsm.Runtime.add_ofNat_add]
    have h2 := (WarmProve.static_at hF hl).2.2.2
    exact ProverAsm.Runtime.inRange_add (by dsimp only at h2; omega)

theorem st30 (hF : HostFacts G C) {l : Label} {k n v : Nat} (hl : (l, k) ∈ proveImageAll.statics) (hne : (l, k) ≠ (topologyLabel, 24)) (hn : n ≤ k)
    (h : WA (dL G C) (addrOf l) n v) : WA (d3 s G C) (addrOf l) n v :=
  h.of_agree fun i hi ↦ d3_static hF hl hne (show InRange (addrOf l) k _ from ProverAsm.Runtime.inRange_add (by omega))

/-- What the program only reads is as in `LaterCall`. -/
theorem d3_fixed (hF : HostFacts G C) (hX : InWindows) {r : BitVec 64 × Nat} (hr : r ∈ entryImage.fixed) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    (d3 s G C).get? q = (dL G C).get? q :=
  d3_low (fun hx ↦ (linkL hF hX).off r hr (addrOf topologyLabel, 24) (List.mem_map.2 ⟨_, List.mem_append_left _ topo_static, rfl⟩) q hq (Nat.lt_of_lt_of_le hx (show 8 ≤ 24 by decide)))
    (region_lt hF hX (List.mem_append_left _ hr) hq)

/-- A word from the heap on, from its bytes. -/
theorem word3 (hF : HostFacts G C) {A n v : Nat} (hv : v < 256 ^ n) (h0 : 0x5000000 ≤ A) (hA : A + n ≤ 0x40001000)
    (h : ∀ i < n, ∀ p : BitVec 64, p.toNat = A + i → ¬ InRange (addrOf topologyLabel) 8 p → byt3 s G C p = dig v i) : WA (d3 s G C) (BitVec.ofNat 64 A) n v :=
  wordAt_of_digits hv fun i hi ↦ by
    have e := nat_add (A := A) (i := i) (by omega)
    rw [d3_get, ite_eq_left (by omega), h i hi _ e fun hx ↦ by have := topo_low hF (Nat.lt_of_lt_of_le hx (by decide)); omega]
    rfl

/-- A word of the new blocks, from its bytes. -/
theorem wordW (hF : HostFacts G C) (hT : ThreadFacts C) {o n v : Nat} (hv : v < 256 ^ n) (ho : o + n ≤ 0x3000) (h : ∀ i < n, win s C (o + i) = dig v i) :
    WA (d3 s G C) (BitVec.ofNat 64 (0x21000000 + o)) n v := by
  have hw := wid_le hT
  refine word3 hF hv (by omega) (by omega) fun i hi p e hx ↦ ?_
  unfold byt3
  rw [ite_eq_right hx]
  ites
  rw [← h i hi]
  exact congrArg (win s C) (by omega)

/-! ## The words of the workers -/

omit [Host] [End] in
theorem dig_zero (i : Nat) : dig 0 i = 0 := by
  unfold dig
  rw [Nat.zero_div]
  rfl

theorem once0 (hF : HostFacts G C) (hT : ThreadFacts C) : WA (d3 s G C) (onceAddr arr 0) 4 3 :=
  wordW hF hT (o := 8) (by decide) (by decide) fun i hi ↦ by
    have hw := wid_le hT
    unfold win
    by_cases h : i = 0
    · subst h
      exact (ite_eq_left rfl).trans (by decide)
    · ites
      have hd : ∀ i < 4, i ≠ 0 → 0 = dig 3 i := by decide
      exact hd i hi h

theorem once1 (hF : HostFacts G C) (hT : ThreadFacts C) : WA (d3 s G C) (onceAddr arr 1) 4 0 :=
  wordW hF hT (o := 32) (by decide) (by decide) fun i hi ↦ by
    have hw := wid_le hT
    unfold win
    ites
    exact (dig_zero i).symm

theorem once2 (hF : HostFacts G C) (hT : ThreadFacts C) : WA (d3 s G C) (onceAddr arr 2) 4 (if s then 0 else 3) :=
  wordW hF hT (o := 56) (by cases s <;> decide) (by decide) fun i hi ↦ by
    have hw := wid_le hT
    unfold win
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem thread1 (hF : HostFacts G C) (hT : ThreadFacts C) : threadOf (d3 s G C) arr 1 = Two.recA := by
  have h : WA (d3 s G C) (arr + BitVec.ofNat 64 (workerBytes * 1)) 8 0x10000350 :=
    wordW hF hT (o := 24) (by decide) (by decide) fun i hi ↦ by
      unfold win
      rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  unfold threadOf
  rw [h.2]

theorem thread2 (hF : HostFacts G C) (hT : ThreadFacts C) : threadOf (d3 true G C) arr 2 = rec2 := by
  have h : WA (d3 true G C) (arr + BitVec.ofNat 64 (workerBytes * 2)) 8 0x21001000 :=
    wordW hF hT (o := 48) (by decide) (by decide) fun i hi ↦ by
      unfold win
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
      rfl
  unfold threadOf
  rw [h.2]

theorem off0 (hF : HostFacts G C) (hT : ThreadFacts C) : ¬ WA (d3 s G C) (onceAddr arr 0) 4 0 := fun h ↦ absurd (h.2.symm.trans (once0 hF hT).2) (by decide)

theorem off2 (hF : HostFacts G C) (hT : ThreadFacts C) : ¬ WA (d3 false G C) (onceAddr arr 2) 4 0 := fun h ↦ absurd (h.2.symm.trans (once2 hF hT).2) (by decide)

/-- Only worker `1` has published its handle. -/
theorem started (hF : HostFacts G C) (hT : ThreadFacts C) {i : Nat} (hi : i < 3) (h : WA (d3 false G C) (onceAddr arr i) 4 0) : i = 1 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · exact absurd h (off0 hF hT)
  · rfl
  · exact absurd h (off2 hF hT)

omit [End] in
theorem id_addr (hT : ThreadFacts C) : tbs3 1 + addrOf workerIdDtpoffLabel = BitVec.ofNat 64 (0x10000390 + C workerIdDtpoffLabel) ∧
    tbs3 2 + addrOf workerIdDtpoffLabel = BitVec.ofNat 64 (0x21000000 + (0x2000 + C workerIdDtpoffLabel)) := by
  obtain ⟨e, -⟩ := hT.addr _ WarmProve.worker_mem
  dsimp only at e
  rw [show tbs3 1 = BitVec.ofNat 64 0x10000390 by decide, show tbs3 2 = BitVec.ofNat 64 0x21002000 by decide, e, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc]
  exact ⟨rfl, rfl⟩

/-- **Each worker that has published its handle has its number.** -/
theorem ids3 (hF : HostFacts G C) (hT : ThreadFacts C) : WorkerIdsSet 3 arr tbs3 (d3 s G C) := fun i h0 hi h ↦ by
  have hw := wid_le hT
  rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
  · rw [(id_addr hT).1]
    refine word3 hF (by decide) (by omega) (by omega) fun i hi p e hx ↦ ?_
    unfold byt3
    rw [ite_eq_right hx]
    ites
    exact congrArg (dig 1) (by omega)
  · cases s with
    | false => exact absurd h (off2 hF hT)
    | true =>
      rw [(id_addr hT).2]
      refine wordW hF hT (by decide) (by omega) fun i hi ↦ ?_
      unfold win
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
      rfl

/-! ## Where the blocks are -/

omit [Host] [End] in
theorem own3 {q : BitVec 64} (h : Own3 q) : ((0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000) ∧ ¬ (0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000300) ∧
    ¬ (0x10000350 ≤ q.toNat ∧ q.toNat < 0x10000380) ∧ ¬ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428)) ∨ (0x21002098 ≤ q.toNat ∧ q.toNat < 0x210020A8) :=
  h.imp_left fun h ↦ by
    have := own2 (own_sub h)
    exact ⟨this.1, this.2.1, this.2.2.2.1, this.2.2.2.2.1⟩

omit [Host] [End] in
theorem live3 {b : BitVec 64 × Nat} (hb : b ∈ σ3.live) {q : BitVec 64} (h : InRange b.1 b.2 q) :
    (0x21000000 ≤ q.toNat ∧ q.toNat < 0x21000048) ∨ (0x21001000 ≤ q.toNat ∧ q.toNat < 0x21001030) ∨ (0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000380) ∨
      (0x100004D0 ≤ q.toNat ∧ q.toNat < 0x10100750) := by
  rcases List.mem_cons.1 hb with rfl | hb
  · exact .inl (rgN (A := 0x21000000) (n := 72) h (by decide))
  rcases List.mem_cons.1 hb with rfl | hb
  · exact .inr (.inl (rgN (A := 0x21001000) (n := 48) h (by decide)))
  · have := live_atL hb h
    omega

omit [Host] [End] in
theorem old_low : ∀ b ∈ σL.live, 0x10000000 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x20000000 := by
  rw [live_eqL, Two.live_eq2]
  decide

theorem apart3 (hF : HostFacts G C) : LiveApart σ3 (d3 s G C) := by
  obtain ⟨l1, l2, l3⟩ := apartL hF
  refine ⟨fun b hb i hi ho ↦ ?_, List.pairwise_cons.2 ⟨fun b hb ↦ ?_, List.pairwise_cons.2 ⟨fun b hb ↦ ?_, l2⟩⟩, fun b hb ↦ ?_⟩
  · have hq := ProverAsm.Runtime.inRange_add (a := b.1) hi
    rcases ho with ho | ho
    · rcases List.mem_cons.1 hb with rfl | hb
      · have := rgN (A := 0x21000000) (n := 72) hq (by decide)
        have := (own2 (own_sub ho)).1
        omega
      rcases List.mem_cons.1 hb with rfl | hb
      · have := rgN (A := 0x21001000) (n := 48) hq (by decide)
        have := (own2 (own_sub ho)).1
        omega
      · exact l1 b hb i hi ho
    · have := live3 hb hq
      omega
  · rcases List.mem_cons.1 hb with rfl | hb
    · exact .inl (by decide)
    · exact .inr (Nat.le_trans (old_low b hb).2 (by decide))
  · exact .inr (Nat.le_trans (old_low b hb).2 (by decide))
  · rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨d3_mapped (A := 0x21000000) (n := 72) (by decide), by unfold NoWrap; decide, by decide, by decide, by decide, by decide⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨d3_mapped (A := 0x21001000) (n := 48) (by decide), by unfold NoWrap; decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨fun i hi ↦ d3_kept _ ((l3 b hb).1 i hi), (l3 b hb).2⟩

theorem got3 (hF : HostFacts G C) : GotSlots σ3 (d3 s G C) := by
  obtain ⟨g1, -, g3⟩ := (heapL (G := G) (C := C) hF).2.2
  have hg : ∀ {l}, l ∈ runtimeSyms → ∀ i < 8, 160 ≤ (gotAddr l + BitVec.ofNat 64 i).toNat ∧ (gotAddr l + BitVec.ofNat 64 i).toNat < 4744 := fun {l} hl i hi ↦ by
    obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
    rw [e, nat_add (by omega)]
    omega
  refine ⟨fun l hl ↦ ⟨(g1 l hl).1.of_agree fun i hi ↦ ?_, (g1 l hl).2.1, fun i hi ho ↦ ?_⟩, fun b hb ↦ WarmProve.got_off hF fun q hq ↦ ?_, g3⟩
  · have := hg hl i hi
    refine d3_low (fun hx ↦ ?_) (by omega)
    have h1 := WarmProve.static_rg hF topo_static (Nat.lt_of_lt_of_le hx (by decide : 8 ≤ 24))
    have h2 := WarmProve.static_at hF topo_static
    dsimp only at h1 h2
    omega
  · have := hg hl i hi
    have := own3 ho
    omega
  · have := live3 hb hq
    omega

/-- **The runtime**, before and after worker `2`'s start. -/
theorem rt_at3 (hF : HostFacts G C) (hT : ThreadFacts C) : RtAt rt3 σ3 (d3 s G C) := by
  have hw := wid_le hT
  refine ⟨⟨rfl, rfl, fun i h0 hi ↦ ?_⟩, apart3 hF, got3 hF⟩
  have hi : tbs3 i ≠ 0 := hi
  have h3 : i = 1 ∨ i = 2 := by
    by_contra hc
    refine hi ?_
    unfold tbs3 tbE wtls
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  rcases h3 with rfl | rfl
  · have R : ThreadRec 0x98#64 σL (dL G C) 1 := (heapL hF).1.record (by decide) tls_oneL
    have e : tbs3 1 + 0x98#64 = BitVec.ofNat 64 0x10000428 := by decide
    refine ⟨fun q hq ↦ .inl (R.1 q ?_), 0x10000360, ?_, fun _ ↦ by decide, fun h ↦ absurd h (by decide)⟩
    · rwa [show σL.tls 1 = tbs3 1 by decide]
    · show WA (d3 s G C) (tbs3 1 + 0x98#64) 8 0x10000360
      rw [e]
      refine word3 hF (by decide) (by decide) (by decide) fun i hi p e hx ↦ ?_
      unfold byt3
      rw [ite_eq_right hx]
      ites
      exact congrArg (dig 0x10000360) (by omega)
  · have e : tbs3 2 + 0x98#64 = BitVec.ofNat 64 (0x21000000 + 0x2098) := by decide
    refine ⟨fun q hq ↦ .inr ?_, if s then 0x21001010 else 0, ?_, fun h ↦ ?_, fun _ ↦ ⟨fun q hq ↦ .inr ?_, ?_⟩⟩
    · have hq : InRange (tbs3 2 + 0x98#64) 8 q := hq
      rw [e] at hq
      have := rgN hq (by decide)
      omega
    · show WA (d3 s G C) (tbs3 2 + 0x98#64) 8 _
      rw [e]
      refine wordW hF hT (by cases s <;> decide) (by decide) fun i hi ↦ ?_
      unfold win
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        Nat.add_sub_cancel_left]
    · cases s with
      | false => exact absurd rfl h
      | true => decide
    · have := rgN (A := 0x210020A0) (n := 8) (q := q) hq (by decide)
      omega
    · show WA (d3 s G C) (BitVec.ofNat 64 (0x21000000 + 0x20A0)) 8 0x21001000
      refine wordW hF hT (by decide) (by decide) fun i hi ↦ ?_
      unfold win
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-! ## The threads' memory -/

omit [End] in
/-- A thread-local of the thread `i`, by address. -/
theorem local3 (hT : ThreadFacts C) {i : Nat} (hi : i < 3) {l : Label × Nat} (hl : l ∈ warmLocals) {q : BitVec 64} (h : InRange (tbs3 i + addrOf l.1) l.2 q) :
    C l.1 + l.2 ≤ 152 ∧ ((i = 0 ∧ 0x30000000 + C l.1 ≤ q.toNat ∧ q.toNat < 0x30000000 + C l.1 + l.2) ∨
      (i = 1 ∧ 0x10000390 + C l.1 ≤ q.toNat ∧ q.toNat < 0x10000390 + C l.1 + l.2) ∨ (i = 2 ∧ 0x21002000 + C l.1 ≤ q.toNat ∧ q.toNat < 0x21002000 + C l.1 + l.2)) := by
  by_cases h2 : i = 2
  · subst h2
    obtain ⟨e, h1⟩ := hT.addr l hl
    rw [show tbs3 2 = BitVec.ofNat 64 0x21002000 by decide, e, ← BitVec.ofNat_add] at h
    have := rgN h (by omega)
    exact ⟨h1, .inr (.inr ⟨rfl, this⟩)⟩
  · have e : tbs3 i = tbE i := ite_eq_right h2
    rw [e] at h
    have := WarmProve.local_at hT (by omega : i < 2) hl h
    omega

omit [End] in
theorem block3 (hT : ThreadFacts C) {i : Nat} (hi : i < 3) {l : Label × Nat} (hl : l ∈ warmLocals) {q : BitVec 64} (h : InRange (tbs3 i + addrOf l.1) l.2 q) :
    (i = 0 ∧ 0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨ (i = 1 ∧ 0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) ∨ (i = 2 ∧ 0x21002000 ≤ q.toNat ∧ q.toNat < 0x21002098) := by
  have := local3 hT hi hl h
  omega

omit [End] in
theorem cell3 (hT : ThreadFacts C) (i : Nat) : scratchCell (tbs3 i) (C scratchDtpoffLabel) = tbs3 i + addrOf scratchDtpoffLabel :=
  congrArg (tbs3 i + ·) (hT.addr _ WarmProve.scratch_mem).1.symm

omit [End] in
theorem word_local3 {i : Nat} {q : BitVec 64} (h : ThreadWord tbs3 i q) :
    ∃ l ∈ warmLocals, l ≠ (scratchDtpoffLabel, scratchCellBytes) ∧ InRange (tbs3 i + addrOf l.1) l.2 q := by
  rcases h with h | ⟨-, l, hl, h⟩
  · exact ⟨_, WarmProve.worker_mem, WarmProve.scratch_worker, h⟩
  · exact ⟨l, WarmProve.start_mem hl, (WarmProve.locals_diff l hl).1, h⟩

omit [End] in
theorem local_ne3 (hT : ThreadFacts C) {i j : Nat} (hi : i < 3) (hj : j < 3) {a b : Label × Nat} (ha : a ∈ warmLocals) (hb : b ∈ warmLocals) (hab : a ≠ b) {q : BitVec 64}
    (h : InRange (tbs3 i + addrOf a.1) a.2 q) : ¬ InRange (tbs3 j + addrOf b.1) b.2 q := fun h' ↦ by
  have h1 := local3 hT hi ha h
  have h2 := local3 hT hj hb h'
  rcases hT.apart a ha b hb hab with h3 | h3 <;> omega

omit [Host] [End] in
theorem rec_at {i : Nat} (h0 : 0 < i) (hi : i < 3) {q : BitVec 64} (h : InRange (thr3 i) threadBytes q) :
    (i = 1 ∧ 0x10000350 ≤ q.toNat ∧ q.toNat < 0x10000380) ∨ (i = 2 ∧ 0x21001000 ≤ q.toNat ∧ q.toNat < 0x21001030) := by
  rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
  · rw [show thr3 1 = BitVec.ofNat 64 0x10000350 by decide] at h
    exact .inl ⟨rfl, rgN (n := 48) h (by decide)⟩
  · rw [show thr3 2 = BitVec.ofNat 64 0x21001000 by decide] at h
    exact .inr ⟨rfl, rgN (n := 48) h (by decide)⟩

omit [End] in
/-- The threads' own memory: each worker's record and its thread-locals. -/
theorem own_at3 (hT : ThreadFacts C) {q : BitVec 64} (h : LateOwn σ3 3 tbs3 q) :
    (0x10000350 ≤ q.toNat ∧ q.toNat < 0x10000380) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) ∨ (0x21001000 ≤ q.toNat ∧ q.toNat < 0x21001030) ∨
      (0x21002000 ≤ q.toNat ∧ q.toNat < 0x21002098) := by
  rcases h with ⟨i, h0, hi, h | ⟨l, hl, h⟩⟩ | ⟨i, h0, hi, h⟩
  · have := rec_at h0 hi h
    omega
  · have := block3 hT hi (WarmProve.start_mem hl) h
    omega
  · have := block3 hT hi WarmProve.worker_mem h
    omega

omit [End] in
theorem late_at3 (hT : ThreadFacts C) {q : BitVec 64} (h : LateMem σ3 3 tbs3 q) :
    ((0x10000350 ≤ q.toNat ∧ q.toNat < 0x10000380) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) ∨ (0x21001000 ≤ q.toNat ∧ q.toNat < 0x21001030) ∨
      (0x21002000 ≤ q.toNat ∧ q.toNat < 0x21002098)) ∨ StartStatic q := (lateMem_iff.mp h).imp_left (own_at3 hT)

theorem pool_mem3 (hF : HostFacts G C) (hT : ThreadFacts C) {q : BitVec 64} (h : PoolMem pE arr 3 (d3 false G C) q) :
    (0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000300) ∨ (0x21000000 ≤ q.toNat ∧ q.toNat < 0x21000048) ∨ (0x10000378 ≤ q.toNat ∧ q.toNat < 0x1000037C) := by
  rcases h.2 with h | h | ⟨i, hi, hw, h⟩
  · exact .inl (rgN (A := 0x10000080) (n := 640) h (by decide))
  · exact .inr (.inl (rgN (A := 0x21000000) (n := 72) h (by decide)))
  · obtain rfl := started hF hT hi hw
    have h : InRange (threadOf (d3 false G C) arr 1 + BitVec.ofNat 64 threadParker) 4 q := h
    rw [thread1 hF hT] at h
    exact .inr (.inr (rgN (A := 0x10000378) (n := 4) h (by decide)))

/-! ## The scratches -/

theorem scratch3 (hF : HostFacts G C) (hT : ThreadFacts C) {i : Nat} (hi : i < 3) : ScratchAt (d3 s G C) (scratchCell (tbs3 i) (C scratchDtpoffLabel)) (lines i) := by
  have hw := wid_le hT
  by_cases h2 : i = 2
  · subst h2
    have e : scratchCell (tbs3 2) (C scratchDtpoffLabel) = BitVec.ofNat 64 (0x21002000 + C scratchDtpoffLabel) := by
      unfold scratchCell
      rw [show tbs3 2 = BitVec.ofNat 64 0x21002000 by decide, ← BitVec.ofNat_add]
    rw [e]
    refine WarmProve.scratch_at (by omega) fun o ho ↦ ?_
    have e' := nat_ofNat (A := 0x21002000 + C scratchDtpoffLabel + o) (by omega)
    rw [d3_get, ite_eq_left (by omega)]
    refine congrArg some ?_
    unfold byt3
    rw [ite_eq_right fun hx ↦ by have := topo_low hF (Nat.lt_of_lt_of_le hx (by decide)); omega, e']
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    unfold win
    by_cases h : o = 16
    · subst h
      ites
    · rw [ite_eq_right h]
      ites
  · have e : tbs3 i = tbE i := ite_eq_right h2
    have hi2 : i < 2 := by omega
    obtain ⟨h1, h2, h3, ⟨n, h4, h4'⟩, ⟨b, h5, h5'⟩, h6, h7, h8, h9, h10⟩ := ((poolL hF hT).1.2.2.2.1 i hi2).1
    have key : ∀ o < 40, (d3 s G C).get? (scratchCell (tbE i) (C scratchDtpoffLabel) + BitVec.ofNat 64 o) =
        (dL G C).get? (scratchCell (tbE i) (C scratchDtpoffLabel) + BitVec.ofNat 64 o) := fun o ho ↦ by
      have hq : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes (scratchCell (tbE i) (C scratchDtpoffLabel) + BitVec.ofNat 64 o) := ProverAsm.Runtime.inRange_add ho
      rw [WarmProve.cell_eq hT i] at hq ⊢
      have := WarmProve.local_at hT hi2 WarmProve.scratch_mem hq
      dsimp only [scratchCellBytes] at this
      exact d3_high hF (by omega) (by unfold Hit; omega)
    have key' : ∀ (a : Nat) {k n v : Nat}, a + n ≤ 40 → k = a → WA (dL G C) (scratchCell (tbE i) (C scratchDtpoffLabel) + BitVec.ofNat 64 k) n v →
        WA (d3 s G C) (scratchCell (tbE i) (C scratchDtpoffLabel) + BitVec.ofNat 64 k) n v := fun a k n v ha hk h ↦ h.of_agree fun j hj ↦ by
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact key _ (by omega)
    rw [e]
    exact ⟨h1.of_agree fun j hj ↦ key j (by omega), key' 8 (by decide) rfl h2, key' 16 (by decide) rfl h3, ⟨n, key' 24 (by decide) rfl h4, h4'⟩, ⟨b, key' 32 (by decide) rfl h5, h5'⟩, h6, h7,
      fun _ hj ↦ d3_kept _ (h8 _ hj), fun _ hj ↦ d3_kept _ (h9 _ hj), h10⟩

theorem tls3 (hF : HostFacts G C) (hT : ThreadFacts C) : TlsScratch σ3 3 tbs3 (C scratchDtpoffLabel) lines (d3 s G C) := by
  have hc := cell3 (C := C) hT
  have off : ∀ {i l q}, i < 3 → l ∈ warmLocals → InRange (tbs3 i + addrOf l.1) l.2 q → ¬ Own3 q ∧ ∀ b ∈ σ3.live, ¬ InRange b.1 b.2 q := fun hi hl h ↦ by
    have h1 := block3 hT hi hl h
    exact ⟨fun ho ↦ by have := own3 ho; omega, fun b hb hx ↦ by have := live3 hb hx; omega⟩
  intro i hi
  refine ⟨scratch3 hF hT hi, fun h ↦ absurd h (Nat.lt_irrefl 0), fun j hj hij p hp hq ↦ ?_, fun p hp ↦ ⟨?_, no_line⟩, rfl, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hp := hp.resolve_right no_line
    have hq := hq.resolve_right no_line
    rw [hc] at hp hq
    have h1 := block3 hT hi WarmProve.scratch_mem hp
    have h2 := block3 hT hj WarmProve.scratch_mem hq
    omega
  · rw [hc] at hp
    exact (off hi WarmProve.scratch_mem hp).1
  · obtain ⟨l, hl, hne, h⟩ := word_local3 hp
    have hb := block3 hT hi hl h
    refine ⟨d3_some (by omega), (off hi hl h).1, fun j hj h' ↦ ?_⟩
    rw [hc] at h'
    exact local_ne3 hT hi hj hl WarmProve.scratch_mem hne h h'
  · rcases hp with hp | hp
    · rw [hc] at hp
      exact (off hi WarmProve.scratch_mem hp).2
    · obtain ⟨l, hl, -, h⟩ := word_local3 hp
      exact (off hi hl h).2

/-! ## The pool -/

/-- The words of `TOPOLOGY` after the first are as in `LaterCall`. -/
theorem topo_rest (hF : HostFacts G C) {o n : Nat} (ho : 8 ≤ o) (hn : o + n ≤ 24) (h : WA (WarmProve.dW G C) (addrOf topologyLabel + BitVec.ofNat 64 o) n 0) :
    WA (d3 s G C) (addrOf topologyLabel + BitVec.ofNat 64 o) n 0 :=
  h.of_agree fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add]
    have hq : InRange (addrOf topologyLabel) 24 (addrOf topologyLabel + BitVec.ofNat 64 (o + i)) := ProverAsm.Runtime.inRange_add (by omega)
    have h1 := topo_low hF hq
    refine (d3_low (fun hx ↦ ?_) (by omega)).trans (dL_static hF topo_static (by decide +kernel) hq)
    unfold InRange at hx
    rw [BitVec.add_comm, BitVec.add_sub_cancel, nat_ofNat (by omega)] at hx
    omega

theorem topology3 (hF : HostFacts G C) : TopologyAt 3 (d3 s G C) := by
  have h0 : WA (d3 s G C) (addrOf topologyLabel) 8 3 := wordAt_of_digits (by decide) fun i hi ↦ by
    have hq : InRange (addrOf topologyLabel) 8 (addrOf topologyLabel + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
    have h1 := topo_low hF (Nat.lt_of_lt_of_le hq (by decide))
    rw [d3_get, ite_eq_left (by omega)]
    refine congrArg some ?_
    unfold byt3
    rw [ite_eq_left hq, BitVec.add_comm, BitVec.add_sub_cancel, nat_ofNat (by omega)]
    rfl
  exact ⟨3, 0, h0, topo_rest hF (o := 8) (n := 8) (by decide) (by decide) (WarmProve.topo_word hF (by decide) (by decide) (by decide)),
    topo_rest hF (o := 16) (n := 4) (by decide) (by decide) (WarmProve.topo_word hF (by decide) (by decide) (by decide)), rfl, by decide⟩

/-- A word of the `Pool` but those on its workers is as in `LaterCall`. -/
theorem pool_rest (hF : HostFacts G C) (hT : ThreadFacts C) {o n v : Nat} (ho : o + n ≤ 576) (h : WA (dL G C) (pE + BitVec.ofNat 64 o) n v) :
    WA (d3 s G C) (pE + BitVec.ofNat 64 o) n v := by
  have hw := wid_le hT
  have e : pE + BitVec.ofNat 64 o = BitVec.ofNat 64 (0x10000080 + o) := (BitVec.ofNat_add 0x10000080 o).symm
  rw [e] at h ⊢
  refine h.of_agree fun i hi ↦ ?_
  have := nat_add (A := 0x10000080 + o) (i := i) (by omega)
  exact d3_high hF (by omega) (by unfold Hit; omega)

theorem pool_workers (hF : HostFacts G C) : WA (d3 s G C) (pE + BitVec.ofNat 64 poolWorkers) 8 0x21000000 :=
  word3 hF (A := 0x100002C0) (by decide) (by decide) (by decide) fun i hi p e hx ↦ by
    unfold byt3
    rw [ite_eq_right hx, ite_eq_left (by omega)]
    exact congrArg (dig 0x21000000) (by omega)

theorem pool_len (hF : HostFacts G C) : WA (d3 s G C) (pE + BitVec.ofNat 64 poolWorkersLen) 8 3 :=
  word3 hF (A := 0x100002C8) (by decide) (by decide) (by decide) fun i hi p e hx ↦ by
    unfold byt3
    rw [ite_eq_right hx, ite_eq_right (by omega), ite_eq_left (by omega)]
    exact congrArg (dig 3) (by omega)

omit [Host] [End] in
theorem static_facts : ((poolLabel, 16) : Label × Nat) ∈ proveImageAll.statics ∧ ((poolLabel, 16) : Label × Nat) ≠ (topologyLabel, 24) ∧
    ((globalPanicCountLabel, 8) : Label × Nat) ∈ proveImageAll.statics ∧ ((globalPanicCountLabel, 8) : Label × Nat) ≠ (topologyLabel, 24) := by decide +kernel

theorem no_panic3 (hF : HostFacts G C) (hT : ThreadFacts C) : NoPanic (d3 s G C) :=
  st30 hF static_facts.2.2.1 static_facts.2.2.2 (Nat.le_refl 8) (readyL hF hT).panic

theorem pool_pre3 (hF : HostFacts G C) (hT : ThreadFacts C) : PoolPre pE arr 3 (tbs3 0 + addrOf inTaskDtpoffLabel) cellW σ3 (d3 false G C) := by
  have P := (poolL hF hT).1.2.1 (by decide)
  obtain ⟨p1, p2, -, -, p5, p6, p7, -⟩ := P.pool
  have hit := WarmProve.task_at hT
  have hpark : parkerOf (d3 false G C) arr 1 = BitVec.ofNat 64 0x10000378 := by
    show threadOf (d3 false G C) arr 1 + BitVec.ofNat 64 threadParker = _
    rw [thread1 hF hT]
    decide
  exact {
    align := by decide
    closed := P.closed.imp fun _ h ↦ h.imp_right (pool_rest hF hT (by decide))
    pool := ⟨st30 hF static_facts.1 static_facts.2.1 (by decide) p1, st3 hF static_facts.1 static_facts.2.1 (by decide) p2, d3_mapped (A := 0x10000080) (n := 640) (by decide),
      show (0x10000080#64).toNat + 640 ≤ 2 ^ 64 by decide, pool_rest hF hT (by decide) p5, pool_rest hF hT (by decide) p6, pool_rest hF hT (by decide) p7, pool_workers hF, pool_len hF,
      d3_mapped (A := 0x21000000) (n := 72) (by decide), show (0x21000000#64).toNat + 72 ≤ 2 ^ 64 by decide,
      fun q hq ↦ d3_some (by have := pool_mem3 hF hT hq; omega), no_panic3 hF hT⟩
    workers := .inl (by decide)
    statics := fun q hq ↦ by
      have h1 := pool_mem3 hF hT hq
      exact ⟨fun h ↦ by have := WarmProve.statics_at hF hT h; omega, fun h ↦ by have := WarmProve.panic_at hF h; omega⟩
    itApart := fun hq ↦ by
      have h1 := pool_mem3 hF hT hq
      have h2 : (tbs3 0 + addrOf inTaskDtpoffLabel).toNat = 0x30000000 + C inTaskDtpoffLabel := hit.1
      omega
    cellApart := fun i hi hq ↦ by
      have h1 := pool_mem3 hF hT hq
      have h2 := WarmProve.statics_at hF hT (.inr (.inr (ProverAsm.Runtime.inRange_add hi)))
      omega
    own := fun q hq ho ↦ by
      have h1 := pool_mem3 hF hT hq
      have h2 := own3 ho
      omega
    got := fun l hl i hi hq ↦ by
      have h1 := pool_mem3 hF hT hq
      obtain ⟨e, h2, h3⟩ := hF.slot l (List.mem_append_right _ hl)
      rw [e, nat_add (by omega)] at h1
      omega
    parker := fun i hi hw ↦ by
      obtain rfl := started hF hT hi hw
      rw [hpark]
      refine ⟨by unfold NoWrap; decide, fun j hj ↦ ?_⟩
      have e := nat_add (A := 0x10000378) (i := j) (by omega)
      exact ⟨fun h ↦ by have := rgN (A := 0x10000080) (n := 640) h (by decide); omega, fun h ↦ by have := rgN (A := 0x21000000) (n := 72) h (by decide); omega⟩
    parkAligned := fun i _ hi hw ↦ by
      obtain rfl := started hF hT hi hw
      rw [hpark]
      decide }

omit [End] in
/-- What the threads write is off the pool and off what a dispatch reads. -/
theorem late_off3 (hF : HostFacts G C) (hT : ThreadFacts C) : LateOff σ3 pE arr 3 tbs3 cellW := fun _ q hq ↦ by
  have h := late_at3 hT hq
  have hst : ∀ {l : Label × Nat}, l ∈ startStatics → InRange (addrOf l.1) l.2 q → (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∧
      ∀ s ∈ WarmProve.dispatchStatics, ¬ InRange (addrOf s.1) s.2 q := fun {l} hl hi ↦ by
    have h1 := WarmProve.static_rg hF (WarmProve.start_statics l hl) hi
    have h2 := WarmProve.static_at hF (WarmProve.start_statics l hl)
    exact ⟨by omega, fun s hs hi' ↦ WarmProve.start_dispatch l hl s hs (WarmProve.static_one hF (WarmProve.start_statics l hl) (WarmProve.dispatch_statics s hs) hi hi')⟩
  refine ⟨fun h' ↦ ?_, fun h' ↦ ?_, fun h' ↦ ?_, fun h' ↦ ?_⟩
  · have h1 := rgN (A := 0x10000080) (n := 640) h' (by decide)
    rcases h with h | ⟨l, hl, hi⟩
    · omega
    · have := (hst hl hi).1
      omega
  · have h1 := rgN (A := 0x21000000) (n := 72) h' (by decide)
    rcases h with h | ⟨l, hl, hi⟩
    · omega
    · have := (hst hl hi).1
      omega
  · rcases h with h | ⟨l, hl, hi⟩
    · have := WarmProve.statics_at hF hT h'
      omega
    · obtain ⟨h1, h2⟩ := hst hl hi
      rcases h' with h' | h' | h'
      · exact h2 (topologyLabel, 24) List.mem_cons_self (Nat.lt_of_lt_of_le h' (by decide))
      · exact h2 (poolLabel, 16) (List.mem_cons_of_mem _ List.mem_cons_self) (Nat.lt_of_lt_of_le h' (by decide))
      · have h' : InRange (tbs3 0 + addrOf workerIdDtpoffLabel) 8 q := by
          rw [show cellW = tbs3 0 + addrOf workerIdDtpoffLabel from congrArg (· + addrOf workerIdDtpoffLabel) WarmProve.tb_eq] at h'
          exact h'
        have := block3 hT (i := 0) (by decide) WarmProve.worker_mem h'
        omega
  · rcases h with h | ⟨l, hl, hi⟩
    · have := WarmProve.panic_at hF h'
      omega
    · exact (hst hl hi).2 (globalPanicCountLabel, 8) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) h'

/-- **The pool is ready for a dispatch**, with three threads. -/
theorem pool3 (hF : HostFacts G C) (hT : ThreadFacts C) : PoolReady σ3 3 pE arr cellW (sc3 C) (d3 false G C) := by
  obtain ⟨⟨-, -, w1, -, -, w2, -⟩, -⟩ := poolL (G := G) (C := C) hF hT
  have old : (pE, 640) ∈ σ3.live := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (live_oldL (by rw [Two.live_eq2]; simp)))
  have recs : ∀ i, 0 < i → i < 3 → (thr3 i, 48) ∈ σ3.live ∧ (thr3 i, 48) ≠ (arr, 72) ∧ (thr3 i).toNat % 8 = 0 := fun i h0 hi ↦ by
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · rw [show thr3 1 = Two.recA by decide]
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (live_oldL (by rw [Two.live_eq2]; simp))), by decide, by decide⟩
    · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, by decide, by decide⟩
  have thr : ∀ i, 0 < i → i < 3 → WA (d3 false G C) (onceAddr arr i) 4 0 → threadOf (d3 false G C) arr i = thr3 i := fun i _ hi h ↦ by
    obtain rfl := started hF hT hi h
    rw [thread1 hF hT]
    decide
  have cellw : WA (d3 false G C) cellW 8 0 := w1.of_agree fun i hi ↦ by
    have hq : InRange cellW 8 (cellW + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
    have hq : InRange (tbE 0 + addrOf workerIdDtpoffLabel) 8 (cellW + BitVec.ofNat 64 i) := WarmProve.tb_eq ▸ hq
    have := WarmProve.local_at hT (i := 0) (by decide) WarmProve.worker_mem hq
    dsimp only at this
    exact d3_high hF (by omega) (by unfold Hit; omega)
  refine ⟨⟨topology3 hF, fun _ ↦ pool_pre3 hF hT, cellw, tls3 hF hT, congrArg (· + addrOf workerIdDtpoffLabel) WarmProve.tb_eq, w2,
      fun _ ↦ ⟨old, List.mem_cons_self, fun i hi h ↦ ?_, fun i h0 hi ↦ ⟨(recs i h0 hi).1, (recs i h0 hi).2.1, thr i h0 hi, (recs i h0 hi).2.2⟩⟩, ?_, no_panic3 hF hT⟩,
    fun i hi ↦ ⟨?_, fun p hp ↦ ?_⟩, late_off3 hF hT, fun _ ↦ ⟨fun hq ↦ ?_, fun i h0 hi ↦ ?_, fun q hq ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩, ids3 hF hT⟩
  · have h1 := started hF hT hi h
    rw [thr i (by omega) hi h]
    exact ⟨(recs i (by omega) hi).1, (recs i (by omega) hi).2.1⟩
  · intro i hi
    have hi : i < 12 := hi
    have h1 := WarmProve.static_rg hF static_facts.1 (q := addrOf poolLabel + BitVec.ofNat 64 i) (ProverAsm.Runtime.inRange_add (show i < 16 by omega))
    have h2 := WarmProve.static_at hF static_facts.1
    dsimp only at h1 h2
    exact d3_some (by omega)
  · refine WarmProve.got_off hF fun q hq ↦ ?_
    have hq : InRange (scratchCell (tbs3 i) (C scratchDtpoffLabel)) scratchCellBytes q := hq
    rw [cell3 hT i] at hq
    have := block3 hT hi WarmProve.scratch_mem hq
    omega
  · obtain ⟨l, hl, -, h⟩ := word_local3 hp
    have := block3 hT hi hl h
    exact WarmProve.got_byte hF (by omega)
  · have h1 := late_at3 hT hq
    have h2 := WarmProve.task_at hT
    have h3 : ((sc3 C).tbs 0 + addrOf inTaskDtpoffLabel).toNat = 0x30000000 + C inTaskDtpoffLabel := h2.1
    rcases h1 with h | ⟨l, hl, hi⟩
    · omega
    · have h4 := WarmProve.static_rg hF (WarmProve.start_statics l hl) hi
      have h5 := WarmProve.static_at hF (WarmProve.start_statics l hl)
      omega
  · rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> decide
  · obtain ⟨r, hr, hin⟩ := WarmProve.ro_fixed hq
    have := pool_mem3 hF hT h
    have := (WarmProve.fixed_off hF hr hin).1
    omega
  · obtain ⟨r, hr, hin⟩ := WarmProve.ro_fixed hq
    obtain ⟨h1, h2⟩ := WarmProve.fixed_off hF hr hin
    rcases late_at3 hT h with h | ⟨l, hl, hi⟩
    · omega
    · exact h2 l (WarmProve.start_statics l hl) hi

/-- **The places of the pool and its threads.** -/
theorem places3 (hF : HostFacts G C) (hT : ThreadFacts C) : PoolPlaces σ3 3 pE arr cellW (sc3 C) (d3 false G C) where
  start := by
    refine ⟨fun q hq w hw h ↦ ?_, fun w h0 hw ↦ ?_⟩
    · have hb := block3 hT hw WarmProve.worker_mem h
      rcases hq with ⟨i, h0, hi, hq | ⟨l, hl, hq⟩⟩ | ⟨l, hl, hq⟩
      · have := rec_at h0 hi hq
        omega
      · exact local_ne3 hT hi hw (WarmProve.start_mem hl) WarmProve.worker_mem (WarmProve.locals_diff l hl).2 hq h
      · have h1 := WarmProve.static_rg hF (WarmProve.start_statics l hl) hq
        have h2 := WarmProve.static_at hF (WarmProve.start_statics l hl)
        omega
    · have hw' := wid_le hT
      obtain ⟨e1, e2⟩ := id_addr hT
      unfold NoWrap
      show (tbs3 w + addrOf workerIdDtpoffLabel).toNat + 8 ≤ _
      rcases (by omega : w = 1 ∨ w = 2) with rfl | rfl
      · rw [e1, nat_ofNat (by omega)]
        omega
      · rw [e2, nat_ofNat (by omega)]
        omega
  lines i _ q hq := absurd hq (no_line (i := i) (q := q))
  cells i h0 hi q hq hp := by
    have hq : InRange (scratchCell (tbs3 i) (C scratchDtpoffLabel)) scratchCellBytes q := hq
    rw [cell3 hT i] at hq
    have hq := block3 hT hi WarmProve.scratch_mem hq
    rcases hp with hp | hp | hp | hp | ⟨l, hl, hp⟩
    · have := WarmProve.statics_at hF hT hp
      omega
    · have := WarmProve.panic_at hF hp
      omega
    · have h3 : ((sc3 C).tbs 0 + addrOf inTaskDtpoffLabel).toNat = 0x30000000 + C inTaskDtpoffLabel := (WarmProve.task_at hT).1
      rw [← hp] at h3
      omega
    · obtain ⟨r, hr, hin⟩ := WarmProve.ro_fixed hp
      have := (WarmProve.fixed_off hF hr hin).1
      omega
    · have h1 := WarmProve.static_rg hF (WarmProve.start_statics l hl) hp
      have h2 := WarmProve.static_at hF (WarmProve.start_statics l hl)
      omega
  words i h0 hi q hq hs := by
    have hs : SetupStatic tbP q := WarmProve.tb_eq ▸ hs
    have hs := WarmProve.setup_at hF hs
    have hb : (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) ∨ (0x21002000 ≤ q.toNat ∧ q.toNat < 0x21002098) := by
      rcases hq with hq | hq
      · have hq : InRange (scratchCell (tbs3 i) (C scratchDtpoffLabel)) scratchCellBytes q := hq
        rw [cell3 hT i] at hq
        have := block3 hT hi WarmProve.scratch_mem hq
        omega
      · obtain ⟨l, hl, -, h⟩ := word_local3 hq
        have := block3 hT hi hl h
        omega
    omega

end

section
variable [Host] [End] {G C : Label → Nat} {s : Bool}

/-! ## The kept state -/

theorem hdr3 (hF : HostFacts G C) : ∀ i < 56, (d3 s G C).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) = (dL G C).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi ↦
  d3_static hF gPow_static (by decide +kernel) (show InRange (addrOf gPowTablesLabel) 56 _ from ProverAsm.Runtime.inRange_add hi)

theorem blocks3 (hF : HostFacts G C) : gPowBlocks (d3 s G C) = bufs := (gPowBlocks_same (hdr3 hF)).trans (blocksL hF)

theorem tables3 (hF : HostFacts G C) (hT : ThreadFacts C) : GPowTablesAt σ3 (d3 s G C) := by
  have hw := wid_le hT
  obtain ⟨-, t1, t2, t3, t4⟩ := gPowTables_same (tablesL hF) (hdr3 (s := s) hF) fun p hp ↦ by
    rw [blocksL hF] at hp
    have := bufs_at hp
    exact d3_high hF (by omega) (by unfold Hit; omega)
  refine ⟨fun i hi ho ↦ ?_, t1, t2, t3, t4.imp_right fun ⟨h0, h⟩ ↦ ⟨h0, fun k hk ↦ ?_⟩⟩
  · have h1 := own3 ho
    have h2 := gPow_low hF (ProverAsm.Runtime.inRange_add hi)
    omega
  · obtain ⟨a, n, h1, h2, h3, h4, h5, h6⟩ := h k hk
    exact ⟨a, n, h1, h2, h3, h4, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h5), h6⟩

theorem mem_at3 (hF : HostFacts G C) (hT : ThreadFacts C) {p : BitVec 64} (h : mem3 G C p) :
    (0x10000080 ≤ p.toNat ∧ p.toNat < 0x101004E0) ∨ (0x30000000 ≤ p.toNat ∧ p.toNat < 0x300000A0) ∨ New3 p := by
  rcases h with h | h
  · have := mem_atL hF hT h
    omega
  · exact .inr (.inr h)

/-- **All that a dispatch writes is in the kept memory, and no dispatch writes what the state reads beside it.** -/
theorem names3 (hF : HostFacts G C) (hT : ThreadFacts C) : PoolNames σ3 tbP cellW (C scratchDtpoffLabel) (mem3 G C) (d3 false G C) 3 pE arr (sc3 C) := by
  refine ⟨Two.tb0, rfl, pool3 hF hT, fun _ ↦ places3 hF hT, fun p hp ↦ ?_⟩
  have rec1 : ∀ {p : BitVec 64}, 0x10000350 ≤ p.toNat ∧ p.toNat < 0x10000380 → memL G C p := fun h ↦
    .inl (.inr (.inr (.inr (.inl ⟨by decide, .inl ⟨1, by decide, by decide, .inl (by
      rw [show σ2.thr 1 = BitVec.ofNat 64 0x10000350 by decide]
      exact rgN' (n := 48) h (by decide))⟩⟩))))
  have key : mem3 G C p ∧ ((0x10000080 ≤ p.toNat ∧ p.toNat < 0x10000428) ∨ New3 p ∨
      ∃ i < 3, ∃ l ∈ warmLocals, l ≠ (spawnHooksDtpoffLabel, 16) ∧ InRange (tbs3 i + addrOf l.1) l.2 p) := by
    have two : ∀ {i l}, i < 3 → l ∈ warmLocals → InRange (tbs3 i + addrOf l.1) l.2 p → i = 2 → New3 p := fun hi hl h h2 ↦ by
      have := block3 hT hi hl h
      exact .inr (.inr (by omega))
    have cell : ∀ {i}, i < 3 → InRange (scratchCell (tbs3 i) (C scratchDtpoffLabel)) scratchCellBytes p → mem3 G C p := fun {i} hi h ↦ by
      by_cases h2 : i = 2
      · exact .inr (two hi WarmProve.scratch_mem (cell3 hT i ▸ h) h2)
      · rw [show tbs3 i = tbE i from ite_eq_right h2] at h
        exact .inl (.inl (.inr (.inl ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 (by omega), List.mem_cons_self⟩, h⟩)))
    have word : ∀ {i}, i < 3 → ThreadWord tbs3 i p → mem3 G C p := fun {i} hi h ↦ by
      by_cases h2 : i = 2
      · obtain ⟨l, hl, -, h⟩ := word_local3 h
        exact .inr (two hi hl h h2)
      · refine .inl (.inl (.inr (.inr (.inl ⟨i, by omega, ?_⟩))))
        unfold ThreadWord at h ⊢
        rwa [show tbs3 i = tbE i from ite_eq_right h2] at h
    have wne : ((workerIdDtpoffLabel, 8) : Label × Nat) ≠ (spawnHooksDtpoffLabel, 16) ∧ ((scratchDtpoffLabel, scratchCellBytes) : Label × Nat) ≠ (spawnHooksDtpoffLabel, 16) := by
      decide +kernel
    have away : ∀ {i l}, 0 < i → i < 3 → l ∈ warmLocals → InRange (tbs3 i + addrOf l.1) l.2 p → (0x10000080 ≤ p.toNat ∧ p.toNat < 0x10000428) ∨ New3 p := fun h0 hi hl h ↦ by
      have := block3 hT hi hl h
      rcases this with h | h | h
      · omega
      · exact .inl (by omega)
      · exact .inr (.inr (.inr (by omega)))
    rcases hp with h | ⟨r, hr, h⟩ | ⟨i, hi, h⟩ | ⟨-, h⟩
    · rcases pool_mem3 hF hT h with h | h | h
      · exact ⟨.inl (.inl (.inl ⟨by decide, .inl (rgN' (A := 0x10000080) (n := 640) h (by decide))⟩)), .inl (by omega)⟩
      · exact ⟨.inr (.inl h), .inr (.inl (.inl h))⟩
      · exact ⟨.inl (rec1 (by omega)), .inl (by omega)⟩
    · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
      have hi : i < 3 := List.mem_range.1 hi
      rcases List.mem_cons.1 hr with rfl | hr
      · have h : InRange (scratchCell (tbs3 i) (C scratchDtpoffLabel)) scratchCellBytes p := h
        exact ⟨cell hi h, .inr (.inr ⟨i, hi, _, WarmProve.scratch_mem, wne.2, cell3 hT i ▸ h⟩)⟩
      · obtain rfl := List.mem_singleton.1 hr
        exact absurd h (no_line (i := i))
    · refine ⟨word hi h, ?_⟩
      rcases h with h | ⟨h0, l, hl, h⟩
      · exact .inr (.inr ⟨i, hi, _, WarmProve.worker_mem, wne.1, h⟩)
      · exact (away h0 hi (WarmProve.start_mem hl) h).imp_right .inl
    · rcases h with ⟨i, h0, hi, h | ⟨l, hl, h⟩⟩ | ⟨i, h0, hi, h⟩
      · rcases rec_at h0 hi h with ⟨-, h⟩ | ⟨-, h⟩
        · exact ⟨.inl (rec1 h), .inl (by omega)⟩
        · exact ⟨.inr (.inr (.inl h)), .inr (.inl (.inr (.inl h)))⟩
      · exact ⟨word hi (.inr ⟨h0, l, hl, h⟩), (away h0 hi (WarmProve.start_mem hl) h).imp_right .inl⟩
      · exact ⟨word hi (.inl h), (away h0 hi WarmProve.worker_mem h).imp_right .inl⟩
  refine ⟨key.1, ?_⟩
  have hk : ((spawnHooksDtpoffLabel, 16) : Label × Nat) ∈ warmLocals := WarmProve.start_mem (by decide +kernel)
  have place : ∀ n, ((0x10000080 ≤ n ∧ n < 0x10000428) ∨ (0x21000000 ≤ n ∧ n < 0x21003000) ∨ (0x30000000 ≤ n ∧ n < 0x30000098)) ∨ n ≠ p.toNat := fun n ↦ by
    by_cases hn : n = p.toNat
    · subst hn
      refine .inl ?_
      rcases key.2 with h | h | ⟨i, hi, l, hl, -, h⟩
      · exact .inl h
      · unfold New3 at h
        omega
      · have := block3 hT hi hl h
        omega
    · exact .inr hn
  have place := (place p.toNat).resolve_right fun h ↦ h rfl
  rintro (hx | ⟨l, hl, hx⟩ | hx)
  · rw [blocks3 hF] at hx
    have := bufs_at hx
    omega
  · have hs := proveImageAll_statics.statics l hl
    have h1 := WarmProve.static_rg hF hs hx
    have h2 := WarmProve.static_at hF hs
    omega
  · have hx : InRange (tbs3 0 + addrOf spawnHooksDtpoffLabel) 16 p := by
      have hx : InRange (tbP + addrOf spawnHooksDtpoffLabel) 16 p := hx
      rw [WarmProve.tb_eq] at hx
      exact hx
    have h0 := block3 hT (i := 0) (by decide) hk hx
    rcases key.2 with h | h | ⟨i, hi, l, hl, hne, h⟩
    · omega
    · unfold New3 at h
      omega
    · exact local_ne3 hT hi (by decide) hl hk hne h hx

theorem ready3 (hF : HostFacts G C) (hT : ThreadFacts C) : ReadyState σ3 tbP cellW (C scratchDtpoffLabel) (mem3 G C) (d3 false G C) := by
  have hw := wid_le hT
  have R := readyL (G := G) (C := C) hF hT
  have hs : ∀ l ∈ [((envLockLabel, 12) : Label × Nat), (hrkDevice, 8), (hrkAvail, 1), (hrkInsecure, 1)], l ∈ proveImageAll.statics ∧ l ≠ (topologyLabel, 24) := by decide +kernel
  have N := names3 hF hT
  exact {
    topology := .inr ⟨3, by decide, topology3 hF⟩
    pool := .inr ⟨3, pE, arr, sc3 C, N⟩
    starts := by
      have low : ∀ l ∈ startStatics, ∀ q, InRange (addrOf l.1) l.2 q → 0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000 := fun l hl q hq ↦ by
        have h1 := WarmProve.static_rg hF (WarmProve.start_statics l hl) hq
        have h2 := WarmProve.static_at hF (WarmProve.start_statics l hl)
        omega
      refine ⟨fun l hl i hi ↦ d3_kept _ (R.starts.mapped l hl i hi), R.starts.noWrap, fun q ⟨l, hl, hq⟩ ↦ ?_⟩
      have h1 := low l hl q hq
      exact ⟨fun ho ↦ by have := own3 ho; omega, fun b hb hx ↦ by have := live3 hb hx; omega⟩
    tables := tables3 hF hT
    tablesMem := fun p hp ↦ .inl (.inr (by rwa [blocks3 hF] at hp))
    panic := no_panic3 hF hT
    env := st30 hF (hs (envLockLabel, 12) (by simp)).1 (hs (envLockLabel, 12) (by simp)).2 (by decide) R.env
    random := by
      obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩, h3⟩ := R.random
      have d := hs (hrkDevice, 8) (by simp)
      exact ⟨⟨a, ha, st30 hF (hs (hrkAvail, 1) (by simp)).1 (hs (hrkAvail, 1) (by simp)).2 (Nat.le_refl 1) h1⟩,
        ⟨b, hb, st30 hF (hs (hrkInsecure, 1) (by simp)).1 (hs (hrkInsecure, 1) (by simp)).2 (Nat.le_refl 1) h2⟩,
        h3.imp (fun h ↦ st30 hF d.1 d.2 (by decide) h) fun h ↦ st30 hF d.1 d.2 (by decide) h⟩
    inTask := R.inTask.of_agree fun i hi ↦ by
      have h := WarmProve.task_at (C := C) hT
      rw [← WarmProve.tb_eq] at h
      have e : (tbP + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 i).toNat = 0x30000000 + C inTaskDtpoffLabel := by
        rw [show i = 0 by omega, show (tbP + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 0) = tbP + addrOf inTaskDtpoffLabel from BitVec.add_zero _]
        exact h.1
      exact d3_high hF (by omega) (by unfold Hit; omega)
    thread := fun p hp ↦ .inl (R.thread p hp) }

theorem loader3 (hF : HostFacts G C) (h : LoaderAt proveImageAll (C scratchDtpoffLabel) (mL G C)) : LoaderAt proveImageAll (C scratchDtpoffLabel) (m3 s G C) := by
  have slot : ∀ {l : Label}, l ∈ EntryProve.slotLabels → WA (d3 s G C) (gotAddr l) 8 (addrOf l).toNat := fun {l} hl ↦ (slotL hF hl).of_agree fun i hi ↦ by
    obtain ⟨e, h1, h2⟩ := hF.slot l hl
    have e : (gotAddr l + BitVec.ofNat 64 i).toNat = G l + i := by rw [e, nat_add (by omega)]
    refine d3_low (fun hx ↦ ?_) (by omega)
    have h1 := WarmProve.static_rg hF topo_static (Nat.lt_of_lt_of_le hx (show 8 ≤ 24 by decide))
    have h2 := WarmProve.static_at hF topo_static
    dsimp only at h1 h2
    omega
  exact {
    got := fun l hl ↦ slot (List.mem_append_left _ (List.mem_append_left _ hl))
    weak := fun l hl ↦ .inl (slot (List.mem_append_left _ (List.mem_append_right _ hl)))
    tls := fun l hl ↦ (h.tls l hl).of_agree fun i hi ↦ by
      have hr : (addrOf l, 16) ∈ proveImageAll.fixed := tls_fixed hl
      rw [ProverAsm.Runtime.add_ofNat_add]
      have hq : InRange (addrOf l) 16 (addrOf l + BitVec.ofNat 64 (8 + i)) := ProverAsm.Runtime.inRange_add (by omega)
      obtain ⟨h1, h2⟩ := WarmProve.fixed_off hF hr hq
      exact d3_low (fun hx ↦ h2 _ topo_static (Nat.lt_of_lt_of_le hx (show 8 ≤ 24 by decide))) (by omega)
    scratch := h.scratch
    cxa := h.cxa }

/-- **`KeptState`**, with three threads. -/
theorem three_kept (hF : HostFacts G C) (hT : ThreadFacts C) (hX : InWindows) : KeptState σ3 tbP (C scratchDtpoffLabel) (mem3 G C) none (m3 false G C) := by
  have K := keptL hF hT hX
  have hw := wid_le hT
  have exec : ∀ {q}, InRegions execOnly.readOnly q → q.toNat < 0x10000000 := fun ⟨r, hr, hq⟩ ↦
    region_lt hF hX (List.mem_append_left _ (List.mem_append_left _ (execOnly_sub_entry.readOnly hr))) hq
  have sub : ∀ {r}, r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tbP → r ∈ (entryImage.fixed ++ entryImage.writable) ++ entryImage.cells tbP :=
    fun h ↦ append_sub (append_sub proveAll_sub_entry.fixed proveAll_sub_entry.writable) (proveAll_sub_entry.cells tbP) h
  have fixed : ∀ {I : Image}, (∀ r ∈ I.fixed, r ∈ entryImage.fixed) → FileAt I (dL G C) → FileAt I (d3 false G C) := fun hI h ↦
    h.of_same fun _ hr _ hq ↦ d3_fixed hF hX (hI _ hr) hq
  exact {
    ready := ready3 hF hT
    safe := fun p hp ↦ by
      rcases hp with hp | hp
      · refine (K.safe p hp).imp_left fun h ho ↦ ?_
        rcases ho with ho | ho
        · exact h ho
        · have := mem_atL hF hT hp
          omega
      · have hp : (0x21000000 ≤ p.toNat ∧ p.toNat < 0x21002098) := by unfold New3 at hp; omega
        have hno : ¬ Own3 p := fun ho ↦ by have := own3 ho; omega
        refine ⟨hno, WarmProve.got_byte hF (by omega), ?_⟩
        rintro ⟨r, hr, hq⟩
        obtain ⟨A, e, h1⟩ := region_at hF hr
        rw [e] at hq
        have := rgN hq (by omega)
        omega
    map := fun p hp ↦ d3_some (by have := mem_at3 hF hT hp; unfold New3 at this; omega)
    image := fun r hr ↦ ⟨fun i hi ↦ d3_kept _ ((K.image r hr).1 i hi), fun q hq ↦ by
      have h := ((imageL hF hX r (sub hr)).2 q hq).1
      exact ⟨fun ho ↦ by have := own3 ho; omega, fun b hb hx ↦ by have := live3 hb hx; omega⟩⟩
    hole := fun p hp ↦ by
      have hp : 2 ^ 62 ≤ p.toNat := hp.1
      show ((d3 false G C).get? p).isNone = true
      rw [d3_get, ite_eq_right (by omega)]
      rfl
    file := fixed (fun _ h ↦ proveAll_sub_entry.fixed h) K.file
    loader := loader3 hF K.loader
    execFile := fixed (fun _ h ↦ execOnly_sub_entry.fixed h) K.execFile
    table := by
      obtain ⟨t1, t2, -, t4, t5⟩ := K.table
      have ht : ((ProverX64V3Clmul.Hints.tableLabel, ProverX64V3Clmul.Hints.tableBytes) : Label × Nat) ∈ proveImageAll.statics ∧
          ((ProverX64V3Clmul.Hints.tableLabel, ProverX64V3Clmul.Hints.tableBytes) : Label × Nat) ≠ (topologyLabel, 24) := by decide +kernel
      refine ⟨fun i hi ↦ d3_kept _ (t1 i hi), t2, fun q ⟨r, hr, hq⟩ ho ↦ ?_, t4, st3 hF ht.1 ht.2 (by decide) t5⟩
      obtain rfl := List.mem_singleton.1 hr
      have := region_table hF hq
      have := own3 ho
      omega
    tableApart := fun p hp hx ↦ by
      rcases hx with hx | ⟨_, h, -⟩
      · obtain ⟨-, h⟩ := region_table hF hx
        have := mem_at3 hF hT hp
        unfold New3 at this
        omega
      · exact nomatch h
    keys := fun p hp hk ↦ by
      rcases hp with hp | hp
      · exact K.keys p hp hk
      · have := keys_low hF hk
        unfold New3 at hp
        omega
    objects := ⟨fun q hq hx ↦ by have := exec hx; have := mem_at3 hF hT hq; unfold New3 at this; omega, fun q hq hx ↦ by
      have := exec hx
      rcases hq with hq | hq | ⟨b, hb, hq⟩
      · have := own3 hq
        omega
      · have h := d3_some (s := false) (G := G) (C := C) (p := q) (by omega)
        have hq : ((d3 false G C).get? q).isNone = true := hq
        rw [Option.isNone_iff_eq_none.1 hq] at h
        cases h
      · have := live3 hb hq
        omega⟩ }

/-! ## Worker `2` starts -/

omit [Host] [End] in
theorem win_same {o : Nat} (h1 : ¬ (48 ≤ o ∧ o < 72)) (h2 : ¬ (0x2000 + C workerIdDtpoffLabel ≤ o ∧ o < 0x2000 + C workerIdDtpoffLabel + 8))
    (h3 : ¬ (0x2098 ≤ o ∧ o < 0x20A0)) : win true C o = win false C o := by
  unfold win
  rw [ite_eq_right (c := 48 ≤ o ∧ o < 56) (by omega), ite_eq_right (c := 48 ≤ o ∧ o < 56) (by omega), ite_eq_right (c := 56 ≤ o ∧ o < 64) (by omega),
    ite_eq_right (c := 56 ≤ o ∧ o < 64) (by omega), ite_eq_right h2, ite_eq_right h2, ite_eq_right h3, ite_eq_right h3]

/-- **Worker `2` starts**: it sets its `CURRENT` and its number, and publishes its handle. -/
theorem three_late (hF : HostFacts G C) (hT : ThreadFacts C) : Late rt3 3 arr tbs3 σ3 (d3 false G C) σ3 (d3 true G C) where
  rt := rt_at3 hF hT
  live := rfl
  threads := ⟨rfl, rfl⟩
  own _ h := .inl h
  kept q _ h := d3_late q h
  same q hq := by
    have hw := wid_le hT
    rw [d3_get, d3_get]
    by_cases hp : q.toNat < 0x40001000
    · rw [ite_eq_left hp, ite_eq_left hp]
      refine congrArg some ?_
      unfold byt3
      by_cases hn : 0x21000000 ≤ q.toNat ∧ q.toNat < 0x21003000
      · rw [ite_eq_left (c := 0x21000000 ≤ q.toNat ∧ q.toNat < 0x21003000) hn, ite_eq_left (c := 0x21000000 ≤ q.toNat ∧ q.toNat < 0x21003000) hn,
          win_same (fun h ↦ hq (.inl (.inr ⟨2, by decide, by decide, ?_⟩))) (fun h ↦ hq (.inl (.inl (.inr ⟨2, by decide, by decide, ?_⟩)))) fun h ↦ hq (.inr (.inl (.inr (by omega))))]
        · exact rgN' (A := 0x21000030) (n := 24) (by omega) (by decide)
        · rw [(id_addr hT).2]
          exact rgN' (by omega) (by omega)
      · rw [ite_eq_right (c := 0x21000000 ≤ q.toNat ∧ q.toNat < 0x21003000) hn, ite_eq_right (c := 0x21000000 ≤ q.toNat ∧ q.toNat < 0x21003000) hn]
    · rw [ite_eq_right hp, ite_eq_right hp]
  hole q hq _ := by
    have hq : 2 ^ 62 ≤ q.toNat := hq.1
    rw [d3_get, ite_eq_right (by omega)]
    rfl
  woken i h0 hi := by
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · exact ⟨fun _ ↦ ⟨once1 hF hT, (thread1 hF hT).trans (thread1 hF hT).symm⟩, fun h ↦ absurd (once1 hF hT) h⟩
    · exact ⟨fun h ↦ absurd h (off2 hF hT), fun _ _ ↦ (thread2 hF hT).trans (by decide)⟩
  ids _ := ids3 hF hT

end

/-- **The premises hold together**: the kept state with three threads, worker `1` started and worker `2` not, and the step in which worker `2` starts. There is no premise. -/
theorem three_witness : ∃ (_ : Host) (rt : Runtime) (σ σ' : RtState) (tb pool wp : BitVec 64) (off : Nat) (sc : Scratches) (M : BitVec 64 → Prop) (mr m : MachineData),
    KeptState σ tb off M none mr ∧ RtAt rt σ mr.dmem ∧ LinkOk proveImageAll ∧
      (∀ r ∈ execOnly.readOnly, ∀ w ∈ proveImage.writable ++ proveImage.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange w.1 w.2 q) ∧
      PoolNames σ tb (tb + addrOf workerIdDtpoffLabel) off M mr.dmem 3 pool wp sc ∧ WA mr.dmem (onceAddr wp 1) 4 0 ∧ WA mr.dmem (onceAddr wp 2) 4 3 ∧
      Late rt 3 wp sc.tbs σ mr.dmem σ' m.dmem ∧ WA m.dmem (onceAddr wp 2) 4 0 := by
  let _ : Host := hostL
  obtain ⟨_⟩ := WarmProve.end_exists
  have hF := host_facts
  have hT := thread_facts
  have hX := host_windows
  have L := linkL hF hX
  refine ⟨hostL, rt3, σ3, σ3, tbP, pE, arr, _, sc3 _, _, m3 false slotOf _, m3 true slotOf _, three_kept hF hT hX, rt_at3 hF hT, EntryProve.link_ok hF, fun r hr w hw q h1 h2 ↦ ?_,
    names3 hF hT, once1 hF hT, once2 hF hT, three_late hF hT, once2 hF hT⟩
  have hr : r ∈ entryImage.fixed := List.mem_append_left _ (execOnly_sub_entry.readOnly hr)
  have sub := prove_sub_all.trans proveAll_sub_entry
  rcases List.mem_append.1 hw with hw | hw
  · exact L.off r hr w (sub.writable hw) q h1 h2
  · obtain ⟨-, -, -, A⟩ := callImageL hF hX
    exact A.cellsOff r (List.mem_append_left _ hr) w (sub.cells tbP hw) q h1 h2

end

#guard_axioms three_kept
#guard_axioms three_late
#guard_axioms three_witness

end ProverAsm.Witness.ThreeThreads
