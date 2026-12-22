module

public import ProverAsm.Commit.X64.StandardStatement
public import Elf.X64.Sym

/-!
# `standard`'s run against the runtime

`standard` calls the allocator (`malloc` three times, `free` once at its tail) and `memcpy`, `memset` and
`F64::inv`, and writes its own frame, the three heap blocks it allocates and the result's 48 bytes. `Traj`
is what holds of memory and the runtime at each point of the run, from the entry `m0` with the runtime at
`σ0`: the runtime's invariant and its blocks apart and mapped (`RtAt`), every byte of `m0` still mapped,
memory changed only where `StandardPost`'s `RtPost` allows it (the runtime's memory at `σ0`, the stack,
the result, what was unmapped), the runtime owning only what it owned or what was unmapped, and the live
blocks kept.

- `traj_entry`: at the entry, from `RtPre`;
- `traj_rt`: across a call into the runtime (`RtPost` with nothing given) whose stack is inside the entry's;
- `traj_write`: across the function's own writes, to the stack, a live block or the result;
- `rtPre_call`: `RtPre` at a call whose stack is inside the entry's.
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64

@[expose] public section

section
variable [Kraken.Labels]

/-- What the run allows to change, from `m0` with the runtime at `σ0` and `S` bytes of stack: the runtime's
memory, the stack, the result's 48 bytes, what was unmapped. -/
def Allowed (σ0 : RtState) (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop :=
  σ0.own p ∨ scratch m0 S p ∨ InRange (reg m0 .rdi) nttBytes p ∨ (m0.dmem.get? p).isNone

/-- **The run so far**, from `m0` with the runtime at `σ0`, to memory `d` with the runtime at `σ`. -/
structure Traj (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (σ : RtState) (d : DataMem) :
    Prop where
  inv : rt.Inv σ d
  live : LiveApart σ d
  got : GotSlots σ d
  kept : Kept m0.dmem d
  same : SameOutside m0.dmem d (Allowed σ0 S m0)
  own : ∀ p, σ.own p → σ0.own p ∨ (m0.dmem.get? p).isNone
  keeps : KeepsLive σ0 σ

/-- The entry's stack and runtime: `RtPre` at `m0`, the result's 48 bytes off the stack, not the runtime's and
apart from the GOT slots. -/
structure Entry (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) : Prop where
  pre : RtPre rt S σ0 m0
  out : OffStack m0 S (reg m0 .rdi) nttBytes ∧ (∀ i < nttBytes, ¬ σ0.own (off (reg m0 .rdi) i)) ∧
    GotApart (reg m0 .rdi) nttBytes
  outMapped : Mapped m0.dmem (reg m0 .rdi) nttBytes

end

/-! ## Arithmetic of the stack -/

theorem toNat_sub_of_le {a : BitVec 64} {n : Nat} (h : n ≤ a.toNat) :
    (a - BitVec.ofNat 64 n).toNat = a.toNat - n := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := a.isLt
  have : n < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this]
  omega

theorem kept_trans {d₁ d₂ d₃ : DataMem} (h₁ : Kept d₁ d₂) (h₂ : Kept d₂ d₃) : Kept d₁ d₃ :=
  fun p h => h₂ p (h₁ p h)

/-- The `k'` bytes from `n'` below `a` are among the `k` bytes from `n ≥ n'` below `a`, when they end below
the latter's end. -/
theorem inRange_sub_mono {a p : BitVec 64} {n n' k k' : Nat} (h1 : n' ≤ n)
    (h2 : n - n' + k' ≤ k) (hk : k ≤ 2 ^ 64) (h : InRange (a - BitVec.ofNat 64 n') k' p) :
    InRange (a - BitVec.ofNat 64 n) k p := by
  unfold InRange at h ⊢
  have ha := a.isLt
  have e : p - (a - BitVec.ofNat 64 n) = (p - (a - BitVec.ofNat 64 n')) + BitVec.ofNat 64 (n - n') := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n - n' < 2 ^ 64 by omega)]
  omega

/-- The `S'` bytes of stack below `r` and its return address, `c ≥ 8` bytes under the entry's RSP, are in the
entry's stack. -/
theorem scratchRet_sub {m0 m : MachineData} {S S' c : Nat} (hS : 8 + c + S' ≤ S) (hc : 8 ≤ c)
    (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 c) (h0 : S ≤ (rspOf m0).toNat) {p : BitVec 64}
    (hp : scratchRet m S' p) : scratch m0 S p := by
  unfold scratchRet at hp
  unfold scratch
  rw [hr, show rspOf m0 - BitVec.ofNat 64 c - BitVec.ofNat 64 S' = rspOf m0 - BitVec.ofNat 64 (c + S') by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (rspOf m0).isLt
    omega] at hp
  exact inRange_sub_mono (by omega) (by omega) (by have := (rspOf m0).isLt; omega) hp

theorem scratch_scratchRet {m : MachineData} {S : Nat} {p : BitVec 64} (h : scratch m S p) :
    scratchRet m S p := by
  unfold scratch InRange at h; unfold scratchRet InRange; omega

/-- The stack of a callee `c ≥ 8` bytes under the entry's RSP is in the entry's. -/
theorem scratch_sub {m0 m : MachineData} {S S' c : Nat} (hS : 8 + c + S' ≤ S) (hc : 8 ≤ c)
    (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 c) (h0 : S ≤ (rspOf m0).toNat) {p : BitVec 64}
    (hp : scratch m S' p) : scratch m0 S p :=
  scratchRet_sub hS hc hr h0 (scratch_scratchRet hp)

/-! ## The run -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ σ' : RtState} {m0 : MachineData}

omit [Kraken.Labels] in
theorem allowed_of_unmapped {d : DataMem} (hk : Kept m0.dmem d) {p : BitVec 64} (h : (d.get? p).isNone) :
    Allowed σ0 S m0 p := by
  right; right; right
  cases h0 : m0.dmem.get? p with
  | none => rfl
  | some _ =>
    have := hk p (by rw [h0]; rfl)
    simp_all

omit [Kraken.Labels] in
theorem unmapped_of_kept {d : DataMem} (hk : Kept m0.dmem d) {p : BitVec 64} (h : (d.get? p).isNone) :
    (m0.dmem.get? p).isNone := by
  cases h0 : m0.dmem.get? p with
  | none => rfl
  | some _ =>
    have := hk p (by rw [h0]; rfl)
    simp_all

/-- **At the entry.** -/
theorem traj_entry (h : RtPre rt S σ0 m0) : Traj rt S σ0 m0 σ0 m0.dmem where
  inv := h.2.1
  live := h.2.2.1
  got := h.2.2.2.2.1
  kept := fun _ h => h
  same := fun _ _ => rfl
  own := fun _ hp => .inl hp
  keeps := fun _ hb => hb

/-- The entry's stack is not the runtime's at any point of the run. -/
theorem Traj.not_own_scratch {d : DataMem} (ht : Traj rt S σ0 m0 σ d) (he : Entry rt S σ0 m0) {p : BitVec 64}
    (hp : scratch m0 S p) : ¬ σ.own p := by
  intro ho
  have hS := he.pre.1
  rcases ht.own p ho with h | h
  · exact he.pre.2.2.2.1 p (scratch_scratchRet hp) h
  · unfold scratch at hp
    obtain ⟨i, hi, rfl⟩ : ∃ i < S, p = rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i :=
      ⟨_, hp, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩
    have := hS.2.2 i (by omega)
    simp_all

/-- **`RtPre` at a call** `c ≥ 8` bytes under the entry's RSP with `S'` bytes of stack. -/
theorem rtPre_call {d : MachineData} (ht : Traj rt S σ0 m0 σ d.dmem) (he : Entry rt S σ0 m0) {S' c : Nat}
    (hS : 8 + c + S' ≤ S) (hc : 8 ≤ c) (hr : rspOf d = rspOf m0 - BitVec.ofNat 64 c) : RtPre rt S' σ d := by
  have hS0 := he.pre.1
  have h1 := hS0.1
  have h2 := hS0.2.1
  have hrc : (rspOf d).toNat = (rspOf m0).toNat - c := by rw [hr, toNat_sub_of_le (by omega)]
  refine ⟨⟨by rw [hrc]; omega, by rw [hrc]; omega, fun i hi => ?_⟩, ht.inv, ht.live,
    fun p hp => ht.not_own_scratch he (scratchRet_sub hS hc hr h1 hp), ht.got, fun l hl i hi hp => ?_⟩
  · refine ht.kept _ ?_
    have := hS0.2.2 (S - (c + S') + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - (c + S') + i) =
      rspOf d - BitVec.ofNat 64 S' + BitVec.ofNat 64 i by
        rw [hr]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        have := (rspOf m0).isLt
        omega] at this
  · exact he.pre.2.2.2.2.2 l hl i hi (scratch_scratchRet (scratchRet_sub hS hc hr h1 hp))

/-- **Across a call into the runtime** `c ≥ 8` bytes under the entry's RSP, with nothing given. -/
theorem traj_rt {d d' : MachineData} (ht : Traj rt S σ0 m0 σ d.dmem) (he : Entry rt S σ0 m0) {S' c : Nat}
    (hS : 8 + c + S' ≤ S) (hc : 8 ≤ c) (hr : rspOf d = rspOf m0 - BitVec.ofNat 64 c)
    (hp : RtPost rt S' σ σ' (fun _ ↦ False) d d') (hk : KeepsLive σ σ') : Traj rt S σ0 m0 σ' d'.dmem where
  inv := hp.2.1
  live := hp.2.2.1
  got := hp.2.2.2.2.2
  kept := kept_trans ht.kept hp.1.2
  same := by
    intro p hp'
    rw [hp.2.2.2.1 p fun h => ?_]
    · exact ht.same p hp'
    rcases h with h | h | h | h
    · rcases ht.own p h with h | h
      · exact hp' (.inl h)
      · exact hp' (.inr (.inr (.inr h)))
    · exact hp' (.inr (.inl (scratch_sub hS hc hr he.pre.1.1 h)))
    · exact h
    · exact hp' (allowed_of_unmapped ht.kept h)
  own := by
    intro p h
    rcases hp.2.2.2.2.1 p h with h | h | h
    · exact ht.own p h
    · exact .inr (unmapped_of_kept ht.kept h)
    · exact h.elim
  keeps := fun b hb => hk b (ht.keeps b hb)

omit [Kraken.Labels] in
theorem addr_of_inRange {b p : BitVec 64} {n : Nat} (h : InRange b n p) :
    ∃ i < n, p = b + BitVec.ofNat 64 i :=
  ⟨(p - b).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩

/-- **Across the function's own writes** to `W`: the entry's stack, the result's 48 bytes, and fresh bytes
(the runtime's at the entry, or unmapped) of the live blocks; mapped memory stays mapped. -/
theorem traj_write {W : BitVec 64 → Prop} {d d' : DataMem} (ht : Traj rt S σ0 m0 σ d) (he : Entry rt S σ0 m0)
    (hs : SameOutside d d' W) (hk : Kept d d')
    (hW : ∀ p, W p → scratch m0 S p ∨ InRange (reg m0 .rdi) nttBytes p ∨
      ((σ0.own p ∨ (m0.dmem.get? p).isNone) ∧ ∃ b ∈ σ.live, InRange b.1 b.2 p)) :
    Traj rt S σ0 m0 σ d' := by
  have hnot : ∀ p, W p → ¬ σ.own p := by
    intro p hp ho
    rcases hW p hp with h | h | ⟨-, b, hb, h⟩
    · exact ht.not_own_scratch he h ho
    · obtain ⟨i, hi, rfl⟩ := addr_of_inRange h
      rcases ht.own _ ho with h' | h'
      · exact he.out.2.1 i hi h'
      · have := he.outMapped i hi
        simp_all
    · obtain ⟨i, hi, rfl⟩ := addr_of_inRange h
      exact ht.live.1 b hb i hi ho
  have hS0 := he.pre.1
  refine ⟨rt.inv_frame σ d d' ht.inv fun p ho => hs p fun h => hnot p h ho,
    ⟨ht.live.1, ht.live.2.1, fun b hb => ⟨fun i hi => hk _ ((ht.live.2.2 b hb).1 i hi),
      (ht.live.2.2 b hb).2⟩⟩, ⟨fun l hl => ?_, ht.got.2⟩, kept_trans ht.kept hk, ?_, ht.own, ht.keeps⟩
  · obtain ⟨⟨hm, hv⟩, hnw, hno⟩ := ht.got.1 l hl
    have hb : ∀ i < 8, d'.get? (gotAddr l + BitVec.ofNat 64 i) = d.get? (gotAddr l + BitVec.ofNat 64 i) := by
      intro i hi
      refine hs _ fun hw => ?_
      rcases hW _ hw with h | h | ⟨-, b, hb, h⟩
      · exact he.pre.2.2.2.2.2 l hl i hi (scratch_scratchRet h)
      · exact he.out.2.2 l hl i hi h
      · exact ht.got.2 b hb l hl i hi h
    refine ⟨⟨fun i hi => by rw [hb i hi]; exact hm i hi, ?_⟩, hnw, hno⟩
    rw [← hv]
    unfold wordOf
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [hb i (by simpa using hi)]
  · intro p hp
    rw [hs p fun hw => hp ?_]
    · exact ht.same p hp
    rcases hW p hw with h | h | ⟨h, -⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · rcases h with h | h
      · exact .inl h
      · exact .inr (.inr (.inr h))

end

end

end ProverAsm.Commit.X64.Standard
