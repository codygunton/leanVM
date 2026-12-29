module

public import ProverAsm.Runtime.ClaimAlloc

/-!
# The ghost runtime of a claim (x86-64)

A claim's sequential proof is about a memory and a runtime of its own. `ghostRt` is that runtime: a `Runtime` whose
invariant `GInv σ d` says that `σ` is the state of the memory `d` that holds the claim's own bytes, its blocks `σ.live` and, at each other
address, a byte of the ghost runtime's.

- `GBase`: the bytes that the claim has at each time: what it reads and writes, its stack, the runtime's GOT slots.
- The ghost runtime owns every other byte outside the blocks: a block that the real allocator hands out lies there, whatever its address, a block
  freed before included. All of them are data memory, so **no call takes a byte of the ghost memory away** (`GInv.kept`), although the
  real library may unmap its pages.
- `GInv.live_perm`: **the memory alone fixes the blocks**. So a claim's proof, which names a state `σ` at each call, cannot name
  blocks that the claim does not hold. The marks tell them: two bits for each address, in the hole `[2 ^ 62, 2 ^ 63)` of the ghost memory: a block
  starts at the address; the address is in a block.
- `GRd d`, `GWr d`: what the claim may read and write in the ghost memory `d`: its bytes and its blocks, as the marks give them. The ghost memory has a byte
  at each address, so the access to another byte is no fault there: each step of the claim's proof must show that it stays in these sets.

**The marks are in the ghost memory only.** The hole of the real memory has no byte of data memory, and no claim reads or writes the hole of the ghost
memory. `HoleKept` of a call of the ghost runtime says nothing of the marks: they are data memory before the call and after it.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- The byte `q` is in a GOT slot of the runtime. -/
def AnyGot [Kraken.Labels] (q : BitVec 64) : Prop := ∃ l ∈ runtimeSyms, InRange (gotAddr l) 8 q

/-- The bytes of a claim entered at `m`, without its blocks. The bytes `X` are none of the runtime's, and the claim may not use them: those of a value that
several claims share, as long as the claim has not seen it published. -/
def GBase [Kraken.Labels] (S : Nat) (R W X : BitVec 64 → Prop) (m : MachineData) (q : BitVec 64) : Prop :=
  AllocRd S R W m [] q ∨ AnyGot q ∨ X q

/-- A block of `L` starts at `p`. -/
def StartsAt (L : List (BitVec 64 × Nat)) (p : BitVec 64) : Prop := ∃ n, (p, n) ∈ L

/-- What `LiveApart` says of the live blocks without the memory: they are pairwise apart, not empty, and end below `2 ^ 64`. -/
def BlocksGood (L : List (BitVec 64 × Nat)) : Prop :=
  L.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ∧ ∀ b ∈ L, 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64

/-- Four bits. -/
def nib (a b c d : Bool) : Nat := a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat

/-- The `j`th address whose marks are in the byte `q` of the hole. -/
def markOf (q : BitVec 64) (j : Nat) : BitVec 64 := BitVec.ofNat 64 (4 * (q.toNat - 2 ^ 62) + j)

open Classical in
/-- Four addresses' marks of `P`. -/
noncomputable def marks4 (P : BitVec 64 → Prop) (q : BitVec 64) : Nat :=
  nib (decide (P (markOf q 0))) (decide (P (markOf q 1))) (decide (P (markOf q 2))) (decide (P (markOf q 3)))

/-- The byte `q` of the hole: the marks of four addresses. -/
noncomputable def markByte (L : List (BitVec 64 × Nat)) (q : BitVec 64) : UInt8 :=
  UInt8.ofNat (marks4 (StartsAt L) q + 16 * marks4 (InWords L) q)

/-- The address `p` is in a block, by the marks of `d`. -/
def Marked (d : DataMem) (p : BitVec 64) : Prop :=
  ((d.get? (BitVec.ofNat 64 (2 ^ 62 + p.toNat / 4))).getD 0).toNat / 16 / 2 ^ (p.toNat % 4) % 2 = 1

/-- What a claim may read in its ghost memory `d`. -/
def GRd [Kraken.Labels] (S : Nat) (R W : BitVec 64 → Prop) (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  AllocRd S R W m [] q ∨ Marked d q

/-- What a claim may write in its ghost memory `d`. The blocks `H` are live, but the claim may only read them: other claims read them too. -/
def GWr (S : Nat) (W : BitVec 64 → Prop) (H : List (BitVec 64 × Nat)) (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  ¬ InHole q ∧ (W q ∨ scratchRet m S q ∨ Marked d q ∧ ¬ InWords H q)

/-- **`d` is the claim's ghost memory at the state `σ`**, as far as the ghost runtime's own bytes tell. -/
structure GInv [Kraken.Labels] (S : Nat) (tb : BitVec 64) (R W X : BitVec 64 → Prop) (m : MachineData) (σ : RtState) (d : DataMem) : Prop where
  own : ∀ q, σ.own q ↔ ¬ GBase S R W X m q ∧ ¬ InWords σ.live q
  hole : ∀ q, InHole q → σ.own q
  base : ∀ q, GBase S R W X m q → ¬ InWords σ.live q
  marks : ∀ q, InHole q → d.get? q = some (markByte σ.live q)
  full : ∀ q, σ.own q → (d.get? q).isSome
  tls : ∀ i, σ.tls i = if i = 0 then tb else 0
  thr : ∀ i, σ.thr i = 0
  /-- The real allocator handed the blocks out (`SmallLive`). -/
  small : ∀ b ∈ σ.live, b.2 < 2 ^ 62

/-- **The ghost runtime**, with the real one's stack budget. -/
def ghostRt [Kraken.Labels] (rt : Runtime) (S : Nat) (tb : BitVec 64) (R W X : BitVec 64 → Prop) (m : MachineData) : Runtime where
  budget := rt.budget
  current := rt.current
  pre := fun _ ↦ True
  Inv := GInv S tb R W X m
  inv_frame := fun _ _ _ h hd ↦ ⟨h.own, h.hole, h.base, fun q hq ↦ (hd q (h.hole q hq)).trans (h.marks q hq),
    fun q hq ↦ hd q hq ▸ h.full q hq, h.tls, h.thr, h.small⟩
  inv_rec := fun _ _ h i hi ht ↦ absurd (h.tls i) (by rw [ite_eq_right (by omega)]; exact ht)
  inv_tls := fun _ _ _ h h' i _ _ ↦ ⟨(h'.tls i).trans (h.tls i).symm, (h'.thr i).trans (h.thr i).symm⟩

end

public section

private theorem nib_inj : ∀ a b c d a' b' c' d' : Bool, nib a b c d = nib a' b' c' d' → a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  decide

private theorem nib_lt : ∀ a b c d : Bool, nib a b c d < 16 := by decide

private theorem nib_bit : ∀ a b c d : Bool, (nib a b c d / 2 ^ 0 % 2 = 1 ↔ a = true) ∧ (nib a b c d / 2 ^ 1 % 2 = 1 ↔ b = true) ∧
    (nib a b c d / 2 ^ 2 % 2 = 1 ↔ c = true) ∧ (nib a b c d / 2 ^ 3 % 2 = 1 ↔ d = true) := by decide

/-- The marks of `p`: their byte, and their place in it. -/
theorem mark_at (p : BitVec 64) : InHole (BitVec.ofNat 64 (2 ^ 62 + p.toNat / 4)) ∧
    markOf (BitVec.ofNat 64 (2 ^ 62 + p.toNat / 4)) (p.toNat % 4) = p := by
  have hp := p.isLt
  have hq : (BitVec.ofNat 64 (2 ^ 62 + p.toNat / 4)).toNat = 2 ^ 62 + p.toNat / 4 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  unfold markOf
  rw [hq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem markByte_nat (L : List (BitVec 64 × Nat)) (q : BitVec 64) :
    (markByte L q).toNat = marks4 (StartsAt L) q + 16 * marks4 (InWords L) q := by
  have h1 : marks4 (StartsAt L) q < 16 := nib_lt _ _ _ _
  have h2 : marks4 (InWords L) q < 16 := nib_lt _ _ _ _
  unfold markByte
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

private theorem marks4_at {P P' : BitVec 64 → Prop} {p : BitVec 64}
    (h : marks4 P (BitVec.ofNat 64 (2 ^ 62 + p.toNat / 4)) = marks4 P' (BitVec.ofNat 64 (2 ^ 62 + p.toNat / 4))) : P p ↔ P' p := by
  have hm := (mark_at p).2
  obtain ⟨h0, h1, h2, h3⟩ := nib_inj _ _ _ _ _ _ _ _ h
  simp only [decide_eq_decide] at h0 h1 h2 h3
  have h4 : p.toNat % 4 = 0 ∨ p.toNat % 4 = 1 ∨ p.toNat % 4 = 2 ∨ p.toNat % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4 | h4 <;> rw [h4] at hm
  · rwa [hm] at h0
  · rwa [hm] at h1
  · rwa [hm] at h2
  · rwa [hm] at h3

/-- **The marks fix the blocks' starts and their bytes.** -/
theorem blocks_of_marks {L L' : List (BitVec 64 × Nat)} (h : ∀ q, InHole q → markByte L q = markByte L' q) (p : BitVec 64) :
    (StartsAt L p ↔ StartsAt L' p) ∧ (InWords L p ↔ InWords L' p) := by
  have hb := congrArg UInt8.toNat (h _ (mark_at p).1)
  rw [markByte_nat, markByte_nat] at hb
  have h1 : ∀ P, marks4 P (BitVec.ofNat 64 (2 ^ 62 + p.toNat / 4)) < 16 := fun _ ↦ nib_lt _ _ _ _
  have := h1 (StartsAt L)
  have := h1 (StartsAt L')
  exact ⟨marks4_at (by omega), marks4_at (by omega)⟩

theorem inWords_nil {q : BitVec 64} : ¬ InWords [] q := fun ⟨_, h, _⟩ ↦ nomatch h

theorem allocRd_iff [Kraken.Labels] {S : Nat} {R W : BitVec 64 → Prop} {m : MachineData} {bs : List (BitVec 64 × Nat)} {q : BitVec 64} :
    AllocRd S R W m bs q ↔ AllocRd S R W m [] q ∨ InWords bs q := by
  unfold AllocRd
  constructor
  · rintro (h | h | h | h | h)
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr (.inl h))))
    · exact .inr h
  · rintro ((h | h | h | h | h) | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact absurd h inWords_nil
    · exact .inr (.inr (.inr (.inr h)))

theorem InWords.perm {L L' : List (BitVec 64 × Nat)} (h : L.Perm L') {q : BitVec 64} (hq : InWords L q) : InWords L' q :=
  hq.imp fun _ hb ↦ ⟨h.mem_iff.mp hb.1, hb.2⟩

theorem inWords_append {L L' : List (BitVec 64 × Nat)} {q : BitVec 64} : InWords (L ++ L') q ↔ InWords L q ∨ InWords L' q := by
  simp only [InWords, List.mem_append, or_and_right, exists_or]

/-- The claim reads the shared blocks `H` as bytes of its own: they are blocks of the ghost memory. -/
theorem allocRd_shared [Kraken.Labels] {S : Nat} {R W : BitVec 64 → Prop} {m : MachineData} {bs H : List (BitVec 64 × Nat)} {q : BitVec 64} :
    AllocRd S (fun q ↦ R q ∨ InWords H q) W m bs q ↔ AllocRd S R W m (bs ++ H) q := by
  unfold AllocRd
  rw [inWords_append]
  tauto

/-- A byte of a range, as a number. -/
theorem inRange_nat {a : BitVec 64} {n : Nat} (hn : a.toNat + n ≤ 2 ^ 64) {q : BitVec 64} :
    InRange a n q ↔ a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + n := by
  unfold InRange
  have := q.isLt
  have := a.isLt
  rw [BitVec.toNat_sub]
  constructor
  · intro h
    by_cases hle : a.toNat ≤ q.toNat
    · rw [show 2 ^ 64 - a.toNat + q.toNat = (q.toNat - a.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
  · intro ⟨h1, h2⟩
    rw [show 2 ^ 64 - a.toNat + q.toNat = (q.toNat - a.toNat) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

theorem apart_self {b : BitVec 64 × Nat} (hb : 0 < b.2) : ¬ Apart b.1 b.2 b.1 b.2 := by
  unfold Apart
  omega

theorem BlocksGood.of_live {σ : RtState} {d : DataMem} (h : LiveApart σ d) : BlocksGood σ.live := ⟨h.2.1, fun b hb ↦ (h.2.2 b hb).2.2.2.2⟩

/-- Such blocks are different. -/
theorem BlocksGood.nodup {L : List (BitVec 64 × Nat)} (h : BlocksGood L) : L.Nodup :=
  List.Pairwise.imp_of_mem (R := fun b b' : BitVec 64 × Nat ↦ Apart b.1 b.2 b'.1 b'.2) (S := (· ≠ ·))
    (fun {b b'} hb _ ha he ↦ apart_self (h.2 b hb).1 (by subst he; exact ha)) h.1

theorem live_nodup {σ : RtState} {d : DataMem} (h : LiveApart σ d) : σ.live.Nodup := (BlocksGood.of_live h).nodup

section
variable [Kraken.Labels] {S : Nat} {tb : BitVec 64} {R W X : BitVec 64 → Prop} {m : MachineData} {σ σ' : RtState} {d : DataMem}

/-- What the ghost state tells of its blocks. -/
theorem GInv.blk (h : GInv S tb R W X m σ d) (hl : LiveApart σ d) (b : BitVec 64 × Nat) (hb : b ∈ σ.live) :
    NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧ b.2 < 2 ^ 62 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64 :=
  have hl := (hl.2.2 b hb).2
  ⟨hl.1, hl.2.1, h.small b hb, hl.2.2.2⟩

/-- The marks tell the blocks' bytes. -/
theorem GInv.marked (h : GInv S tb R W X m σ d) {q : BitVec 64} : Marked d q ↔ InWords σ.live q := by
  classical
  have hm := (mark_at q).2
  unfold Marked
  rw [h.marks _ (mark_at q).1, Option.getD_some, markByte_nat]
  have h1 : marks4 (StartsAt σ.live) (BitVec.ofNat 64 (2 ^ 62 + q.toNat / 4)) < 16 := nib_lt _ _ _ _
  rw [show (marks4 (StartsAt σ.live) (BitVec.ofNat 64 (2 ^ 62 + q.toNat / 4)) +
    16 * marks4 (InWords σ.live) (BitVec.ofNat 64 (2 ^ 62 + q.toNat / 4))) / 16 =
      marks4 (InWords σ.live) (BitVec.ofNat 64 (2 ^ 62 + q.toNat / 4)) by omega]
  obtain ⟨h0, h1, h2, h3⟩ := nib_bit (decide (InWords σ.live (markOf (BitVec.ofNat 64 (2 ^ 62 + q.toNat / 4)) 0)))
    (decide (InWords σ.live (markOf (BitVec.ofNat 64 (2 ^ 62 + q.toNat / 4)) 1)))
    (decide (InWords σ.live (markOf (BitVec.ofNat 64 (2 ^ 62 + q.toNat / 4)) 2)))
    (decide (InWords σ.live (markOf (BitVec.ofNat 64 (2 ^ 62 + q.toNat / 4)) 3)))
  have h4 : q.toNat % 4 = 0 ∨ q.toNat % 4 = 1 ∨ q.toNat % 4 = 2 ∨ q.toNat % 4 = 3 := by omega
  unfold marks4
  rcases h4 with h4 | h4 | h4 | h4 <;> rw [h4] at hm ⊢
  · rw [h0, decide_eq_true_eq, hm]
  · rw [h1, decide_eq_true_eq, hm]
  · rw [h2, decide_eq_true_eq, hm]
  · rw [h3, decide_eq_true_eq, hm]

/-- **No call takes a byte of the ghost memory away**: after a call that keeps what is neither the ghost runtime's nor a block's, each byte is data memory
still. -/
theorem GInv.kept {d' : DataMem} (h : GInv S tb R W X m σ d) (h' : GInv S tb R W X m σ' d') (hl' : LiveApart σ' d') {G : BitVec 64 → Prop}
    (hG : ∀ q, G q → InWords σ.live q) (hk : KeptOff (fun q ↦ σ.own q ∨ G q) d d') : Kept d d' := fun q hq ↦ by
  by_cases ho : σ.own q ∨ G q
  · by_cases ho' : σ'.own q
    · exact h'.full q ho'
    · have hb : ¬ GBase S R W X m q := fun hb ↦ ho.elim (fun ho ↦ ((h.own q).mp ho).1 hb) fun hg ↦ h.base q hb (hG q hg)
      obtain ⟨b, hb', hr⟩ : InWords σ'.live q := Classical.byContradiction fun hw ↦ ho' ((h'.own q).mpr ⟨hb, hw⟩)
      have := (hl'.2.2 b hb').1 (q - b.1).toNat hr
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, show b.1 + (q - b.1) = q by bv_omega] at this
  · exact hk q ho hq

/-- **The memory alone fixes the blocks**, up to their order: what a list of live blocks tells without the memory is enough. -/
theorem GInv.live_perm' (h : GInv S tb R W X m σ d) (h' : GInv S tb R W X m σ' d) (hl : BlocksGood σ.live) (hl' : BlocksGood σ'.live) :
    σ.live.Perm σ'.live := by
  have hbl := blocks_of_marks fun q hq ↦ Option.some.inj ((h.marks q hq).symm.trans (h'.marks q hq))
  have hst := fun p ↦ (hbl p).1
  have hwd := fun p ↦ (hbl p).2
  have key : ∀ {σ σ' : RtState}, BlocksGood σ.live → BlocksGood σ'.live → (∀ p, StartsAt σ.live p ↔ StartsAt σ'.live p) →
      (∀ p, InWords σ.live p ↔ InWords σ'.live p) → ∀ b ∈ σ.live, b ∈ σ'.live := by
    intro σ σ' hl hl' hst hwd ⟨p, n⟩ hp
    obtain ⟨n', hp'⟩ := (hst p).mp ⟨n, hp⟩
    have short : ∀ {σ σ' : RtState} {n n' : Nat}, BlocksGood σ.live → BlocksGood σ'.live → (∀ p, StartsAt σ.live p ↔ StartsAt σ'.live p) →
        (∀ p, InWords σ.live p ↔ InWords σ'.live p) → (p, n) ∈ σ.live → (p, n') ∈ σ'.live → ¬ n < n' := by
      intro σ σ' n n' hl hl' hst hwd hp hp' hlt
      have hn := (hl.2 _ hp)
      have hn' := (hl'.2 _ hp')
      simp only at hn hn'
      -- the byte after the short block is in another block of `σ`, which starts there
      have ht : (p + BitVec.ofNat 64 n).toNat = p.toNat + n := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      obtain ⟨⟨r, k⟩, hr, hrq⟩ := (hwd (p + BitVec.ofNat 64 n)).mpr
        ⟨_, hp', (inRange_nat (by simp only; omega)).mpr (by simp only [ht]; omega)⟩
      have hk := (hl.2 _ hr)
      simp only at hk hrq
      rw [inRange_nat (by omega), ht] at hrq
      have hne : (p, n) ≠ (r, k) := fun he ↦ by cases he; omega
      have ha := live_apart hl.1 _ hp _ hr hne
      unfold Apart at ha
      simp only at ha
      obtain ⟨k', hr'⟩ := (hst r).mp ⟨k, hr⟩
      have hk' := (hl'.2 _ hr')
      simp only at hk'
      have hne' : (p, n') ≠ (r, k') := fun he ↦ by cases he; omega
      have ha' := live_apart hl'.1 _ hp' _ hr' hne'
      unfold Apart at ha'
      simp only at ha'
      omega
    have h1 := short hl hl' hst hwd hp hp'
    have h2 := short hl' hl (fun p ↦ (hst p).symm) (fun p ↦ (hwd p).symm) hp' hp
    obtain rfl : n = n' := by omega
    exact hp'
  exact (List.perm_ext_iff_of_nodup hl.nodup hl'.nodup).mpr fun b ↦
    ⟨key hl hl' hst hwd b, key hl' hl (fun p ↦ (hst p).symm) (fun p ↦ (hwd p).symm) b⟩

theorem GInv.live_perm (h : GInv S tb R W X m σ d) (h' : GInv S tb R W X m σ' d) (hl : LiveApart σ d) (hl' : LiveApart σ' d) :
    σ.live.Perm σ'.live := h.live_perm' h' (.of_live hl) (.of_live hl')

end

end

end ProverAsm.Runtime
