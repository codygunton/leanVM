module

public import ProverAsm.Runtime.X64.Fmt.Spec
public import ProverAsm.Runtime.X64.Spawn.CStrFromVec
public import ProverAsm.Runtime.X64.Spawn.GrowBytes
public import ProverAsm.Runtime.X64.Spawn.HooksDrop
public import ProverAsm.Runtime.X64.Spawn.NameFormat
public import ProverAsm.Runtime.X64.Spawn.ThreadNew

/-!
# The callees of a later spawn turn stay off a started worker's bytes

While the creator starts a later worker, the workers it started before may still run up to their first waits. This
module shows that the pinned functions that a later turn calls (`format_inner`, `Thread::new`, `SpawnHooks::drop`) read
and write no byte of a set `N` that the caller chooses: what those starts change (`WorkerDid.wrote`), with the heap
blocks `H` that hold some of it.

- `Hidden N H σ L m`: `N` is data memory, not the runtime's, in no GOT slot of the runtime's, and in no live block but
  those of `H`, which lie in `N`; `L` are blocks of the caller's. It holds again after each call.
- `hideRt`: the runtime that also owns `N`, and whose invariant fixes its bytes. The contracts of `malloc` and `realloc`
  for it follow from the given ones (`malloc_hide`, `realloc_hide`). The functions' proofs hold for every runtime, and
  their walks touch no byte that the runtime owns: so for `hideRt` they stay off `N`.
- `Hidden.pre`, `Eff.unhide`: a call's entry and its effect, from the one runtime to the other.
- `thread_new_off`, `hooks_drop_off`, `name_format_off`: the functions' contracts, unchanged, by runs under `Off N`.

What the library's functions read inside their own calls is not in here (`Off`).
-/

namespace ProverAsm.Runtime.Spawn

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo
open ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym (step1Acc)

@[expose] public section

/-- No byte of the `n` at `a` is in `N`. -/
def OffN (N : BitVec 64 → Prop) (a : BitVec 64) (n : Nat) : Prop := ∀ i < n, ¬ N (a + BitVec.ofNat 64 i)

/-- No byte of `N` is on the call's stack. -/
def OffStack (N : BitVec 64 → Prop) (S : Nat) (m : MachineData) : Prop := ∀ p, N p → ¬ scratchRet m S p

/-- `σ` is `σ1` with the bytes `N` its own and the blocks `H` not live, and `N` holds what it holds in `d0`. The
threads are the same. -/
structure Hid (rt : Runtime) (N : BitVec 64 → Prop) (H : List Blk) (d0 : DataMem) (σ σ1 : RtState) (d : DataMem) :
    Prop where
  inv : rt.Inv σ1 d
  own : ∀ p, σ.own p ↔ σ1.own p ∨ N p
  off : ∀ p, N p → ¬ σ1.own p
  live : σ1.live.Perm (σ.live ++ H)
  same : ∀ p, N p → d.get? p = d0.get? p
  thrs : SameThreads σ1 σ
  arg : σ.arg = σ1.arg

/-- **The runtime that also owns `N`.** -/
def hideRt (rt : Runtime) (N : BitVec 64 → Prop) (H : List Blk) (d0 : DataMem) : Runtime where
  budget := rt.budget
  current := rt.current
  pre _ := True
  Inv σ d := ∃ σ1, Hid rt N H d0 σ σ1 d
  inv_frame := fun _ _ _ ⟨σ1, h⟩ hs ↦ ⟨σ1, { h with
    inv := rt.inv_frame σ1 _ _ h.inv fun p hp ↦ hs p ((h.own p).mpr (.inl hp))
    same := fun p hp ↦ (hs p ((h.own p).mpr (.inr hp))).trans (h.same p hp) }⟩
  inv_rec := fun σ d ⟨σ1, h⟩ i h0 ht ↦ by
    have e1 : σ.tls = σ1.tls := h.thrs.1
    have e2 : σ.thr = σ1.thr := h.thrs.2
    obtain ⟨r1, v, r2, r3, r4⟩ := rt.inv_rec σ1 d h.inv i h0 (by rwa [e1] at ht)
    simp only [ThreadRec, e1, e2, h.arg]
    exact ⟨fun q hq ↦ (h.own q).mpr (.inl (r1 q hq)), v, r2, r3, fun hv ↦
      ⟨fun q hq ↦ (h.own q).mpr (.inl ((r4 hv).1 q hq)), (r4 hv).2⟩⟩
  inv_tls := fun σ σ' _ ⟨σ1, h⟩ ⟨σ2, h'⟩ i h0 h0' ↦ by
    have e1 : σ.tls = σ1.tls := h.thrs.1
    have e2 : σ.thr = σ1.thr := h.thrs.2
    have e3 : σ'.tls = σ2.tls := h'.thrs.1
    have e4 : σ'.thr = σ2.thr := h'.thrs.2
    rw [e1] at h0
    rw [e3] at h0'
    rw [e1, e2, e3, e4]
    exact rt.inv_tls _ _ _ h.inv h'.inv i h0 h0'

/-- **The bytes `N` and the blocks `H` in `d0`.** -/
structure HideOk [Kraken.Labels] (N : BitVec 64 → Prop) (H : List Blk) (d0 : DataMem) : Prop where
  map : ∀ p, N p → (d0.get? p).isSome
  blk : ∀ b ∈ H, ∀ i < b.2, N (b.1 + BitVec.ofNat 64 i)
  pw : H.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2
  live : ∀ b ∈ H, Mapped d0 b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧ b.2 < 2 ^ 63 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64
  got : ∀ b ∈ H, GotApart b.1 b.2

/-- **What the caller says of `N`** at `m`, the runtime at `σ`, the caller's blocks `take` among the live ones. -/
structure Hidden [Kraken.Labels] (N : BitVec 64 → Prop) (H : List Blk) (σ : RtState) (take : List Blk)
    (m : MachineData) : Prop where
  live : ∃ R, σ.live.Perm ((take ++ R) ++ H) ∧ ∀ b ∈ take ++ R, OffN N b.1 b.2
  blk : ∀ b ∈ H, ∀ i < b.2, N (b.1 + BitVec.ofNat 64 i)
  at_ : ∀ p, N p → (m.dmem.get? p).isSome ∧ ¬ σ.own p
  got : ∀ l ∈ runtimeSyms, OffN N (gotAddr l) 8

end

public section

instance takes_off [Host] {rt : Runtime} {N : BitVec 64 → Prop} {H : List Blk} {d0 : DataMem} :
    Takes (hideRt rt N H d0) (Off N) where
  lift := fun _ _ ⟨_, h⟩ _ _ hs ↦ .inl (Kraken.Effects.AllAcc.mono (fun q hq hn ↦ hq ((h.own q).mpr (.inr hn)))
    (fun q hq hn ↦ hq ((h.own q).mpr (.inr hn))) hs)
  lib := fun _ hl _ _ h ↦ off_lib hl h

/-- `Off N` reads a constant that has no byte in `N`. -/
theorem takesRd_off [Host] {rt : Runtime} {N : BitVec 64 → Prop} {H : List Blk} {d0 : DataMem} {a : BitVec 64} {n : Nat}
    (ha : OffN N a n) : TakesRd (hideRt rt N H d0) (Off N) a n := fun _ _ ⟨_, h⟩ _ _ hs ↦
  .inl (Kraken.Effects.AllAcc.mono (fun q hq hn ↦ hq.elim (fun hq ↦ hq ((h.own q).mpr (.inr hn))) fun hq ↦ by
      obtain ⟨i, hi, rfl⟩ := inRange_off hq
      exact ha i hi hn)
    (fun q hq hn ↦ hq ((h.own q).mpr (.inr hn))) hs)

section
variable [Kraken.Labels] {rt : Runtime} {N : BitVec 64 → Prop} {H : List Blk} {d0 d : DataMem} {S : Nat}
  {σ σ' σ1 σ1' : RtState} {m m' : MachineData} {G : BitVec 64 → Prop} {L take give : List Blk} {q : BitVec 64} {n : Nat}

/-- **The runtime itself**, from the one that also owns `N`. -/
theorem Hid.real (ho : HideOk N H d0) (h : Hid rt N H d0 σ σ1 d) (hl : LiveApart σ d) (hg : GotSlots σ d) :
    LiveApart σ1 d ∧ GotSlots σ1 d := by
  have mem : ∀ b, b ∈ σ1.live → b ∈ σ.live ∨ b ∈ H := fun b hb ↦ List.mem_append.mp (h.live.mem_iff.mp hb)
  refine ⟨⟨fun b hb i hi hp ↦ ?_, ?_, fun b hb ↦ ?_⟩, fun l hl' ↦ ?_, fun b hb ↦ ?_, hg.2.2⟩
  · exact (mem b hb).elim (fun hb ↦ hl.1 b hb i hi ((h.own _).mpr (.inl hp))) fun hb ↦ h.off _ (ho.blk b hb i hi) hp
  · refine (List.Perm.pairwise_iff (fun h ↦ Or.symm h) h.live).mpr (List.pairwise_append.mpr ⟨hl.2.1, ho.pw, ?_⟩)
    intro b hb c hc
    obtain ⟨-, b2, -, -, b5, -⟩ := hl.2.2 b hb
    obtain ⟨-, c2, -, -, c5, -⟩ := ho.live c hc
    refine apart_of_off b5 c5 b2 c2 fun i hi hin ↦ ?_
    obtain ⟨j, hj, he⟩ := inRange_off hin
    exact hl.1 b hb i hi ((h.own _).mpr (.inr (he ▸ ho.blk c hc j hj)))
  · rcases mem b hb with hb | hb
    · exact hl.2.2 b hb
    · obtain ⟨h1, h2⟩ := ho.live b hb
      exact ⟨fun i hi ↦ by rw [h.same _ (ho.blk b hb i hi)]; exact h1 i hi, h2⟩
  · obtain ⟨h1, h2, h3⟩ := hg.1 l hl'
    exact ⟨h1, h2, fun i hi hp ↦ h3 i hi ((h.own _).mpr (.inl hp))⟩
  · exact (mem b hb).elim (hg.2.1 b) (ho.got b)

/-- A call's precondition, for the runtime itself. -/
theorem Hid.rtPre (ho : HideOk N H d0) (h : Hid rt N H d0 σ σ1 m.dmem) (hp : RtPre (hideRt rt N H d0) S σ m) :
    RtPre rt S σ1 m := by
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := hp
  obtain ⟨h7, h8⟩ := h.real ho h3 h5
  exact ⟨h1, h.inv, h7, fun p hs hp ↦ h4 p hs ((h.own p).mpr (.inl hp)), h8, h6⟩

/-- **A call's return**, for the runtime that also owns `N`: the call neither takes nor gives a byte of `N`. -/
theorem Hid.rtPost (ho : HideOk N H d0) (h : Hid rt N H d0 σ σ1 m.dmem) (hp : RtPre (hideRt rt N H d0) S σ m)
    (hq : RtPost rt S σ1 σ1' G m m') (hG : ∀ p, G p → ¬ N p) (hL : σ1'.live.Perm (L ++ H))
    (hnew : ∀ b ∈ L, b ∈ σ.live ∨ ∀ i < b.2, ¬ N (b.1 + BitVec.ofNat 64 i)) :
    RtPost (hideRt rt N H d0) S σ { σ1' with own := fun p ↦ σ1'.own p ∨ N p, live := L } G m m' := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hq
  obtain ⟨p1, -, p3, p4, p5, -⟩ := hp
  have hmap : ∀ p, N p → (m.dmem.get? p).isSome := fun p hn ↦ by rw [h.same p hn]; exact ho.map p hn
  have hno : ∀ p, N p → ¬ (m.dmem.get? p).isNone := fun p hn hx ↦ by
    have := hmap p hn
    rw [Option.isNone_iff_eq_none.mp hx] at this
    cases this
  have mem : ∀ b ∈ L, b ∈ σ1'.live := fun b hb ↦ hL.mem_iff.mpr (List.mem_append_left _ hb)
  refine ⟨q1, ⟨σ1', q2, fun _ ↦ Iff.rfl, fun p hn hp ↦ ?_, hL, fun p hn ↦ ?_, ⟨rfl, rfl⟩, rfl⟩,
    ⟨fun b hb i hi hp ↦ ?_, ?_, fun b hb ↦
    q3.2.2 b (mem b hb)⟩, fun p hp ↦ q4 p fun h' ↦ hp (h'.imp (fun h' ↦ (h.own p).mpr (.inl h')) id), fun p hp ↦ ?_,
    ⟨fun l hl ↦ ?_, fun b hb ↦ q6.2.1 b (mem b hb), q6.2.2⟩,
    q7.1.trans h.thrs.1.symm, q7.2.trans h.thrs.2.symm⟩
  · rcases q5 p hp with h' | h' | h'
    · exact h.off p hn h'
    · exact hno p hn h'
    · exact hG p h' hn
  · refine (q4 p fun h' ↦ ?_).trans (h.same p hn)
    rcases h' with h' | h' | h' | h'
    · exact h.off p hn h'
    · exact p4 p (scratch_ret p1 h') ((h.own p).mpr (.inr hn))
    · exact hG p h' hn
    · exact hno p hn h'
  · rcases hp with hp | hp
    · exact q3.1 b (mem b hb) i hi hp
    · exact (hnew b hb).elim (fun hb ↦ p3.1 b hb i hi ((h.own _).mpr (.inr hp))) fun hb ↦ hb i hi hp
  · exact (List.pairwise_append.mp ((List.Perm.pairwise_iff (fun h ↦ Or.symm h) hL).mp q3.2.1)).1
  · exact hp.elim (fun hp ↦ (q5 p hp).imp (fun h' ↦ (h.own p).mpr (.inl h')) id) fun hp ↦ .inl ((h.own p).mpr (.inr hp))
  · obtain ⟨h1, h2, h3⟩ := q6.1 l hl
    exact ⟨h1, h2, fun i hi hp ↦ hp.elim (h3 i hi) fun hp ↦ (p5.1 l hl).2.2 i hi ((h.own _).mpr (.inr hp))⟩

/-- **A block handed out** has no byte of `N`. -/
theorem Hid.handed (ho : HideOk N H d0) (h : Hid rt N H d0 σ σ1 m.dmem) (hG : ∀ p, G p → ¬ N p)
    (hh : Handed S σ1 σ1' G m m' q n) :
    OffN N q n ∧ Handed S σ { σ1' with own := fun p ↦ σ1'.own p ∨ N p, live := L } G m m' q n := by
  have hN : OffN N q n := fun i hi hn ↦ by
    rcases (hh.2.2 i hi).1 with h' | h' | h'
    · exact h.off _ hn h'
    · have := ho.map _ hn
      rw [← h.same _ hn, Option.isNone_iff_eq_none.mp h'] at this
      cases this
    · exact hG _ h' hn
  exact ⟨hN, hh.1, hh.2.1, fun i hi ↦ ⟨(hh.2.2 i hi).1.imp (fun h' ↦ (h.own _).mpr (.inl h')) id,
    fun h' ↦ h'.elim (hh.2.2 i hi).2.1 (hN i hi), (hh.2.2 i hi).2.2⟩⟩

end

section
variable [Host] {rt : Runtime} {N : BitVec 64 → Prop} {H : List Blk} {d0 : DataMem} {S : Nat}

/-- **`malloc`** for the runtime that also owns `N`. -/
theorem malloc_hide (ho : HideOk N H d0) (h : MallocSpec rt S) : MallocSpec (hideRt rt N H d0) S := by
  rintro σ m ⟨hp, h2, h3⟩
  obtain ⟨σ1, h1⟩ := hp.2.1
  refine (h σ1 m ⟨h1.rtPre ho hp, h2, h3⟩).mono fun st ⟨h4, h5, ⟨σ1', h6, h7, h8⟩, h9⟩ ↦ ⟨h4, h5, ?_, h9⟩
  have hG : ∀ p, (fun _ : BitVec 64 ↦ False) p → ¬ N p := fun _ h ↦ h.elim
  rcases h7 with ⟨h7, hl⟩ | ⟨h7, hh, ha, hl⟩
  · exact ⟨_, h1.rtPost ho hp h6 hG (L := σ.live) (hl ▸ h1.live) fun _ ↦ .inl, .inl ⟨h7, rfl⟩, h8⟩
  · obtain ⟨hN, hh'⟩ := h1.handed (L := (reg st.data .rax, (reg m .rdi).toNat) :: σ.live) ho hG hh
    exact ⟨_, h1.rtPost ho hp h6 hG (hl ▸ h1.live.cons _) fun b hb ↦ (List.mem_cons.mp hb).elim
      (fun e ↦ .inr (by rw [e]; exact hN)) .inl, .inr ⟨h7, hh', ha, rfl⟩, h8⟩

/-- **`realloc`** for the runtime that also owns `N`. -/
theorem realloc_hide (ho : HideOk N H d0) (h : ReallocSpec rt S) : ReallocSpec (hideRt rt N H d0) S := by
  rintro σ n0 m ⟨hp, h2, h3⟩
  obtain ⟨σ1, h1⟩ := hp.2.1
  have hG : ∀ p, InRange (reg m .rdi) n0 p → ¬ N p := fun p hin hn ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hin
    exact hp.2.2.1.1 _ h2 i hi ((h1.own _).mpr (.inr hn))
  refine (h σ1 n0 m ⟨h1.rtPre ho hp, h1.live.mem_iff.mpr (List.mem_append_left _ h2), h3⟩).mono
    fun st ⟨h4, h5, ⟨σ1', h6, h8⟩, h9⟩ ↦ ⟨h4, h5, ?_, h9⟩
  rcases h6 with ⟨h7, h6, hl⟩ | ⟨h7, h6, hh, ha, hb, hl⟩
  · exact ⟨_, .inl ⟨h7, h1.rtPost ho hp h6 (fun _ h ↦ h.elim) (L := σ.live) (hl ▸ h1.live) fun _ ↦ .inl, rfl⟩, h8⟩
  · obtain ⟨hN, hh'⟩ := h1.handed
      (L := (reg st.data .rax, (reg m .rsi).toNat) :: σ.live.erase (reg m .rdi, n0)) ho hG hh
    have he : (σ1.live.erase (reg m .rdi, n0)).Perm (σ.live.erase (reg m .rdi, n0) ++ H) := by
      have := h1.live.erase (reg m .rdi, n0)
      rwa [List.erase_append_left _ h2] at this
    exact ⟨_, .inr ⟨h7, h1.rtPost ho hp h6 hG (hl ▸ he.cons _) fun b hb ↦ (List.mem_cons.mp hb).elim
      (fun e ↦ .inr (by rw [e]; exact hN)) fun hb ↦ .inl (List.mem_of_mem_erase hb), hh', ha, hb, rfl⟩, h8⟩

end

section
variable [Kraken.Labels] {rt : Runtime} {N : BitVec 64 → Prop} {H : List Blk} {S : Nat} {σ : RtState}
  {G : BitVec 64 → Prop} {take give R : List Blk} {m m' : MachineData} {a : BitVec 64} {n : Nat}

/-- **The runtime's state** at a call of `hideRt`. -/
abbrev hst (N : BitVec 64 → Prop) (σ : RtState) (L : List Blk) : RtState :=
  { σ with own := fun p ↦ σ.own p ∨ N p, live := L }

/-- **A call's entry**, for the runtime that also owns `N`. -/
theorem Hidden.pre (h : Hidden N H σ take m) (hs : OffStack N S m) (hc : CallOk rt S σ take m) :
    ∃ R, HideOk N H m.dmem ∧ Hid rt N H m.dmem (hst N σ (take ++ R)) σ m.dmem ∧
    CallOk (hideRt rt N H m.dmem) S (hst N σ (take ++ R)) take m := by
  obtain ⟨R, hR, hoff⟩ := h.live
  obtain ⟨⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8⟩, -, h10⟩ := hc
  have memH : ∀ b ∈ H, b ∈ σ.live := fun b hb ↦ hR.mem_iff.mpr (List.mem_append_right _ hb)
  have memR : ∀ b ∈ take ++ R, b ∈ σ.live := fun b hb ↦ hR.mem_iff.mpr (List.mem_append_left _ hb)
  have hpw := List.pairwise_append.mp ((List.Perm.pairwise_iff (fun h ↦ Or.symm h) hR).mp h3.2.1)
  have hid : Hid rt N H m.dmem (hst N σ (take ++ R)) σ m.dmem :=
    ⟨h2, fun _ ↦ Iff.rfl, fun p hn ↦ (h.at_ p hn).2, hR, fun _ _ ↦ rfl, ⟨rfl, rfl⟩, rfl⟩
  refine ⟨R, ⟨fun p hn ↦ (h.at_ p hn).1, h.blk, hpw.2.1, fun b hb ↦ h3.2.2 b (memH b hb),
    fun b hb ↦ h5.2.1 b (memH b hb)⟩, hid, ⟨⟨h1, ⟨σ, hid⟩, ⟨fun b hb i hi hp ↦ ?_, hpw.1, fun b hb ↦
    h3.2.2 b (memR b hb)⟩, fun p hsc hp ↦ ?_, ⟨fun l hl ↦ ?_, fun b hb ↦ h5.2.1 b (memR b hb), h5.2.2⟩, h6⟩, h7, h8⟩,
    ⟨R, List.Perm.refl _⟩, h10⟩
  · exact hp.elim (h3.1 b (memR b hb) i hi) (hoff b hb i hi)
  · exact hp.elim (h4 p hsc) fun hn ↦ hs p hn hsc
  · obtain ⟨g1, g2, g3⟩ := h5.1 l hl
    exact ⟨g1, g2, fun i hi hp ↦ hp.elim (g3 i hi) (h.got l hl i hi)⟩

omit [Kraken.Labels] in
/-- The caller's bytes off `N`. -/
theorem hide_bytes {L : List Blk} (h : CallerBytes σ S m a n) (hn : OffN N a n) :
    CallerBytes (hst N σ L) S m a n :=
  ⟨h.1, h.2.1, fun i hi ↦ ⟨fun hp ↦ hp.elim (h.2.2 i hi).1 (hn i hi), (h.2.2 i hi).2⟩⟩

/-- **A call's effect**, for the runtime itself: `N` keeps its bytes and is hidden again. -/
theorem _root_.ProverAsm.Runtime.Topo.Eff.unhide {σ' : RtState} (h0 : Hidden N H σ take m) (ho : HideOk N H m.dmem)
    (h : Hid rt N H m.dmem (hst N σ (take ++ R)) σ m.dmem)
    (e : Eff (hideRt rt N H m.dmem) S (hst N σ (take ++ R)) σ' G take give m m') :
    ∃ σ1, Eff rt S σ σ1 G take give m m' ∧ Hidden N H σ1 give m' ∧ ∀ p, N p → m'.dmem.get? p = m.dmem.get? p := by
  obtain ⟨⟨q1, ⟨σ1, h1⟩, q3, q4, q5, q6, q7⟩, e2, e3, e4, e5, e6, e7⟩ := e
  obtain ⟨h2, h3⟩ := h1.real ho q3 q6
  have up : ∀ p, σ1.own p → σ'.own p := fun p hp ↦ (h1.own p).mpr (.inl hp)
  have hN : ∀ b ∈ σ'.live, OffN N b.1 b.2 := fun b hb i hi hn ↦ q3.1 b hb i hi ((h1.own _).mpr (.inr hn))
  obtain ⟨lk0, hlk0⟩ := e3 R (List.Perm.refl _)
  have ht : SameThreads σ σ1 := ⟨h1.thrs.1.symm.trans q7.1, h1.thrs.2.symm.trans q7.2⟩
  refine ⟨σ1, ⟨⟨q1, h1.inv, h2, fun p hp ↦ ?_, fun p hp ↦ ?_, h3, ht⟩, fun p hp ↦ ?_, fun R' hR' ↦ ?_,
    fun b hb p hp ↦ ?_, e5, e6, fun b hb ↦ ?_⟩, ⟨⟨lk0 ++ R, h1.live.trans (hlk0.append_right H),
    fun b hb ↦ hN b (hlk0.mem_iff.mpr hb)⟩, h0.blk, fun p hn ↦
    ⟨by rw [h1.same p hn]; exact ho.map p hn, h1.off p hn⟩, h0.got⟩, h1.same⟩
  · by_cases hn : N p
    · exact h1.same p hn
    · exact q4 p fun h' ↦ hp (h'.imp (fun h' ↦ h'.resolve_right hn) id)
  · exact (q5 p (up p hp)).imp (fun h' ↦ h'.resolve_right fun hn ↦ h1.off p hn hp) id
  · exact (e2 p (up p hp)).imp (fun h' ↦ h'.resolve_right fun hn ↦ h1.off p hn hp) id
  · obtain ⟨lk, hlk⟩ := e3 R (List.Perm.refl _)
    have hRR : (R ++ H).Perm R' := by
      have := h.live.symm.trans hR'
      rw [List.append_assoc] at this
      exact (List.perm_append_left_iff take).mp this
    refine ⟨lk, h1.live.trans ((hlk.append_right H).trans ?_)⟩
    rw [List.append_assoc, List.append_assoc]
    exact ((hRR.append_left lk)).append_left give
  · obtain ⟨lk, hlk⟩ := e3 R (List.Perm.refl _)
    refine (e4 b hb p hp).imp (fun h' ↦ h'.resolve_right fun hn ↦ ?_) id
    obtain ⟨i, hi, rfl⟩ := inRange_off hp
    exact hN b (hlk.mem_iff.mpr (List.mem_append_left _ hb)) i hi hn
  · rcases List.mem_append.mp (h1.live.mem_iff.mp hb) with hb | hb
    · refine (e7 b hb).imp (fun hb ↦ h.live.mem_iff.mpr (List.mem_append_left _ hb)) fun hz p hp ↦
        (hz p hp).imp (fun h' ↦ h'.resolve_right fun hn ↦ ?_) id
      obtain ⟨i, hi, rfl⟩ := inRange_off hp
      exact hN b hb i hi hn
    · exact .inl (h.live.mem_iff.mpr (List.mem_append_right _ hb))

end

section
variable [Host] {rt : Runtime} {N : BitVec 64 → Prop} {H : List Blk} {S S0 k k' k'' : Nat}

/-- **`SpawnHooks::drop` stays off `N`.** -/
theorem hooks_drop_off (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.SpawnHooksDrop.code k) (hS : 56 ≤ S)
    (σ : RtState) :
    SpecR (Off N) (Kraken.label! hooksDropLabel)
      (fun m ↦ HooksDropPre rt S σ m ∧ Hidden N H σ [] m ∧ OffStack N S m ∧ OffN N (reg m .rdi) 8)
      (fun m m' ↦ ∃ σ', (Eff rt S σ σ' (InRange (reg m .rdi) 8) [] [] m m' ∧ Hidden N H σ' [] m' ∧
        ∀ p, N p → m'.dmem.get? p = m.dmem.get? p) ∧ WordAt m'.dmem (reg m .rdi) 8 0) := by
  rintro m ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
  obtain ⟨R, ho, hid, hc⟩ := h4.pre h5 h1
  refine (HooksDrop.hooks_drop_spec (rt := hideRt rt N H m.dmem) hp hS _ m ⟨hc, ⟨hide_bytes h2.1 h6, h2.2⟩, h3⟩).monoR
    fun st ⟨h7, h8, e, h9⟩ ↦ ⟨h7, h8, ?_⟩
  obtain ⟨σ', e⟩ := e.unhide h4 ho hid
  exact ⟨σ', e, h9⟩

/-- **`Thread::new` stays off `N`**, with its callees. -/
theorem thread_new_off (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ThreadNew.code k)
    (hc : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.CStringFromVec.code k')
    (hg : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow.code k'') (hmal : MallocSpec rt S0)
    (hre : ReallocSpec rt S0) (hS : 192 + S0 ≤ S) (σ : RtState) (p : BitVec 64) (cap n : Nat) :
    SpecOrStopR (Off N) (Kraken.label! threadNewLabel)
      (fun m ↦ ThreadNewPre rt S σ p cap n m ∧ Hidden N H σ [(p, cap)] m ∧ OffStack N S m ∧ OffN N (reg m .rsi) 24 ∧
        OffN N tnConst 16)
      (fun m m' ↦ ∃ σ' q, (Eff rt S σ σ' NoG [(p, cap)] [(reg m' .rax, 48), (q, n + 1)] m m' ∧
        Hidden N H σ' [(reg m' .rax, 48), (q, n + 1)] m' ∧ ∀ p, N p → m'.dmem.get? p = m.dmem.get? p) ∧
        ThreadNewRes n q m') := by
  rintro m ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩
  obtain ⟨R, ho, hid, hok⟩ := h4.pre h5 h1
  have hm := malloc_hide ho hmal
  have hr := realloc_hide ho hre
  have hb : GrowBytesSpecR (Off N) (hideRt rt N H m.dmem) (48 + S0) := grow_bytes_spec hg hm hr (by omega)
  have hv : CStrFromVecSpecR (Off N) (hideRt rt N H m.dmem) (112 + S0) :=
    CStrFromVec.cstr_from_vec_spec hc (hr.up (by omega)) hb (by omega)
  refine (ThreadNew.thread_new_specR (takesRd_off h7) hp hv (hm.up (by omega)) (by omega) _ p cap n m
    ⟨hok, hide_bytes h2 h6, h3⟩).monoR fun st h ↦ h.imp_left fun ⟨h8, h9, σ', q, e, h10⟩ ↦ ⟨h8, h9, ?_⟩
  obtain ⟨σ', e⟩ := e.unhide h4 ho hid
  exact ⟨σ', q, e, h10⟩

/-- **`format_inner` stays off `N`** at the spawn loop's template, with its callees. -/
theorem name_format_off (hp : X64.Fmt.FmtPlaced) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0)
    (hmc : MemcpySpec S0) (hS : S0 + 400 ≤ S) (hS' : 416 ≤ S) (σ : RtState) (i : Nat) (a : BitVec 64) :
    SpecOrStopR (Off N) (Kraken.label! fmtInnerLabel)
      (fun m ↦ NameFormatPre rt S σ i a m ∧ Hidden N H σ [] m ∧ OffStack N S m ∧ OffN N (reg m .rdi) 24 ∧
        ∀ r ∈ (reg m .rsi, 12) :: (reg m .rdx, 16) :: (a, 8) :: fmtConstRegions, OffN N r.1 r.2)
      (fun m m' ↦ ∃ σ' p c n, (Eff rt S σ σ' (InRange (reg m .rdi) 24) [] [(p, c)] m m' ∧ Hidden N H σ' [(p, c)] m' ∧
        ∀ p, N p → m'.dmem.get? p = m.dmem.get? p) ∧ 0 < c ∧ c < 2 ^ 63 ∧ VecAt m'.dmem (reg m .rdi) p c n) := by
  rintro m ⟨⟨h1, h2, h3, e1, e2, e3, hr⟩, h4, h5, h6, h7⟩
  obtain ⟨R, ho, hid, hok⟩ := h4.pre h5 h1
  have hf : FormatInnerSpecR (Off N) (hideRt rt N H m.dmem) S :=
    X64.Fmt.formatInner_specR hp (malloc_hide ho hmal) (realloc_hide ho hre) hmc hS hS'
  refine (name_format_specR hf (Nat.le_refl _) _ i a m ⟨hok, ⟨hide_bytes h2.1 h6, h2.2⟩, h3, e1, e2, e3,
    fun r hm ↦ ⟨hide_bytes (hr r hm).1 (h7 r hm), (hr r hm).2⟩⟩).monoR fun st h ↦
      h.imp_left fun ⟨h8, h9, σ', p, c, n, e, h10⟩ ↦ ⟨h8, h9, ?_⟩
  obtain ⟨σ', e⟩ := e.unhide h4 ho hid
  exact ⟨σ', p, c, n, e, h10⟩

#guard_axioms hooks_drop_off
#guard_axioms thread_new_off
#guard_axioms name_format_off

end

end

end ProverAsm.Runtime.Spawn
