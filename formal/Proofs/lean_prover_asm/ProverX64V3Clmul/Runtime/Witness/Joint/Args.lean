module

public import ProverAsm.Witness.OodTwo

/-!
# The clauses on a call's regions, with two threads

A call at `StackAt` has arguments `rs` whose bytes are `Calm` (none that a dispatch, a worker or the runtime uses),
`IN_TASK`'s byte, and read-only objects `ts` of the image (`Still`). `ArgRegs.regions`, `args_shared`,
`args_panic`, `args_scratch` and `args_rodata` are the clauses of the contracts on these regions.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt rgN rgN')
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent zs)
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood.Entry (oodRo)

@[expose] public section

/-- A byte that a dispatch, a worker and the runtime do not use, in the heap or in `Area`. -/
def Calm (q : BitVec 64) : Prop :=
  ¬ Busy q ∧ ¬ sT.own q ∧ 0x10000000 ≤ q.toNat ∧ q.toNat < 0x28000000

/-- A region of the image that the program only reads: in the windows, and no byte of it is one that a dispatch or a worker
uses. -/
def Still (r : BitVec 64 × Nat) : Prop :=
  0x1000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x5000000 ∧
    ∀ q, InRange r.1 r.2 q → (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∧ ¬ Busy q

/-- **A call's arguments**: calm bytes, off the stack from `lo` to the return address at `R`, pairwise apart. -/
structure ArgRegs (rs : List (BitVec 64 × Nat)) (lo R : Nat) : Prop where
  calm : ∀ r ∈ rs, ∀ q, InRange r.1 r.2 q → Calm q
  place : ∀ r ∈ rs, 0x10000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000 ∧ (r.1.toNat + r.2 ≤ lo ∨ R + 8 ≤ r.1.toNat)
  apart : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2

end

public section

variable [Kraken.Labels] {G C : Label → Nat} {es : List Ent} {rs ts L : List (BitVec 64 × Nat)} {m : MachineData}
  {S lo R : Nat}

/-- `ood_sample`'s read-only objects are of this kind. -/
theorem still_ood (hF : HostFacts G C) : ∀ r ∈ oodRo, Still r := fun _ h =>
  ⟨(ro_place hF h).1, (ro_place hF h).2, fun _ hq => ro_quiet hF h hq⟩

theorem calm_area (hF : HostFacts G C) {q : BitVec 64} (h : Area q) : Calm q :=
  ⟨free_busy hF (.inl h), free_own hF (.inl h), Nat.le_trans (by decide) h.1, h.2⟩

/-- The block of 64 bytes that is live in `sT` is calm. -/
theorem calm_block (hF : HostFacts G C) {q : BitVec 64} (h : InRange qT 64 q) : Calm q := by
  have hq := rgN (A := 0x100004D0) (n := 64) h (by decide)
  refine ⟨?_, fun ho => (own_at ho).2.2.2.2.2 hq, by omega, by omega⟩
  rintro ((hb | hb | hb | hb) | hb | ⟨s, -, hw⟩)
  · omega
  · omega
  · omega
  · omega
  · omega
  · have := (win_low hF hw).2
    omega

/-- Arguments in `Area` or in that block. -/
theorem arg_regs (hF : HostFacts G C) (h : ∀ r ∈ rs, (0x20000000 ≤ r.1.toNat ∨ r = (qT, 64)) ∧ r.1.toNat + r.2 ≤ 0x28000000 ∧
    (r.1.toNat + r.2 ≤ lo ∨ R + 8 ≤ r.1.toNat)) (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) : ArgRegs rs lo R where
  calm r hr q hq := by
    obtain ⟨h1 | rfl, h2, -⟩ := h r hr
    · have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      exact calm_area hF ⟨by omega, by omega⟩
    · exact calm_block hF hq
  place r hr := by
    obtain ⟨h1 | rfl, h2, h3⟩ := h r hr
    · exact ⟨by omega, h2, h3⟩
    · exact ⟨by decide, h2, h3⟩
  apart := hp

/-- **`RegionsRo`** for the arguments and `IN_TASK`'s byte, with the read-only regions `ts`. -/
theorem ArgRegs.regions (hF : HostFacts G C) (hT : ThreadFacts C) (hr : ArgRegs rs lo R) (hts : ∀ t ∈ ts, Still t)
    (hs : StackAt m S lo R) : RegionsRo sT m S (rs ++ [(itT, 1)]) ts := by
  have hi := it_at hT
  have h1 := hs.top
  have h2 := hs.low
  have h3 := hs.room
  have ho : ∀ {q : BitVec 64}, sT.own q → 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 := fun h => (own_at h).1
  refine ⟨⟨fun r h => ?_, List.pairwise_append.mpr ⟨hr.apart, List.pairwise_singleton _ _, fun r h r' h' => ?_⟩⟩,
    fun t ht => ?_, fun t ht r h => ?_⟩
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨p1, p2, p3⟩ := hr.place r h
      exact ⟨hs.off (by unfold NoWrap; omega) p3, fun _ hi => (hr.calm r h _ (ProverAsm.Runtime.inRange_add hi)).2.1,
        got_free hF fun q hq => Nat.le_trans (by decide) (hr.calm r h q hq).2.2.1⟩
    obtain rfl := List.mem_singleton.mp h
    refine ⟨hs.off (by unfold NoWrap; dsimp only; omega) (.inr (by dsimp only; omega)), fun i h ho' => ?_,
      got_free hF fun q hq => ?_⟩
    · have e := byte_one (ProverAsm.Runtime.inRange_add (a := itT) h)
      have := ho ho'
      unfold off at this
      rw [e] at this
      omega
    · obtain rfl : q = itT := byte_one hq
      omega
  · obtain rfl := List.mem_singleton.mp h'
    have := (hr.place r h).2.1
    exact .inl (show r.1.toNat + r.2 ≤ itT.toNat by omega)
  · have hp := (hts t ht).2.1
    refine ⟨hs.low_off hp, fun i h ho' => ?_, got_free hF fun q hq => ?_⟩
    · have := ((hts t ht).2.2 _ (ProverAsm.Runtime.inRange_add h)).1
      have := ho ho'
      unfold off at this
      omega
    · have := ((hts t ht).2.2 _ hq).1
      omega
  · have hp := (hts t ht).2.1
    refine .inl (Nat.le_trans hp ?_)
    rcases List.mem_append.mp h with h | h
    · have := (hr.place r h).1
      omega
    · obtain rfl := List.mem_singleton.mp h
      show 0x5000000 ≤ itT.toNat
      omega

/-- **`ScratchPre`** for calm regions, `IN_TASK`'s byte and read-only ones. -/
theorem args_scratch (hT : ThreadFacts C) (hts : ∀ t ∈ ts, Still t)
    (hL : ∀ r ∈ L, (∀ q, InRange r.1 r.2 q → Calm q) ∨ r = (itT, 1) ∨ r ∈ ts) : ScratchPre 2 (scW C) L :=
  fun q hq ⟨r, h, hin⟩ => by
  rcases hL r h with h | rfl | h
  · exact (h q hin).1 (scratch_busy hT hq)
  · obtain rfl : q = itT := byte_one hin
    exact it_scratch hT hq
  · exact ((hts r h).2.2 q hin).2 (scratch_busy hT hq)

variable [End]

/-- **`SharedApart`** for them. -/
theorem args_shared (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) (hm : m.dmem = dT G C es)
    (hL : ∀ r ∈ L, (∀ q, InRange r.1 r.2 q → Calm q) ∨ r = (itT, 1) ∨ r ∈ ts) (hts : ∀ t ∈ ts, Still t)
    (hs : StackAt m S lo R) : SharedApart sT S pE wE 2 cellW (scW C) L m ts := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := FreeRegs.shared (rs := []) hF hT hD hm (fun _ h => absurd h List.not_mem_nil) hs
  refine ⟨s1, s2, s3, fun q hq => ?_, fun h2 q hq => ?_, s6⟩
  · obtain ⟨h1, h2, h3, h4⟩ := s4 q hq
    rw [hm] at hq
    have hb := busy_at hF hT hD hq
    refine ⟨h1, h2, h3, fun ⟨r, h, hin⟩ => ?_⟩
    rcases List.mem_append.mp h with h | h
    · exact h4 ⟨r, List.mem_append_left _ h, hin⟩
    rcases hL r h with h | rfl | h
    · exact (h q hin).1 hb
    · obtain rfl : q = itT := byte_one hin
      exact it_used hF hT hD hq
    · exact ((hts r h).2.2 q hin).2 hb
  · obtain ⟨h1, h2, h3, h4, -⟩ := s5 h2 q hq
    obtain ⟨r0, hr0, hin0⟩ := ro_fixed hq
    have hlt := (fixed_off hF hr0 hin0).1
    refine ⟨h1, h2, h3, h4, fun r h hin => ?_⟩
    rcases hL r h with h | rfl | h
    · have := (h q hin).2.2.1
      omega
    · obtain rfl : q = itT := byte_one hin
      have := it_at hT
      omega
    · exact h

/-- **`PanicFree`** for them, with the scratches. -/
theorem args_panic (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) (hm : m.dmem = dT G C es)
    (hL : ∀ r ∈ L, (∀ q, InRange r.1 r.2 q → Calm q) ∨ r = (itT, 1) ∨ r ∈ ts) (hts : ∀ t ∈ ts, Still t)
    (hs : StackAt m S lo R) : PanicFree S (L ++ (scW C).regions 2) m := by
  refine ⟨(FreeRegs.panic (rs := []) hF hT (fun _ h => absurd h List.not_mem_nil) hs).1, fun q hq ⟨r, h, hin⟩ => ?_⟩
  obtain ⟨r0, hr0, hq⟩ := hq
  obtain rfl := List.mem_singleton.mp hr0
  refine ((args_shared hF hT hD hm hL hts hs).2.2.2.1 q (.inl (.inr (.inr (.inr (.inr hq)))))).2.2.2 ⟨r, ?_, hin⟩
  exact List.mem_append.mpr (List.mem_append.mp h).symm

/-- **`RodataSafe`** for read-only regions and the panic counter. -/
theorem args_rodata (hF : HostFacts G C) (hD : Data es) (hm : m.dmem = dT G C es) (hts : ∀ t ∈ ts, Still t)
    (hL : ∀ r ∈ L, r ∈ ts ∨ r = (TranscriptTier.panicCountAddr, 8)) : RodataSafe sT pE wE 2 m.dmem L := by
  rw [hm]
  refine rodata_safe hD fun r hr q hq => ?_
  rcases hL r hr with hr | rfl
  · have := ((hts r hr).2.2 q hq).1
    omega
  · have := panic_at hF hq
    omega

/-- `IN_TASK`'s `tls_index`, and its byte, which is `0`. -/
theorem index_args (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) :
    (Mapped (dT G C es) (addrOf inTaskTlsIndexLabel) 16 ∧ WordAt (dT G C es) (addrOf inTaskTlsIndexLabel + 8#64) 8 0) ∧
      WordAt (dT G C es) itT 1 0 := by
  have h := index_at hF hD oodIndex_mem.1
  refine ⟨⟨h.1, h.2.2⟩, ProverAsm.Witness.TranscriptTier.wordAt1 (b := 0) fun i hi => ?_⟩
  obtain rfl : i = 0 := by
    have : i < 1 := hi
    omega
  exact (congrArg _ (BitVec.add_zero itT)).trans (it_clear hF hT hD)

end

end ProverAsm.Witness.TwoState
