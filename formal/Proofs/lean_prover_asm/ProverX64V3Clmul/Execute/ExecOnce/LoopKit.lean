module

public import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Contract
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.State
public import ProverX64V3Clmul.Execute.SegRun.Frame
public import ProverX64V3Clmul.Pool.Fixups.FixValues
public import ProverX64V3Clmul.Pool.Fixups.Probe
public import ProverX64V3Clmul.Pool.Fixups.ProbeValues
public import ProverX64V3Clmul.Shim.Spec
public import ProverAsm.Runtime.DispatchRt

/-!
# What the loop over the parts takes of its callees and of the helpers (x86-64)

- `GrowOneSpecForAlloc`: `GrowOneSpecFor` whose only stops are failed allocations (`AllocAbort`), below `Layout::array`'s bound;
- `Fr.callEff_free`: a call that may unmap the block it is given; `Fr.RtNow.take`: the runtime takes blocks of the
  function back; `liveSwap_erase`: `free`'s live blocks;
- `byteV_grpL`, `byteV_onesL`: the bytes of a hashbrown group and of `EMPTY`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob

@[expose] public section

/-- `RawVec<leaf::Block>` (`lean_vm_core`)'s `grow_one`, which `streams` calls: the linker's one copy for elements of 40
bytes. -/
def blockGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf5BlockE8grow_oneBQ_"

/-- `RawVec<usize>` (`verifier`)'s `grow_one`, which `pops` calls. -/
def usizeGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecjE8grow_oneCs2L9M1WNSt1a_8verifier"

/-- `RawVec`'s smallest nonzero capacity for elements of `size` bytes (`MIN_NON_ZERO_CAP`). -/
def minCap (size : Nat) : Nat := if size = 1 then 8 else if size ≤ 1024 then 4 else 1

/-- `grow_one`'s precondition with `Layout::array`'s bound: the new capacity's bytes plus the alignment at most
`2 ^ 63`. -/
def GrowOnePreForAlloc [Kraken.Labels] (size align : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr)
    (m : MachineData) : Prop :=
  GrowOnePreFor size rt S σ h m ∧ max (2 * h.cap.toNat) (minCap size) * size + align ≤ 2 ^ 63

/-- **`grow_one`'s contract whose only stops are failed allocations** (`AllocAbort`): below its bound no capacity overflows. -/
def GrowOneSpecForAlloc [Host] (sym : Label) (size align : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, ProverX64V3Clmul.Runtime.SpecOrAbort (Kraken.label! sym) (GrowOnePreForAlloc size align rt S σ h)
    (GrowOnePostFor size align rt S σ h)

/-- The sixteen `EMPTY` bytes. -/
def onesL : List Sym := Sym.mkLanes 2 fun _ ↦ .lit 18446744073709551615

/-- The group of 16 control bytes in region `r`. -/
def grpL (r : Nat) : List Sym := [.load r 0 8, .load r 8 8]

end

public section

section
open NativeRustcX64.Sym
open ProverX64V3Clmul.Pool.Fixups (byteV)
variable [Kraken.Labels] {env : Env}

theorem byteV_onesL {q : Nat} (hq : q < 16) : byteV env onesL q = 0xFF := by
  have h8 : q / 8 < 2 := by omega
  have hl : vlaneAt onesL (q / 8) = .lit 18446744073709551615 := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [vlaneAt, onesL, mkLanes, h]
  simp only [byteV, hl, Sym.eval, BitVec.toNat_ofNat]
  have hq8 : q % 8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases (q % 8) <;> decide

theorem byteV_grpL (r : Nat) {q : Nat} (hq : q < 16) :
    byteV env (grpL r) q = ((env.mem0.get? (env.base r + BitVec.ofNat 64 q)).getD 0).toNat := by
  have hl : vlaneAt (grpL r) (q / 8) = .load r (8 * (q / 8)) 8 := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [h, vlaneAt, grpL]
  have hb := byteOf_load (env := env) (r := r) (off := 8 * (q / 8)) (n := 8) (t := q % 8)
    (Nat.mod_lt _ (by decide)) le_rfl
  rw [show 8 * (q / 8) + q % 8 = q by omega] at hb
  simp only [byteV, hl, Sym.eval]
  rw [← hb, byteOf, UInt8.toNat_ofNat']

end

theorem not_mem_erase_of_pairwise {α : Type} [BEq α] [LawfulBEq α] {R : α → α → Prop} {a : α} :
    ∀ {l : List α}, l.Pairwise R → ¬R a a → a ∉ l.erase a
  | [], _, _, h => by cases h
  | x :: t, hp, hr, h => by
    rw [List.pairwise_cons] at hp
    by_cases hx : x = a
    · subst hx
      rw [List.erase_cons_head] at h
      exact hr (hp.1 x h)
    · rw [List.erase_cons_tail (by simpa using hx), List.mem_cons] at h
      rcases h with h | h
      · exact hx h.symm
      · exact not_mem_erase_of_pairwise hp.2 hr h

/-- `free`'s live blocks: the block erased, once. -/
theorem liveSwap_erase {σ' σ'' : RtState} {p : BitVec 64} {n : Nat} (hn : 0 < n)
    (hd : ProverAsm.Runtime.LiveDisjoint σ') (h : σ''.live = σ'.live.erase (p, n)) :
    LiveSwap σ' σ'' [(p, n)] [] := fun b ↦ by
  rw [h]
  simp only [List.mem_singleton, List.not_mem_nil, or_false]
  constructor
  · intro hb
    refine ⟨List.mem_of_mem_erase hb, fun he ↦ ?_⟩
    subst he
    exact not_mem_erase_of_pairwise hd (by unfold Apart; omega) hb
  · rintro ⟨hb, hne⟩
    exact (List.mem_erase_of_ne hne).mpr hb

end

end ProverX64V3Clmul.Execute.ExecOnce

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

variable [Kraken.Labels] {f : Fr}

public section

/-- **A call into the runtime from the frame's base that may unmap what it is given** (`free`): `Fr.callEff_rt`. -/
theorem Fr.callEff_free (he : f.Ok) {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)} {d1 d2 : MachineData}
    (hrt : f.RtNow σ' bl d1) (hd : rspOf d1 = f.base) (hk0 : f.Keeps d1) {G Rel : BitVec 64 → Prop}
    (hG : ∀ a, G a → f.Heapish a) (hRel : ∀ a, Rel a → G a) (hpost : RtPostRel f.rt f.S σ' σ'' G Rel d1 d2) {E : Env}
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, ¬σ'.own (b + BitVec.ofNat 64 i) ∧ ¬scratch d1 f.S (b + BitVec.ofNat 64 i) ∧
        ¬G (b + BitVec.ofNat 64 i)) :
    CallEff E f.Out f.m0 B g' p clim (f.rtFoot σ' d1 G) d1 d2 f.rel where
  frame := hpost.2.2.2.1.mono fun a h => .inr (.inl h)
  rc a h := by
    rcases h with h | h | h | h
    · exact (hrt.own a h).elim (fun h => .inl (.inl h)) .inr
    · exact .inl (he.scratch_out hd h)
    · exact (hG a h).elim (fun h => .inl (.inl h)) .inr
    · exact (Fr.Keeps.heapish hk0 h).elim (fun h => .inl (.inl h)) .inr
  apart r b n hr i hi h := by
    rcases h with h | h | h | h
    · exact (happ r b n hr i hi).1 h
    · exact (happ r b n hr i hi).2.1 h
    · exact (happ r b n hr i hi).2.2 h
    · have := hmapped r b n hr i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  kept := hpost.1.2.map_rt
    (f := fun R a => f.rtFoot σ' d1 G a ∧ (R a ∨ Unm f.m0 a))
    fun a h => h.elim (fun h => ⟨.inl h, hrt.own a h⟩) fun h => ⟨.inr (.inr (.inl (hRel a h))), hG a (hRel a h)⟩
  saved := hpost.1.1

/-- **The runtime takes the blocks `bo` back** (`free`): the function keeps `bl`. -/
theorem Fr.RtNow.take (he : f.Ok) {σ' σ'' : RtState} {bo bl : List Region} {d1 d2 : MachineData}
    (hrt : f.RtNow σ' (bo ++ bl) d1) (hk : f.Keeps d1) {S : Nat}
    {G Rel : BitVec 64 → Prop} (hpost : RtPostRel f.rt S σ' σ'' G Rel d1 d2)
    (hG : ∀ q, G q → InRegions bo q) (hsw : LiveSwap σ' σ'' bo [])
    (hpos : ∀ b ∈ bo, 0 < b.2) (hnot : ∀ b ∈ bl, b ∉ bo) (hh : HoleKept d1 d2) :
    f.RtNow σ'' bl d2 := by
  -- a block of `bo` is not one of the caller's
  have hσ : ∀ b ∈ bo, b ∉ f.σ.live := fun b hb hl ↦ by
    have hh := Fr.heapish_handed (hrt.handed b (List.mem_append_left _ hb)) 0 (hpos b hb)
    rcases hh with hh | hh
    · exact he.2.2.1.1 b hl 0 (hpos b hb) hh
    · have := (he.2.2.1.2.2 b hl).1 0 (hpos b hb)
      rw [Option.isNone_iff_eq_none.mp hh] at this
      cases this
  have hlive : ∀ b, b ∈ σ''.live ↔ b ∈ bl ∨ b ∈ f.σ.live := fun b ↦ by
    rw [hsw b, hrt.live b, List.mem_append]
    simp only [List.not_mem_nil, or_false]
    constructor
    · rintro ⟨(h | h) | h, hn⟩
      · exact absurd h hn
      · exact .inl h
      · exact .inr h
    · rintro (h | h)
      · exact ⟨.inl (.inr h), hnot b h⟩
      · exact ⟨.inr h, fun hb ↦ hσ b hb h⟩
  refine ⟨hpost.rtAt, fun q hq ↦ ?_, hlive, fun b hb ↦ ?_, hrt.hole.trans hh, hrt.threads.trans hpost.threads⟩
  · rcases hpost.2.2.2.2.1 q hq with h | h | h
    · exact hrt.own q h
    · exact Fr.Keeps.heapish hk h
    · obtain ⟨b, hb, hin⟩ := hG q h
      obtain ⟨i, hi, rfl⟩ := inRange_addr hin
      exact Fr.heapish_handed (hrt.handed b (List.mem_append_left _ hb)) i hi
  · obtain ⟨h1, h2, h3⟩ := hrt.handed b (List.mem_append_right _ hb)
    have hbl := (hlive b).mpr (.inl hb)
    refine ⟨(hpost.2.2.1.2.2 b hbl).1, h2, fun i hi ↦ ⟨(h3 i hi).1, ?_, (h3 i hi).2.2⟩⟩
    exact hpost.2.2.1.1 b hbl i hi

end

end ProverX64V3Clmul.Execute.SegRun
