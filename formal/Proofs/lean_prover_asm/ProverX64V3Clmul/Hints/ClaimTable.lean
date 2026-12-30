module

public import ProverX64V3Clmul.Hints.OnceTable
public import ProverX64V3Clmul.Runtime.Ghost.OnceStart

/-!
# `TABLE` in a claim's memory (x86-64)

`ClaimTable`: where a claim's bytes, the blocks `F` that all claims share and `TABLE` are, in the memory `d` of the claim's entry. From it:

- `ClaimTable.cell`, `.base`, `.shared_const`: the premises of the claim's run `onceCfg tableCell`;
- `ClaimTable.ok`, `.run`: the run may be taken by a function's proof, and has the moves at `TABLE`'s word;
- `ClaimTable.start`: the ghost run's first state, with `TABLE` not yet built (`DlogTableAt … none`), whatever the machine's memory holds there.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- **`TABLE` and the shared blocks `F` against a claim's bytes** and the job's bytes `Z` (`OnceCell.Z`: the pages), in the memory `d` of its entry (see the module's docstring). -/
structure ClaimTable [Kraken.Labels] (F : List Region) (S : Nat) (R W Z : BitVec 64 → Prop) (m : MachineData) (d : DataMem) : Prop where
  /-- The claim's own bytes are off `TABLE`. -/
  off : ∀ q, R q ∨ W q ∨ scratchRet m S q → ¬ InRange (addrOf tableLabel) tableBytes q
  got : GotApart (addrOf tableLabel) tableBytes
  noWrap : NoWrap (addrOf tableLabel) tableBytes
  map : Mapped d (addrOf tableLabel) tableBytes
  mine : ∀ q, R q ∨ W q ∨ scratchRet m S q → (d.get? q).isSome
  gotMap : ∀ l ∈ runtimeSyms, Mapped d (gotAddr l) 8
  hole : HoleUnmapped d
  /-- The claim reads the constants itself. -/
  consts : ∀ q, ConstByte q → R q
  /-- The claim's reads are none of the shared blocks'. -/
  shared : ∀ q, InWords F q → ¬ R q
  other : ∀ q, Z q → (d.get? q).isSome

end

public section

private theorem at_off (a q : BitVec 64) : a + BitVec.ofNat 64 (q - a).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

private theorem byte_of {d : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped d a n) (hq : InRange a n q) : (d.get? q).isSome := by
  have := h _ hq
  rwa [at_off] at this

private theorem not_got [Kraken.Labels] {a q : BitVec 64} {n : Nat} (h : GotApart a n) {l : Label} (hl : l ∈ runtimeSyms) (hq : InRange (gotAddr l) 8 q) : ¬ InRange a n q := fun ha ↦
  h l hl _ hq (by rwa [at_off])

namespace ClaimTable

section
variable [Kraken.Labels] {F : List Region} {S : Nat} {R W Z : BitVec 64 → Prop} {m : MachineData} {d : DataMem}

/-- Each byte that the claim's ghost memory shares with the machine's is mapped. -/
theorem base (h : ClaimTable F S R W Z m d) {q : BitVec 64} (hq : GBase S R W (tableCellZ Z).B m q) : (d.get? q).isSome := by
  rcases hq with (hq | hq | hq | ⟨l, hl, -, hq⟩ | ⟨_, hb, -⟩) | ⟨l, hl, hq⟩ | hq
  · exact h.mine q (.inl hq)
  · exact h.mine q (.inr (.inl hq))
  · exact h.mine q (.inr (.inr hq))
  · exact byte_of (h.gotMap l hl) hq
  · cases hb
  · exact byte_of (h.gotMap l hl) hq
  · exact hq.elim (fun hq ↦ byte_of h.map (tableCell_all.mp hq)) (h.other q)

/-- These bytes are not in the hole. -/
theorem not_hole (h : ClaimTable F S R W Z m d) (q : BitVec 64) (hq : GBase S R W (tableCellZ Z).B m q) : ¬ InHole q := fun hh ↦ by
  have h1 := h.base hq
  rw [Option.isNone_iff_eq_none.mp (h.hole q hh)] at h1
  cases h1

/-- **The cell's side conditions.** -/
theorem cell (h : ClaimTable F S R W Z m d) : (tableCellZ Z).Ok S R W m := by
  refine tableCell_ok (fun q hq ↦ ?_) fun q hq ↦ h.not_hole q (.inr (.inr (.inl (tableCell_all.mpr hq))))
  rcases hq with hq | hq | hq | ⟨l, hl, -, hq⟩ | ⟨_, hb, -⟩
  · exact h.off q (.inl hq)
  · exact h.off q (.inr (.inl hq))
  · exact h.off q (.inr (.inr hq))
  · exact not_got h.got hl hq
  · cases hb

theorem shared_const (h : ClaimTable F S R W Z m d) (q : BitVec 64) (hq : ConstByte q) : ¬ InWords F q := fun hF ↦ h.shared q hF (h.consts q hq)

end

variable [Host] {F : List Region} {rt : Runtime} {S0 S : Nat} {tb : BitVec 64} {R W Z : BitVec 64 → Prop} {m : MachineData} {d : DataMem}

theorem ok (h : ClaimTable F S0 R W Z m d) : (onceCfg (tableCellZ Z) F rt S0 tb R W m).Ok := once_ok h.cell h.not_hole

/-- **The moves at `TABLE`'s `Once` word in the claim's run.** -/
theorem run (h : ClaimTable F S0 R W Z m d) (hS : rt.budget ≤ S) : TableRun (onceCfg (tableCellZ Z) F rt S0 tb R W m) (cellView Z) S :=
  table_once h.cell h.not_hole h.shared_const hS

/-- **The claim's run with its stop set `P` named**: any set that contains the failed allocations. -/
theorem okAt (h : ClaimTable F S0 R W Z m d) {P : MachineState → Prop} (hP : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → P st) :
    ({ onceCfg (tableCellZ Z) F rt S0 tb R W m with Stp := P } : RunCfg).Ok := h.ok.stopAt fun st h1 h2 ↦ hP st ⟨h1, h2⟩

/-- The moves at `TABLE`'s `Once` word do not depend on the stop set. -/
theorem runAt (h : ClaimTable F S0 R W Z m d) (hS : rt.budget ≤ S) (P : MachineState → Prop) :
    TableRun ({ onceCfg (tableCellZ Z) F rt S0 tb R W m with Stp := P } : RunCfg) (cellView Z) S :=
  have r := h.run (tb := tb) hS
  ⟨r.new_sub, r.unseen_keep, r.seen_keep, r.rd, r.load, fun hcl _ _ H hstk ↦
    (r.call hcl ⟨H.rt, H.df, H.align, H.tab, H.rdi, H.rsi, H.rdx, H.data, H.slot, H.top, H.frame, H.frameGot, H.consts, H.constsOff, H.tabOff, H.vt, H.vtOff, H.off, H.rd⟩
      hstk).monoR fun _ h ↦ h.imp_left fun ⟨a, b, σ', x, O⟩ ↦ ⟨a, b, σ', x, ⟨O.df, O.rt, O.slot, O.tab, O.fresh, O.swap, O.handed, O.hole⟩⟩⟩

/-- **The ghost run's first state** of the claim from its entry `st` (`once_start`): the shared blocks live, `TABLE` not yet built. -/
theorem start (rt : Runtime) {st : MachineState} (h : ClaimTable F S0 R W Z m st.data.dmem)
    (hgot : ∀ l ∈ runtimeSyms, WordAt st.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8)
    (hgp : runtimeSyms.Pairwise fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8)
    (hF : ∀ b ∈ F, Mapped st.data.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧ b.2 < 2 ^ 63 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64)
    (hFp : F.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) (hFo : ∀ q, InWords F q → ¬ GBase S0 R W (tableCellZ Z).B m q) (hFg : ∀ b ∈ F, GotApart b.1 b.2) :
    ∃ (g : DataMem) (σ : RtState), OSim (tableCellZ Z) F S0 tb R W m .closed ⟨{ st.data with dmem := g }, st.pc⟩ st [] ∧
      RtAt (ghostRt rt S0 tb R W (tableCellZ Z).B m) σ g ∧ σ.live = F ∧ DlogTableAt σ g none ∧
      ∀ q, AllocRd S0 R W m [] q ∨ AnyGot q ∨ InWords F q → g.get? q = st.data.dmem.get? q := by
  have off : ∀ q, InWords F q → ¬ InHole q := fun q ⟨b, hb, hin⟩ hh ↦ by
    have h1 := byte_of (hF b hb).1 hin
    rw [Option.isNone_iff_eq_none.mp (h.hole q hh)] at h1
    cases h1
  obtain ⟨g, σ, h1, h2, h3, h4, h5, h6⟩ := once_start (tb := tb) rt h.cell (fun q hq ↦ h.base hq) h.not_hole hgot hgp
    (fun q ⟨l, hl, hq⟩ hA ↦ not_got h.got hl hq (tableCell_all.mp hA)) hF hFp
    (fun q hq ↦ ⟨off q hq, hFo q hq⟩) hFg
  have hi : GInv S0 tb R W (tableCellZ Z).B m σ g := h2.1
  refine ⟨g, σ, h1, h2, h3, ⟨fun i hi' ↦ h5 _ (tableCell_all.mpr (inRange_lt' hi' (by decide))), h.noWrap, fun q ⟨r, hr, hq⟩ ho ↦ ?_, h.got, h4⟩, h6⟩
  cases List.mem_singleton.1 hr
  exact ((hi.own q).mp ho).1 (.inr (.inr (.inl (tableCell_all.mpr hq))))

end ClaimTable

end

#guard_axioms ClaimTable.run
#guard_axioms ClaimTable.start

end ProverX64V3Clmul.Hints
