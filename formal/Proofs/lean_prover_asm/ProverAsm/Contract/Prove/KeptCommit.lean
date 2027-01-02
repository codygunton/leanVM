module

public import ProverAsm.Contract.Prove.LeftCommit
import ProverAsm.Heavy

/-!
# A byte of the caller's over the commitment (2656 to 3748, x86-64)

**`Untouched`** says at a state that no stage from there on writes the byte `q`: it is data memory, none of the runtime's, of the pool's, of its threads' and of a scratch, not on the stack and not in the frame, and in none of the blocks that the next stage hands back.
It may be in a live block. **`untouched_commit`**: over the trace's drop, the commitment and `ood_sample` such a byte keeps its value.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Commit.X64.Ood.Entry (Lent Quieted OodStop OodEntry proofHdr_eq)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

section
variable [Kraken.Labels] {rt : Runtime} {S T : Nat} {σ σ' σ3 : RtState} {pool wp cell : BitVec 64} {sc : Scratches}
  {lines : Nat → BitVec 64 × Nat} {freed bs : List (BitVec 64 × Nat)} {m m' m3 : MachineData} {q : BitVec 64}

/-- **No stage from the state `m` on writes the byte `q`**, where the next stage hands the blocks `freed` back. -/
public structure Untouched (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (freed : List (BitVec 64 × Nat)) (m : MachineData) (q : BitVec 64) : Prop where
  some : (m.dmem.get? q).isSome
  own : ¬ σ.own q
  pool : PoolOff σ T pool wp sc m.dmem q
  code : ¬ CodeByte S m q
  freed : ¬ InRegions freed q

/-- A byte that the runtime, a scratch's line or a block that is handed back has is none of these. -/
private theorem Untouched.not_rt (h : Untouched S σ T pool wp sc freed m q) : ¬ (RtMem σ T sc.lines m.dmem q ∨ InRegions freed q) := by
  rintro ((hx | hx | ⟨i, hi, hx⟩) | hx)
  · exact h.own hx
  · exact isNone_not_some hx h.some
  · exact h.pool.2.2 (line_regions hi hx)
  · exact h.freed hx

/-- **Over a stage that dispatches.** -/
private theorem Untouched.dispatch (h : Untouched S σ T pool wp sc freed m q) (hD : DispatchRt rt σ σ' pool wp cell T sc freed lines m m')
    (hs : SameOutside m.dmem m'.dmem fun q => DispatchMem S σ pool wp T sc m q ∨ InRegions freed q ∨ CodeByte S m q) (hr : rspOf m' = rspOf m) :
    m'.dmem.get? q = m.dmem.get? q ∧ ∀ next, ¬ InRegions next q → Untouched S σ' T pool wp { sc with lines := lines } next m' q := by
  have hthr := hD.2.2.2.2.2.2.2
  have hsame : m'.dmem.get? q = m.dmem.get? q := hs q fun hq => by
    rcases hq with (hq | hq | hq | (hq | hq) | ⟨i, hi, hq | hq⟩ | hq | hq) | hq | hq
    · exact h.code (.inl (Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _)))
    · exact h.own hq
    · exact isNone_not_some hq h.some
    · exact h.pool.1 hq
    · exact h.pool.2.1 hq
    · exact h.pool.2.2 (cell_regions hi hq)
    · exact h.pool.2.2 (line_regions hi hq)
    · exact h.own hq
    · exact isNone_not_some hq h.some
    · exact h.freed hq
    · exact h.code hq
  refine ⟨hsame, fun next hn => ⟨hsame ▸ h.some, fun hq => ?_, ⟨fun hx => ?_, fun ⟨hT, hx⟩ => h.pool.2.1 ⟨hT, lateMem_threads hthr hx⟩, fun ⟨r, hr, hx⟩ => ?_⟩, ?_, hn⟩⟩
  · rcases hD.2.2.2.2.2.2.1 q hq with hx | hx | ⟨b, hb, hx⟩
    · exact h.own hx
    · exact isNone_not_some hx h.some
    · rcases List.mem_append.mp hb with hb | hb
      · exact h.freed ⟨b, hb, hx⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        exact h.pool.2.2 (line_regions (List.mem_range.mp hi) hx)
  · rcases hD.2.2.2.1 q hx with hx | ⟨i, h0, hi, hx⟩
    · exact h.pool.1 hx
    · exact h.pool.2.1 ⟨by omega, .inl (.inl ⟨i, h0, hi, .inl hx⟩)⟩
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.pool.2.2 (cell_regions hi hx)
    · obtain rfl := List.mem_singleton.mp hr
      exact h.not_rt (hD.2.2.2.2.1 i hi q hx)
  · rw [codeByte_rsp hr]
    exact h.code

variable {msg : List K} {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {p0 : BitVec 64}

/-- **From 2656 to 3748.** `m` is the state at 2656, `m3` at 3267 and `m'` at 3748; `bs` are the blocks of the trace, which the code hands back. -/
public theorem untouched_commit (h : Untouched S σ T pool wp sc bs m q)
    (hst : ProverAsm.Commit.X64.Ood.Entry.Still S σ m bs σ3 m3) (hpv : ∀ q, InRegions (pv.block 1) q → Lent σ m bs q) (hr : rspOf m3 = rspOf m)
    {rs ro : List (BitVec 64 × Nat)} (hP : PoolReady σ T pool wp cell sc m.dmem) (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro) (hb : ProverAsm.Commit.X64.Ood.Entry.LendOff σ S T pool wp cell sc msg bs m)
    (ho : OodEntry S σ3 T pool wp cell sc msg sponge proof pv p0 m3) (hq : OodStop rt S σ3 T pool wp cell sc msg sponge proof m3 m') :
    m'.dmem.get? q = m.dmem.get? q := by
  have hQ : Quieted S σ m bs q := ⟨⟨h.some, h.own⟩, h.freed, fun hx => h.code (.inl hx), fun hx => h.code (.inr hx)⟩
  have e3 := hst.get q hQ
  have hlent : ¬ Lent σ m bs q := by
    rintro (hx | hx | hx)
    · exact h.own hx
    · exact isNone_not_some hx h.some
    · exact h.freed hx
  have harr : 2 ≤ T → ∀ p, InRange wp (workerBytes * T) p → m3.dmem.get? p = m.dmem.get? p := fun h2 p hp => by
    have hm : PoolMem pool wp T m.dmem p := ⟨h2, .inr (.inl hp)⟩
    obtain ⟨h1, h3, -, h4⟩ := hF.2.2.2.2.1.2.2.2.1 p (.inl (.inl hm))
    exact hst.get p ⟨⟨(hP.1.2.1 h2).pool.2.2.2.2.2.2.2.2.2.2.2.1 p hm, h3⟩, fun hx => hb.shared p hx (.inl (.inl hm)), h1,
      fun hx => h4 ⟨_, List.mem_append_right _ List.mem_cons_self, hx⟩⟩
  have h3 : Untouched S σ3 T pool wp sc (pv.block 1) m3 q := {
    some := e3 ▸ h.some
    own := fun hx => hlent (hst.own q hx)
    pool := ⟨fun hx => h.pool.1 ((ProverX64V3Clmul.Runtime.poolMem_congr_of harr q).mp hx), fun ⟨hT, hx⟩ => h.pool.2.1 ⟨hT, lateMem_threads hst.threads hx⟩, h.pool.2.2⟩
    code := by rw [codeByte_rsp hr]; exact h.code
    freed := fun hx => hlent (hpv q hx) }
  obtain ⟨σ1, l1, buf, cap, m1, hpre, ⟨hr1, hway⟩, -, σe, lines, hpost, -, hD, -⟩ := hq
  rw [proofHdr_eq ho] at hway
  obtain ⟨haRt, haKept, haSame, haLive, haFresh⟩ := hway
  obtain ⟨e1, h1⟩ := h3.dispatch haRt (haSame.mono fun q hx => hx.imp_right fun hx => hx.imp_right .inr) hr1
  have h1 := h1 [(buf, cap)] fun ⟨b, hb, hx⟩ => by
    obtain rfl := List.mem_singleton.mp hb
    exact h3.not_rt (haFresh q hx)
  obtain ⟨_, _, _, _, hrs, -, -, hk2, hs2, -⟩ := hpost
  have hfrag : ∀ {o n : Nat}, o + n ≤ 2888 → ∀ q, InRange (frameAt m1 o) n q → CodeByte S m1 q := fun hon q hx => by
    obtain ⟨i, hi, rfl⟩ := range_offset hx
    exact .inr (inFrag_slot hon hi)
  have e2 : m'.dmem.get? q = m1.dmem.get? q := (h1.dispatch hD (hs2.mono fun q hx => by
      rcases hx with hx | ⟨r, hr, hx⟩ | ⟨r, hr, hx⟩
      · exact .inl hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact .inr (.inr (hfrag (o := 960) (n := 288) (by decide) q hx))
        · exact .inr (.inl ⟨_, List.mem_singleton_self _, hx⟩)
        · exact .inr (.inr (hfrag (o := 2360) (n := 56) (by decide) q hx))
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
        have hall : ∀ s ∈ [(320, 24), (480, 40), (1344, 24), (2192, 168), (2416, 16)], s.1 + s.2 ≤ 2888 := by decide
        exact .inr (.inr (hfrag (hall s hs) q hx))) hrs).1
  exact e2.trans (e1.trans e3)

end

#guard_axioms untouched_commit

end ProverAsm.Contract.Prove.EntryImage
