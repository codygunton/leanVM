module

public import ProverAsm.Bus.X64.Balance.Runs.GrpCalls
public import ProverAsm.Bus.X64.Balance.Runs.Keep
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.Fragment
import ProverAsm.Runtime.Bytes
import ProverAsm.Heavy

/-!
# What the blocks' loops of `leaf::prove_balance` only read

- `constRegions`: the constants and the jump tables, `consts_ro`: no code of the call writes them. `inputs_ro`: the same for a region of inputs.
- `RoSeen`: such a region at a state of the body: a walk can read it, its bytes are the entry's, and no held block has one of them.
- `con_word`, `push_jt`: a word of a constant; the jump table of `push_terms`.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open

@[expose] public section

/-- The constants and the jump tables. -/
def constRegions [Kraken.Labels] : List (BitVec 64 × Nat) :=
  tableRegions balanceRodata ++ [jumpTableRegion pushTermsJT pushTermsArms, jumpTableRegion accumulateFormJT accumulateFormArms]

/-- `RoAt` for the call `c`. -/
abbrev RoC [Kraken.Labels] (c : Call) (ts : List (BitVec 64 × Nat)) : Prop := RoAt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) c.m0 ts

/-- **A region that the call only reads**, at a state `m` of the body with the blocks `own` held. -/
structure RoSeen [Kraken.Labels] (c : Call) (σ' : RtState) (own : List (BitVec 64 × Nat)) (m : MachineData) (r : BitVec 64 × Nat) : Prop where
  seen : Seen c.S c.m0 64 m.dmem r
  same : ∀ q, InRange r.1 r.2 q → m.dmem.get? q = c.m0.dmem.get? q
  rt : ∀ q, InRange r.1 r.2 q → ¬ σ'.own q
  held : ∀ q, InRange r.1 r.2 q → ¬ InRegions own q
  got : GotApart r.1 r.2

end

public section

section
variable [Kraken.Labels] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own ts : List (BitVec 64 × Nat)} {m : MachineData} {r : BitVec 64 × Nat} {δ : Nat}

/-- **The constants and the jump tables** are only read, and they are off the stack arguments. -/
theorem consts_ro (h : AtEntry c) : RoC c constRegions ∧ ∀ r ∈ constRegions, ∀ i < 64, ¬ InRange r.1 r.2 (off (off (rspOf c.m0) 8) i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hro, hrs, hsc, -, ⟨-, -, -, hsh, -, -⟩, -, -, -, -, -, -⟩ := h.call.pre
  have htb := h.call.tbs
  rw [htb] at hro hsc hsh
  obtain ⟨⟨hrw, -⟩, hro', hap⟩ := hro
  have hm : ∀ r ∈ constRegions, r ∈ tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++ tableRegions balanceRodata ++
      [(TranscriptTier.rcAddr, TranscriptTier.rcSize), jumpTableRegion pushTermsJT pushTermsArms, jumpTableRegion accumulateFormJT accumulateFormArms] := fun r hr ↦
    (List.mem_append.mp hr).elim (fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)) fun hr ↦ List.mem_append_right _ (List.mem_cons_of_mem _ hr)
  have no : ∀ r ∈ constRegions, ∀ r' ∈ (off (rspOf c.m0) 8, 64) :: ((reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0)) ++ [(c.tb + addrOf inTaskDtpoffLabel, 1)], ∀ q, InRange r.1 r.2 q → ¬ InRange r'.1 r'.2 q := fun r hr r' hx q hq hq' ↦
    not_both_of_apart (hap _ (hm r hr) r' hx) (hro' r (hm r hr)).1.1 (hrw r' hx).1.1 hq hq'
  refine ⟨⟨fun r hx ↦ (hrs r (hm r hx)).1, fun r hx ↦ ⟨(hro' r (hm r hx)).1, (hro' r (hm r hx)).2.2⟩, fun q ⟨r, hx, hq⟩ ↦ ?_⟩, fun r hr i hi hq ↦ no r hr _ List.mem_cons_self _ hq (inRange_lt' hi)⟩
  obtain ⟨i, hi, e⟩ := exists_off hq
  refine ⟨e ▸ (hro' r (hm r hx)).2.1 i hi, fun hx' ↦ (inRegions_app.mp hx').elim (fun hx' ↦ hsc q hx' ⟨_, List.mem_append_right _ (hm r hx), hq⟩) fun ⟨r', hr', hq'⟩ ↦
    no r hx r' (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr'))) q hq hq', fun hx' ↦ (hsh q hx').2.2.2 (inRegions_app.mpr (.inr ⟨_, List.mem_append_right _ (hm r hx), hq⟩)), fun he ↦ ?_⟩
  exact no r hx _ (List.mem_append_right _ (List.mem_singleton_self _)) q hq (by rw [he]; exact inRange_self Nat.zero_lt_one)

/-- **A region of inputs** is only read, and it is off the stack arguments. -/
theorem inputs_ro (h : AtEntry c) (h0 : 0 < r.2) (hw : NoWrap r.1 r.2) (hq : ∀ q, InRange r.1 r.2 q → c.a.inputs q) : RoC c [r] ∧ ∀ i < 64, ¬ InRange r.1 r.2 (off (off (rspOf c.m0) 8) i) := by
  have H := h.home
  have hS := H.rt.1
  have hA := h.call.inputs.apart
  have hin := h.call.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨⟨fun r' hr i hi ↦ ?_, fun r' hr ↦ ?_, fun q ⟨r', hr, hx⟩ ↦ ?_⟩, fun i hi hx ↦ (hA _ (hq _ hx)).1 ⟨_, List.mem_cons_self, inRange_lt' hi⟩⟩
  · obtain rfl := List.mem_singleton.mp hr
    exact (hA _ (hq _ (inRange_lt' hi))).2.2.2
  · obtain rfl := List.mem_singleton.mp hr
    have hsw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := by
      unfold NoWrap
      have := H.rsp
      rw [H.sub le_rfl]
      omega
    refine ⟨⟨hw, Fragment.apart_of_disjoint h0 (by omega) hw hsw fun q h1 h2 ↦ (hA q (hq q h1)).2.2.1 h2⟩, fun l hl i hi hx ↦ ?_⟩
    have := h.call.inputsGot _ (hq _ hx) l hl i hi
    exact this (inRange_self Nat.zero_lt_one)
  · obtain rfl := List.mem_singleton.mp hr
    obtain ⟨hp, ht⟩ := h.call.inputsOff q (hq q hx)
    obtain ⟨h1, h2, -, -⟩ := hA q (hq q hx)
    exact ⟨h2, fun hx' ↦ (inRegions_app.mp hx').elim (hin q (hq q hx)).2.2.1 fun ⟨r'', hr', hx'⟩ ↦ h1 ⟨r'', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr'), hx'⟩, hp, ht⟩

/-- **A region that the call only reads**, at any state of the body. -/
theorem Body.roSeen (hE : AtEntry c) (hb : Body c σ' lines own δ m) (hS : 2456 + δ ≤ c.S) (R : RoC c ts) (hr : r ∈ ts) (h0 : 0 < r.2) (ha : ∀ i < 64, ¬ InRange r.1 r.2 (off (off (rspOf c.m0) 8) i)) : RoSeen c σ' own m r := by
  have H := hE.home
  have hk := hb.call
  have key : ∀ q, InRange r.1 r.2 q → InRegions ts q := fun q hq ↦ ⟨r, hr, hq⟩
  refine ⟨⟨h0, (R.off r hr).1.1, fun i hi ↦ (R.now H hk (key _ (inRange_lt' hi))).2.1, fun q hq ↦ (R.now H hk (key q hq)).2.2.2.2.2, ha⟩, fun q hq ↦ (R.now H hk (key q hq)).1, fun q hq ↦ (R.now H hk (key q hq)).2.2.1,
    fun q hq ⟨b, hb', hx⟩ ↦ ?_, (R.off r hr).2⟩
  have hl := own_live hk hb'
  refine Lent.ro H hk (Sr := 0) (rs := [b]) (fun b' he ↦ ?_) R ⟨b, List.mem_singleton_self _, hx⟩ (key q hq)
  obtain rfl := List.mem_singleton.mp he
  exact ⟨hl.2.1, fun q hq ↦ ⟨.inr (.inr ⟨b', hb', hq⟩), fun hs ↦ hk.own_stk H hb' hq (stk_ret H (hk.callee_ret H (by omega) (by omega) hs))⟩⟩

/-- A region that the call only reads is apart from a part of a held block. -/
theorem RoSeen.apart (h : RoSeen c σ' own m r) (hw : ∀ b ∈ own, NoWrap b.1 b.2) {r' : BitVec 64 × Nat} (hp : PartOf own r') : Apart r.1 r.2 r'.1 r'.2 := by
  obtain ⟨b, hb, hw', -, -, hs⟩ := hp.sub hw
  exact Fragment.apart_of_disjoint h.seen.pos hp.1 h.seen.noWrap hw' fun q hq hq' ↦ h.held q hq ⟨b, hb, hs q hq'⟩

/-- A part of a held block, for a callee. -/
theorem Body.seen_part (hE : AtEntry c) (hb : Body c σ' lines own 8 m) {n : Nat} (hn : n + 2464 ≤ c.S) (hp : PartOf own r) : Fit σ' m n r := by
  have H := hE.home
  obtain ⟨b, hm, hw, -, -, hsub⟩ := hp.sub fun b hb' ↦ (own_live hb.call hb').2.1
  have hl := own_live hb.call hm
  refine ⟨hp.1, ⟨hw, Fragment.apart_of_disjoint hp.1 (by omega) hw (hb.stack_wrap hE hn) fun q hq hx ↦ ?_⟩, fun q hq ho ↦ hb.call.own_rt hm (hsub q hq) (.inl ho), fun l hl i hi hx ↦ ?_, fun i hi ↦ mapped_in hl.1 (hsub _ (inRange_lt' hi))⟩
  · exact hb.call.own_stk H hm (hsub q hq) (stk_ret H (hb.call.callee_ret H (by omega) (by omega) hx))
  · exact (got_at hb.call).2.1 b (hb.call.own.live b hm) l hl i hi (hsub _ hx)

/-- A region that the call only reads, for a callee. -/
theorem RoSeen.fit (h : RoSeen c σ' own m r) (hE : AtEntry c) (hb : Body c σ' lines own 8 m) {n : Nat} (hn : n + 2464 ≤ c.S) : Fit σ' m n r := by
  have H := hE.home
  exact ⟨h.seen.pos, ⟨h.seen.noWrap, Fragment.apart_of_disjoint h.seen.pos (by omega) h.seen.noWrap (hb.stack_wrap hE hn) fun q hq hx ↦ h.seen.stack q hq (stk_ret H (hb.call.callee_ret H (by omega) (by omega) hx))⟩, h.rt, h.got, h.seen.map⟩

/-- Its bytes, by the entry's. -/
theorem RoSeen.eqs (h : RoSeen c σ' own m r) : Eqs c.m0.dmem m.dmem r.1 r.2 := fun _ hi ↦ h.same _ (inRange_lt' hi)

/-- **A constant**, at any state of the body. -/
theorem Body.con (hE : AtEntry c) (hb : Body c σ' lines own δ m) (hS : 2456 + δ ≤ c.S) {t : Label × List UInt8} (ht : t ∈ balanceRodata) (h0 : 0 < t.2.length) : RoSeen c σ' own m (addrOf t.1, t.2.length) ∧ TableDataAt m.dmem t := by
  have hr : (addrOf t.1, t.2.length) ∈ constRegions := List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have R := consts_ro hE
  have hs := hb.roSeen hE hS R.1 hr h0 (R.2 _ hr)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨hT, -⟩, -⟩ := hE.call.pre
  have hd := (hT t ht).1
  exact ⟨hs, fun i hi ↦ (hs.eqs i hi).trans (hd.1 i hi), hd.2⟩

/-- **The jump table of `push_terms`**, at any state of the body. -/
theorem Body.pushJt (hE : AtEntry c) (hb : Body c σ' lines own δ m) (hS : 2456 + δ ≤ c.S) : RoSeen c σ' own m (jumpTableRegion pushTermsJT pushTermsArms) ∧ ProverX64V3Clmul.Shim.RelJtAt m.dmem pushTermsJT pushTermsArms := by
  have hr : jumpTableRegion pushTermsJT pushTermsArms ∈ constRegions := List.mem_append_right _ List.mem_cons_self
  have R := consts_ro hE
  have hs := hb.roSeen hE hS R.1 hr (show 0 < 4 * pushTermsArms.length by decide) (R.2 _ hr)
  have hJ := hE.call.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hs, hs.seen.map, hs.seen.noWrap, fun j hj ↦ ?_⟩
  obtain ⟨v, h1, h2⟩ := hJ j hj
  refine ⟨v, fun i hi ↦ ?_, ?_⟩
  · have hi : i < 4 := by simpa using hi
    have hw : WordAt m.dmem ((Kraken.label! pushTermsJT).toBitVec + BitVec.ofNat 64 (4 * j)) 4 v.toNat := h1.of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hs.eqs _ (by show _ < 4 * _; omega)
    simp only [List.getElem_map, List.getElem_range]
    rw [ProverAsm.Runtime.WordAt.byte hw hi]
    congr 1
    exact UInt8.toNat_inj.mp (by simp)
  · rw [h2]
    simp only [List.getD_eq_getElem _ _ hj]

end

#guard_axioms consts_ro
#guard_axioms inputs_ro
#guard_axioms Body.con
#guard_axioms Body.pushJt

end

end ProverAsm.Bus.X64.Balance.CutState
