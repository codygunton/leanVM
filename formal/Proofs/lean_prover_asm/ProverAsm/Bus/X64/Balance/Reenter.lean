module

public import ProverAsm.Bus.X64.Balance.Return
public import ProverAsm.Bus.X64.Balance.Forms.Regions
import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Heavy

/-!
# A cut of `leaf::prove_balance` as an entry

The stretches that dispatch nothing are proved on the entry's premise (`BalanceInputs`) with the outer memory of a pool of no thread (`Quiet`). At a cut after a dispatch the pool's threads have written. So such a stretch
starts again at the cut: its entry is the call's with the present data memory (`here`), the present runtime and the present transcript (`sentArgs`).

- `Steady`: a byte off all that the call and the pool's threads write. It is the entry's at each cut, none of the runtime's and in no held block (`Body.steady`, `Body.steady_own`).
- `Counts`: the runtime's state at the new entry. It may count held blocks (`R`, all but the `ProverState`'s) as the runtime's, as if the stretch got them: the walks take a block that came since their entry to be from the
  runtime's memory. `Counts.self` counts none, `Counts.all` counts all.
- `Body.enter`: `BalanceInputs` at the cut.
- `Body.back`, `Body.leave`: the cut's `Body` after the stretch, from what the stretch kept since the cut; `Body.back` for one that also frees.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit ProverAsm.Bus.X64.Balance.Rebase
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.Balance.Forms (Below)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- The entry `m0` with the data memory of `m`. -/
abbrev here (m0 m : MachineData) : MachineData := { m0 with dmem := m.dmem }

/-- The arguments with the transcript so far: the sponge `sp`, the proof longer by `bytes` and in the buffer `pv`. -/
def sentArgs (a : BalanceArgs) (pv : VecHdr) (sp : Sponge) (bytes : List UInt8) : BalanceArgs :=
  { a with ps := { a.ps with sponge := sp, proof := a.ps.proof ++ bytes, heap := { a.ps.heap with proof := pv } } }

/-- **A byte off all that the call and the pool's threads write**: the entry's data memory, none of the runtime's, the pool's or the `ProverState`'s, off the stack, not `IN_TASK`. -/
structure Steady [Kraken.Labels] (c : Call) (q : BitVec 64) : Prop where
  map : (c.m0.dmem.get? q).isSome
  still : Still c.σ c.T c.pool c.wp c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) c.m0 q
  stack : ¬ scratchRet c.m0 c.S q
  task : q ≠ c.tb + addrOf inTaskDtpoffLabel

/-- **The runtime's state `σ1` of a new entry** at a cut with the runtime at `σ'` and the blocks `own`: `σ'` with the held blocks `R` counted as the runtime's, and not as live. The blocks `P` stay live. -/
structure Counts (P R own : List (BitVec 64 × Nat)) (σ' σ1 : RtState) : Prop where
  sub : ∀ q, σ'.own q → σ1.own q
  src : ∀ q, σ1.own q → σ'.own q ∨ InRegions R q
  live : σ1.live.Sublist σ'.live
  rest : ∀ b ∈ σ1.live, b ∉ R
  keep : ∀ b ∈ P, b ∈ σ1.live
  held : ∀ b ∈ P ++ R, b ∈ own
  same : σ'.tls = σ1.tls ∧ σ'.thr = σ1.thr ∧ σ'.arg = σ1.arg

/-- `σ'` with the blocks `R` counted as the runtime's. -/
def countRt (R : List (BitVec 64 × Nat)) (σ' : RtState) : RtState := { σ' with own := fun q ↦ σ'.own q ∨ InRegions R q, live := σ'.live.filter fun b ↦ b ∉ R }

end

public section

/-! ## The inputs' bytes -/

/-- Each of a block's five words is a word of memory. -/
theorem block_word {d : DataMem} {a : BitVec 64} {b : ProverAsm.Model.Bus.Balance.Block} (h : BlockAt d a b) {j : Nat} (hj : j < 5) : ∃ x, UsizeAt d (off a (8 * j)) x := by
  obtain ⟨⟨p, ⟨cap, h0, h8, h16, -⟩, -⟩, h24, h32⟩ := h
  have e0 : off a (8 * 0) = a := BitVec.add_zero a
  match j, hj with
  | 0, _ => exact ⟨_, e0.symm ▸ h0⟩
  | 1, _ => exact ⟨_, h8⟩
  | 2, _ => exact ⟨_, h16⟩
  | 3, _ => exact ⟨_, h24⟩
  | 4, _ => exact ⟨_, h32⟩

/-- **The bytes of a slice of blocks are inputs**: the blocks are in each memory that agrees on the inputs, so a byte outside them could be dropped. -/
theorem blocks_input {I : BitVec 64 → Prop} {d0 : DataMem} {p : BitVec 64} {bs : List ProverAsm.Model.Bus.Balance.Block} (h : ∀ d : DataMem, (∀ q, I q → d.get? q = d0.get? q) → BlocksAt d p bs) {i : Nat}
    (hi : i < 40 * bs.length) : I (p + BitVec.ofNat 64 i) := Classical.byContradiction fun hn ↦ by
  have hB := h (d0.erase (p + BitVec.ofNat 64 i)) fun q hq ↦ by
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase, Std.ExtHashMap.get?_eq_getElem?]
    split
    · rename_i he
      exact absurd (show I (p + BitVec.ofNat 64 i) by rw [eq_of_beq he]; exact hq) hn
    · rfl
  obtain ⟨x, hx⟩ := block_word (hB (i / 40) (by omega)) (j := i % 40 / 8) (by omega)
  have hb := ProverAsm.Bus.X64.bytes_of_usizeAt hx (i % 8) (by omega)
  rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, show 40 * (i / 40) + (8 * (i % 40 / 8) + i % 8) = i by omega, Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.getElem?_erase_self] at hb
  cases hb

/-- The first table has a count column, so the count side of a layout has a block. -/
theorem busBlocks_count {rows : List Nat} (h : rows.length = LeanVM.Protocol.Verifier.tables.length) :
    0 < (LeanVM.Protocol.Verifier.busBlocks (List.zipWith (fun n floor ↦ max (LeanVM.log2Ceil n) floor) rows LeanVM.Protocol.Verifier.tableLogFloors) rows).2.2.length := by
  obtain ⟨t, ts, ht, hc⟩ : ∃ t ts, LeanVM.Protocol.Verifier.tables = t :: ts ∧ ("cnt_a", 11) ∈ t.columns.zipIdx := ⟨_, _, rfl, by decide +kernel⟩
  have h0 : 0 < t.countColumns.length := List.length_pos_of_mem (List.mem_map_of_mem (List.mem_filter.mpr ⟨hc, show "cnt_a".startsWith "cnt" = true from String.startsWith_string_iff.mpr (by decide +kernel)⟩))
  obtain ⟨f, fs, hf⟩ : ∃ f fs, LeanVM.Protocol.Verifier.tableLogFloors = f :: fs := ⟨_, _, rfl⟩
  rw [ht] at h
  match rows, h with
  | n :: ns, _ =>
    simp only [LeanVM.Protocol.Verifier.busBlocks, ht, hf, List.zipWith_cons_cons, List.zip_cons_cons, List.flatMap_cons, List.length_append, List.length_map]
    omega

/-- An honest run has count blocks. -/
theorem honest_count {L : LeanVM.Protocol.Verifier.Layout} {cols : Array (Array K)} (h : HonestBus L cols) : 0 < L.count.length := by
  obtain ⟨prog, input, t, W, hW, rfl, rfl⟩ := h
  unfold LeanVM.Prover.witness? at hW
  split at hW
  swap
  · cases hW
  dsimp only at hW
  split at hW
  swap
  · cases hW
  split at hW
  swap
  · cases hW
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp hW
  show 0 < L.count.length
  unfold LeanVM.Protocol.Verifier.buildLayout at hL
  split at hL
  · cases hL
  · split at hL
    · rename_i hc
      cases hL
      exact busBlocks_count hc.2.2.2.2.2
    · cases hL

/-! ## Steady bytes -/

section
variable [Kraken.Labels] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {δ : Nat} {m : MachineData} {q : BitVec 64} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8}

/-- A steady byte from the entry's clauses. -/
theorem Steady.of (map : (c.m0.dmem.get? q).isSome) (own : ¬ c.σ.own q) (scr : ¬ InRegions (c.sc.regions c.T) q)
    (pool : ¬ (DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m0.dmem q)) (ps : ¬ InRegions ((balancePs c.m0, 288) :: c.a.ps.heap.blocks) q)
    (stack : ¬ scratchRet c.m0 c.S q) (task : q ≠ c.tb + addrOf inTaskDtpoffLabel) : Steady c q :=
  ⟨map, ⟨fun hx ↦ hx.elim own fun hx ↦ hx.elim (not_none_of_some map) fun ⟨_, hi, hl⟩ ↦ scr (line_region hi hl),
    fun hx ↦ hx.elim (fun hx ↦ pool (.inl hx)) fun hx ↦ hx.elim (fun hx ↦ pool (.inr hx)) fun ⟨_, hi, hl⟩ ↦ scr (cell_region hi hl), ps⟩, stack, task⟩

/-- **At a cut a steady byte is the entry's, and none of the runtime's.** -/
theorem Body.steady (h : Body c σ' lines own δ m) (hq : Steady c q) : m.dmem.get? q = c.m0.dmem.get? q ∧ ¬ σ'.own q := by
  obtain ⟨hm, h0, hs, ht⟩ := hq
  have ⟨h1, h2, h3⟩ := h0
  exact ⟨h.call.quiet hm (fun hx ↦ h1 (.inl hx)) hs
    (fun hx ↦ (scr_now (sc := c.sc) (lines' := c.sc.lines) hx).elim (fun hc ↦ h2 (.inr (.inr hc))) h1) (fun hx ↦ h2 (.inl (.inl hx)))
    (fun hT hx ↦ h2 (.inr (.inl (hx.elim (fun hx ↦ .inr ⟨hT, hx⟩) fun ⟨i, _, hi, hin⟩ ↦ .inl ⟨i, hi, .inr hin⟩)))) ht h3, fun ho ↦ h.call.still_rt h0 (.inl ho)⟩

/-- **A steady byte is in no held block.** -/
theorem Body.steady_own (h : Body c σ' lines own δ m) (hq : Steady c q) {b : BitVec 64 × Nat} (hb : b ∈ own) : ¬ InRange b.1 b.2 q := fun hin ↦
  (h.call.own_src hb hin).elim hq.still.1 fun ⟨r, hr, hin⟩ ↦ hq.still.2.2 ⟨r, List.mem_cons_of_mem _ hr, hin⟩

theorem AtEntry.steady_arg (hE : AtEntry c) {i : Nat} (hi : i < 64) : Steady c (off (off (rspOf c.m0) 8) i) := by
  have hA := hE.args
  have H := hE.home
  have hw := hA.wrap
  have hr := H.rsp
  refine ⟨hA.map i hi, hA.still i hi, fun hx ↦ ?_, hA.task i hi⟩
  have e : (off (off (rspOf c.m0) 8) i).toNat = (rspOf c.m0).toNat + 8 + i := by
    have h8 : (off (rspOf c.m0) 8).toNat = (rspOf c.m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
    rw [off, toNat_add_ofNat _ _ (by omega), h8]
  have := H.stkR.mp hx
  omega

theorem AtEntry.steady_result (hE : AtEntry c) (hq : InRange (reg c.m0 .rdi) 120 q) : Steady c q :=
  let h := (hE.result hq).1
  ⟨h.map, h.still, h.stack, h.task⟩

open ProverAsm.Contract.Bus in
/-- The bytes of a region that the call only reads (`readOnly`). -/
theorem AtEntry.steady_read (hE : AtEntry c) {r : BitVec 64 × Nat} (hm : r ∈ readOnly) (hmap : Mapped c.m0.dmem r.1 r.2) (hq : InRange r.1 r.2 q) : Steady c q := by
  obtain ⟨-, -, hrt, -, -, -, -, -, -, -, -, hps, -, -, -, -, -, -, hro, -, hsc, -, ⟨-, -, -, hsh, -, -⟩, -, -, -, -, -, -⟩ := hE.call.pre
  have htb := hE.call.tbs
  rw [htb] at hro hsc hsh
  obtain ⟨⟨hrw, -⟩, hro', hap⟩ := hro
  have hr := hro' _ hm
  have no : ∀ r' ∈ (off (rspOf c.m0) 8, 64) :: ((reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0)) ++ [(c.tb + addrOf inTaskDtpoffLabel, 1)], ¬ InRange r'.1 r'.2 q := fun r' hx hq' ↦
    not_both_of_apart (hap _ hm r' hx) hr.1.1 (hrw r' hx).1.1 hq hq'
  obtain ⟨i, hi, e⟩ := exists_off hq
  exact .of (e ▸ hmap i hi) (e ▸ hr.2.1 i hi) (fun hx ↦ hsc q hx ⟨_, List.mem_append_right _ hm, hq⟩) (fun hx ↦ (hsh q hx).2.2.2 (inRegions_app.mpr (.inr ⟨_, List.mem_append_right _ hm, hq⟩)))
    (fun ⟨r', hr', hq'⟩ ↦ no r' (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr'))) hq') (Fragment.not_scratchRet_of_offStack hrt.1 hr.1 hq)
    fun he ↦ no _ (List.mem_append_right _ (List.mem_singleton_self _)) (by rw [he]; exact inRange_self Nat.zero_lt_one)

open ProverAsm.Contract.Bus in
/-- The constants' bytes: the tables' and the round constants'. -/
theorem AtEntry.steady_ro (hE : AtEntry c) {r : BitVec 64 × Nat} (hr : r ∈ tableRegions balanceRodata ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) (hmap : Mapped c.m0.dmem r.1 r.2) (hq : InRange r.1 r.2 q) :
    Steady c q := by
  refine hE.steady_read ?_ hmap hq
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ (List.mem_append_right _ hr)
  · exact List.mem_append_right _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp hr)))

theorem AtEntry.steady_input (hE : AtEntry c) (hq : c.a.inputs q) : Steady c q := by
  obtain ⟨hr, ho, hs, hm⟩ := hE.call.inputs.apart q hq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hin⟩ := hE.call.pre
  obtain ⟨hp, ht⟩ := hE.call.inputsOff q hq
  exact .of hm ho (hin q hq).2.2.1 hp (fun ⟨r, hr', hx⟩ ↦ hr ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr'), hx⟩) hs ht

theorem Body.inv (h : Body c σ' lines own δ m) : c.rt.Inv σ' m.dmem := let ⟨_, _, hD, _⟩ := h.call.run; hD.1.1

/-! ## The entry at a cut -/

/-- No block is counted. -/
theorem Counts.self (hown : ∀ b ∈ psBlocks c pv, b ∈ own) (h : Body c σ' lines own δ m) : Counts (psBlocks c pv) [] own σ' σ' :=
  ⟨fun _ h ↦ h, fun _ h ↦ .inl h, List.Sublist.refl _, fun _ _ ↦ List.not_mem_nil, fun b hb ↦ h.call.own.live b (hown b hb), fun b hb ↦ hown b (by rwa [List.append_nil] at hb), rfl, rfl, rfl⟩

/-- All blocks but the `ProverState`'s are counted. -/
theorem Counts.all {R : List (BitVec 64 × Nat)} (h : Body c σ' lines (psBlocks c pv ++ R) δ m) : Counts (psBlocks c pv) R (psBlocks c pv ++ R) σ' (countRt R σ') :=
  ⟨fun _ h ↦ .inl h, fun _ h ↦ h, List.filter_sublist, fun _ hb ↦ of_decide_eq_true (List.mem_filter.mp hb).2,
    fun b hb ↦ List.mem_filter.mpr ⟨h.call.own.live b (List.mem_append_left _ hb), decide_eq_true fun hr ↦ (List.nodup_append.mp (own_nodup h.call.own h.call.la)).2.2 b hb b hr rfl⟩, fun _ h ↦ h, rfl, rfl, rfl⟩

/-- Regions whose middle part is replaced. -/
theorem regions_swap {σ σ1 : RtState} {m0 m1 : MachineData} {S : Nat} {P Q N N' : List (BitVec 64 × Nat)} (h : Regions σ m0 S (P ++ N ++ Q)) (hm : rspOf m1 = rspOf m0)
    (ho : ∀ r ∈ P ++ Q, ∀ i < r.2, ¬ σ1.own (off r.1 i)) (hN : ∀ r ∈ N', OffStack m0 S r.1 r.2 ∧ (∀ i < r.2, ¬ σ1.own (off r.1 i)) ∧ GotApart r.1 r.2)
    (hp : N'.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hx : ∀ r ∈ P ++ Q, ∀ b ∈ N', Apart r.1 r.2 b.1 b.2) : Regions σ1 m1 S (P ++ N' ++ Q) := by
  have hoff : ∀ {a n}, OffStack m0 S a n → OffStack m1 S a n := fun h ↦ ⟨h.1, by rw [hm]; exact h.2⟩
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · have old : r ∈ P ++ Q → _ := fun hr ↦
      let h0 := h.1 r (by simp only [List.mem_append] at hr ⊢; tauto)
      (⟨hoff h0.1, ho r hr, h0.2.2⟩ : OffStack m1 S r.1 r.2 ∧ (∀ i < r.2, ¬ σ1.own (off r.1 i)) ∧ GotApart r.1 r.2)
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact old (List.mem_append_left _ hr)
      · exact ⟨hoff (hN r hr).1, (hN r hr).2⟩
    · exact old (List.mem_append_right _ hr)
  · obtain ⟨h1, h2, h3⟩ := List.pairwise_append.mp h.2
    obtain ⟨h4, -, -⟩ := List.pairwise_append.mp h1
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨h4, hp, fun r hr b hb ↦ hx r (List.mem_append_left _ hr) b hb⟩, h2, fun r hr b hb ↦ ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact h3 r (List.mem_append_left _ hr) b hb
    · exact (hx b (List.mem_append_right _ hb) r hr).symm

theorem Body.stackArg (hE : AtEntry c) (h : Body c σ' lines own δ m) {k : Nat} (h1 : 1 ≤ k) (h8 : k ≤ 8) : ProverAsm.Statement.Commit.X64.stackArg (here c.m0 m) k = ProverAsm.Statement.Commit.X64.stackArg c.m0 k := by
  refine wordOf_congr fun i hi ↦ ?_
  have e : off (rspOf c.m0) (8 * k) + BitVec.ofNat 64 i = off (off (rspOf c.m0) 8) (8 * (k - 1) + i) := by
    rw [off, off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, show 8 + (8 * (k - 1) + i) = 8 * k + i by omega]
  show m.dmem.get? (off (rspOf c.m0) (8 * k) + BitVec.ofNat 64 i) = c.m0.dmem.get? (off (rspOf c.m0) (8 * k) + BitVec.ofNat 64 i)
  rw [e]
  exact h.arg hE (by omega)

/-- **A cut is an entry**: with the present memory, the present runtime and the transcript so far, the premise of the stretches that dispatch nothing. -/
theorem Body.enter (hE : AtEntry c) (h : Body c σ' lines own δ m) (hs : Sent c pv sp bytes σ' m) {R : List (BitVec 64 × Nat)} {σ1 : RtState} (hC : Counts (psBlocks c pv) R own σ' σ1) :
    BalanceInputs c.rt c.S σ1 (sentArgs c.a pv sp bytes) (here c.m0 m) := by
  have H := hE.home
  have hown : ∀ b ∈ psBlocks c pv, b ∈ own := fun b hb ↦ hC.held b (List.mem_append_left _ hb)
  have hR : ∀ r ∈ R, r ∈ own := fun b hb ↦ hC.held b (List.mem_append_right _ hb)
  have hk := h.call
  have hB := hE.call.inputs
  have hla := hk.la
  obtain ⟨freed, hfr, hD, hK⟩ := hk.run
  have sA : ∀ {k}, 1 ≤ k → k ≤ 8 → ProverAsm.Statement.Commit.X64.stackArg (here c.m0 m) k = ProverAsm.Statement.Commit.X64.stackArg c.m0 k := fun h1 h8 ↦ h.stackArg hE h1 h8
  have hps : BitVec.ofNat 64 (ProverAsm.Statement.Commit.X64.stackArg (here c.m0 m) 8) = balancePs c.m0 := by rw [sA (by omega) le_rfl]; rfl
  have inAt : ∀ d, c.a.InputsAt c.m0 d → (sentArgs c.a pv sp bytes).InputsAt (here c.m0 m) d := fun d hd ↦ by
    unfold BalanceArgs.InputsAt at hd ⊢
    rw [sA (k := 1) (by omega) (by omega), sA (k := 2) (by omega) (by omega), sA (k := 3) (by omega) (by omega), sA (k := 4) (by omega) (by omega), sA (k := 5) (by omega) (by omega),
      sA (k := 6) (by omega) (by omega), sA (k := 7) (by omega) (by omega)]
    exact hd
  have hpre : preRs (here c.m0 m) (sentArgs c.a pv sp bytes) = [(off (rspOf c.m0) 8, 64), (reg c.m0 .rdi, 120), (balancePs c.m0, 288)] ++ psBlocks c pv := by
    unfold preRs
    rw [hps]
    rfl
  have hpre0 : preRs c.m0 c.a = [(off (rspOf c.m0) 8, 64), (reg c.m0 .rdi, 120), (balancePs c.m0, 288)] ++ c.a.ps.heap.blocks := rfl
  have hinm : ∀ q, c.a.inputs q → m.dmem.get? q = c.m0.dmem.get? q := fun q hq ↦ (h.steady (hE.steady_input hq)).1
  have hS1 := H.rsp
  -- The constants.
  have hrcm : Mapped c.m0.dmem TranscriptTier.rcAddr TranscriptTier.rcSize := ProverAsm.Transcript.X64Tier.BytesAt.mapped hB.ps.2.2
  have hro : ∀ r ∈ tableRegions balanceRodata ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)], 0 < r.2 ∧ ∀ q, InRange r.1 r.2 q → Steady c q := fun r hr ↦ by
    have hr0 := hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact ⟨of_decide_eq_true (List.all_eq_true.mp (show balanceRodata.all (fun t ↦ decide (0 < t.2.length)) = true by decide +kernel) t ht), fun q hq ↦ hE.steady_ro hr0 (hB.tables t ht).2.1 hq⟩
    · obtain rfl := List.mem_singleton.mp hr
      exact ⟨by show 0 < 192; decide, fun q hq ↦ hE.steady_ro hr0 hrcm hq⟩
  -- The sides' blocks.
  have hside : ∀ r ∈ balanceBlocks c.m0 c.a, 0 < r.2 ∧ ∀ q, InRange r.1 r.2 q → Steady c q := fun r hr ↦ by
    have hin := hB.stable
    have hc := honest_count hE.call.honest
    have hbuilt : ∀ {p : BitVec 64} {bs : List ProverAsm.Model.Bus.Balance.Block}, (∀ d : DataMem, (∀ q, c.a.inputs q → d.get? q = c.m0.dmem.get? q) → BlocksAt d p bs) → 0 < bs.length →
        0 < 40 * bs.length ∧ ∀ q, InRange p (40 * bs.length) q → Steady c q := fun hb hl ↦ ⟨by omega, fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := exists_off hq
      exact hE.steady_input (blocks_input hb hi)⟩
    simp only [balanceBlocks, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hbuilt (fun d hd ↦ (hin d hd).1) (by simp [sidesOf, ProverAsm.Model.Bus.Balance.frameworkPush])
    · exact hbuilt (fun d hd ↦ (hin d hd).2.2.1) (by simp [sidesOf, ProverAsm.Model.Bus.Balance.frameworkPull])
    · exact hbuilt (fun d hd ↦ (hin d hd).2.2.2.2.1) (by simpa [sidesOf] using hc)
  -- No steady byte and no byte of a block that stays live is the runtime's.
  have stn : ∀ {q}, Steady c q → ¬ σ1.own q := fun hq ho ↦ (hC.src _ ho).elim (h.steady hq).2 fun ⟨r, hr, hin⟩ ↦ h.steady_own hq (hR r hr) hin
  have lvn : ∀ b ∈ σ1.live, ∀ i < b.2, ¬ σ1.own (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ho ↦ (hC.src _ ho).elim (hla.1 b (hC.live.subset hb) i hi) fun ⟨r, hr, hin⟩ ↦
    hC.rest b hb (live_eq hla (hC.live.subset hb) (hk.own.live r (hR r hr)) (inRange_lt' hi) hin ▸ hr)
  have hla1 : LiveApart σ1 m.dmem := ⟨lvn, hla.2.1.sublist hC.live, fun b hb ↦ hla.2.2 b (hC.live.subset hb)⟩
  -- The regions that stay, against the held blocks.
  have live : ∀ b ∈ own, b ∈ σ'.live := hk.own.live
  have stay : ∀ r : BitVec 64 × Nat, (0 < r.2 ∧ ∀ q, InRange r.1 r.2 q → Steady c q) → NoWrap r.1 r.2 → (∀ i < r.2, ¬ σ1.own (off r.1 i)) ∧ ∀ b ∈ own, Apart r.1 r.2 b.1 b.2 := fun r ⟨hr0, hr⟩ hw ↦
    ⟨fun i hi ↦ stn (hr _ (inRange_lt' hi)), fun b hb ↦ Fragment.apart_of_disjoint hr0 (hla.2.2 b (live b hb)).2.2.2.2.1 hw (hla.2.2 b (live b hb)).2.1 fun q hq ↦ h.steady_own (hr q hq) hb⟩
  have hpsx : (∀ i < 288, ¬ σ1.own (off (balancePs c.m0) i)) ∧ ∀ b ∈ own, Apart (balancePs c.m0) 288 b.1 b.2 :=
    ⟨fun i hi ho ↦ (hC.src _ ho).elim (fun ho ↦ (hk.back (.inl ho)).elim (H.ps_rt (inRange_lt' hi)).2 (H.ps_blocks (inRange_lt' hi))) fun ⟨r, hr, hin⟩ ↦ hk.own_ps H (hR r hr) hin (inRange_lt' hi), fun b hb ↦ Fragment.apart_of_disjoint (by decide) (hla.2.2 b (live b hb)).2.2.2.2.1
      (H.regs _ List.mem_cons_self).1.1 (hla.2.2 b (live b hb)).2.1 fun q hq hq' ↦ hk.own_ps H hb hq' hq⟩
  have hN : ∀ b ∈ psBlocks c pv, OffStack c.m0 c.S b.1 b.2 ∧ (∀ i < b.2, ¬ σ1.own (off b.1 i)) ∧ GotApart b.1 b.2 := fun b hb ↦
    ⟨hk.own.stack b (hown b hb), fun i hi ↦ lvn b (hC.keep b hb) i hi, hD.1.2.2.2.1 b (live b (hown b hb))⟩
  have hNp : (psBlocks c pv).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := (List.pairwise_cons.mp hs.2.2.2.2.2.2.2.2).2
  have swap : ∀ Q : List (BitVec 64 × Nat), (∀ r ∈ Q, 0 < r.2 ∧ ∀ q, InRange r.1 r.2 q → Steady c q) → Regions c.σ c.m0 c.S (preRs c.m0 c.a ++ Q) →
      Regions σ1 (here c.m0 m) c.S (preRs (here c.m0 m) (sentArgs c.a pv sp bytes) ++ Q) := fun Q hQ hR ↦ by
    have hx : ∀ r ∈ [(off (rspOf c.m0) 8, 64), (reg c.m0 .rdi, 120), (balancePs c.m0, 288)] ++ Q, (∀ i < r.2, ¬ σ1.own (off r.1 i)) ∧ ∀ b ∈ own, Apart r.1 r.2 b.1 b.2 := fun r hr ↦ by
      have hw : NoWrap r.1 r.2 := (hR.1 r (by rw [hpre0]; simp only [List.mem_append] at hr ⊢; tauto)).1.1
      rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · refine stay _ ⟨by show 0 < 64; decide, fun q hq ↦ ?_⟩ hw
          obtain ⟨i, hi, rfl⟩ := exists_off hq
          exact hE.steady_arg hi
        · exact stay _ ⟨by show 0 < 120; decide, fun q hq ↦ hE.steady_result hq⟩ hw
        · exact hpsx
      · exact stay r (hQ r hr) hw
    rw [hpre]
    rw [hpre0] at hR
    exact regions_swap hR rfl (fun r hr ↦ (hx r hr).1) hN hNp fun r hr b hb ↦ (hx r hr).2 b (hown b hb)
  have keepMap : ∀ {a : BitVec 64} {n : Nat}, (∀ q, InRange a n q → Steady c q) → Mapped m.dmem a n := fun hq i hi ↦ by
    rw [(h.steady (hq _ (inRange_lt' hi))).1]
    exact (hq _ (inRange_lt' hi)).map
  have hR2 := hB.regionsRo
  have hgot : GotSlots σ1 m.dmem := ⟨fun l hl ↦ ⟨(hD.1.2.2.1 l hl).1, (hD.1.2.2.1 l hl).2.1, fun i hi ho ↦ (hC.src _ ho).elim ((hD.1.2.2.1 l hl).2.2 i hi) fun ⟨r, hr, hin⟩ ↦
    hD.1.2.2.2.1 r (hk.own.live r (hR r hr)) l hl i hi hin⟩, fun b hb ↦ hD.1.2.2.2.1 b (hC.live.subset hb), hD.1.2.2.2.2⟩
  have hs1 : Sent c pv sp bytes σ1 m := hs.keep (fun b hb _ ↦ hC.keep b hb) (fun _ _ ↦ rfl) fun _ _ _ _ ↦ rfl
  have hT : ∀ t ∈ tableRegions balanceRodata, 0 < t.2 ∧ ∀ q, InRange t.1 t.2 q → Steady c q := fun t ht ↦ hro t (List.mem_append_left _ ht)
  exact {
    df := hB.df
    align := hB.align
    rt := ⟨⟨hS1.1, hS1.2, fun i hi ↦ CallKept.stk_map (m := m) H hk (inRange_lt' hi)⟩, ⟨σ', hD.1.1, hC.sub, hC.same⟩, hla1, fun q hq ho ↦ (hC.src q ho).elim (fun ho ↦ hk.still_rt (H.still hq) (.inl ho)) fun ⟨r, hr, hin⟩ ↦ hk.own_stk H (hR r hr) hin hq, hgot, H.rt.2.2.2.2.2⟩
    result := keepMap fun q hq ↦ hE.steady_result hq
    top := hB.top
    args := fun i hi ↦ (congrArg Option.isSome (h.arg hE hi)).trans (hB.args i hi)
    ps := by
      rw [hps]
      exact ⟨hs1.2, hs1.1, fun i hi ↦ ((h.steady ((hro _ (List.mem_append_right _ (List.mem_singleton_self _))).2 _ (inRange_lt' (by rwa [show Keccak.rcBytes.length = 192 by decide +kernel] at hi)))).1).trans (hB.ps.2.2 i hi)⟩
    regions := swap _ (fun r hr ↦ hro r (List.mem_append_right _ hr)) hB.regions
    inputsAt := inAt _ (hB.stable _ hinm)
    stable := fun d hd ↦ inAt _ (hB.stable _ fun q hq ↦ (hd q hq).trans (hinm q hq))
    bounded := hB.bounded
    len := hB.len
    columns := hB.columns
    built := hB.built
    tables := fun t ht ↦ by
      obtain ⟨⟨hb, ha⟩, -, hw, hp⟩ := hB.tables t ht
      have hst := (hT _ (List.mem_map.mpr ⟨t, ht, rfl⟩)).2
      exact ⟨⟨fun i hi ↦ ((h.steady (hst _ (inRange_lt' hi))).1).trans (hb i hi), ha⟩, keepMap hst, hw, hp⟩
    regionsRo := ⟨swap _ hside hR2.1, fun t ht ↦ ⟨(hR2.2.1 t ht).1, fun i hi ↦ stn ((hT t ht).2 _ (inRange_lt' hi)), (hR2.2.1 t ht).2.2⟩, fun t ht r hr ↦ by
      rcases List.mem_append.mp hr with hr' | hr'
      · rw [hpre] at hr'
        rcases List.mem_append.mp hr' with hr' | hr'
        · exact hR2.2.2 t ht r (List.mem_append_left _ (by rw [hpre0]; exact List.mem_append_left _ hr'))
        · exact (stay t (hT t ht) (hR2.2.1 t ht).1.1).2 r (hown r hr')
      · exact hR2.2.2 t ht r (List.mem_append_right _ hr')⟩
    pools := hB.pools
    spansWrap := by rw [sA (by omega) (by omega)]; exact hB.spansWrap
    ownersWrap := by rw [sA (by omega) (by omega)]; exact hB.ownersWrap
    apart := fun q hq ↦ by
      have hst := hE.steady_input hq
      obtain ⟨hr, -, hsc, hm⟩ := hB.apart q hq
      refine ⟨fun ⟨r, hr', hin⟩ ↦ ?_, stn hst, hsc, by show (m.dmem.get? q).isSome; rw [hinm q hq]; exact hm⟩
      rw [hpre] at hr'
      rcases List.mem_append.mp hr' with hr' | hr'
      · exact hr ⟨r, by rw [hpre0]; exact List.mem_append_left _ hr', hin⟩
      · exact h.steady_own hst (hown r hr') hin }

/-! ## The way back -/

/-- The bytes below the pushed registers are the body's. -/
theorem below_mine (hE : AtEntry c) (hS : 48 ≤ c.S) (hq : Below c.S c.m0 q) : Mine c.S (balancePs c.m0) own c.m0 q := by
  have H := hE.home
  have h1 := H.rsp
  have h2 := H.sub (n := c.S) le_rfl
  unfold Below at hq
  rw [inRange_iff (by rw [h2]; omega), h2] at hq
  exact .inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes hS).mp hx; omega⟩

/-- **The way back**, for a stretch that may free held blocks: it ends at `m'` with the runtime at `σ''` and the blocks `own'`. It wrote only bytes `W` of the body's own, memory of the runtime and memory that was not in use; the
runtime got no other bytes than those of held blocks, and no live block that the body does not hold is gone. -/
theorem Body.back (hE : AtEntry c) (h : Body c σ' lines own 0 m) (hS : 2464 ≤ c.S) {σ'' : RtState} {m' : MachineData} {own' : List (BitVec 64 × Nat)} {W : BitVec 64 → Prop} (hsp : rspOf m' = rspOf m)
    (hdf : m'.df = false) (hrt : ProverAsm.Runtime.RtAt c.rt σ'' m'.dmem) (hth : SameThreads σ' σ'') (hg : ∀ q, σ''.own q → σ'.own q ∨ (m.dmem.get? q).isNone ∨ InRegions own q)
    (hk : ∀ q, ¬ σ'.own q → ¬ InRegions own q → (m.dmem.get? q).isSome → (m'.dmem.get? q).isSome) (hl : ∀ b ∈ σ'.live, b ∉ own → b ∈ σ''.live) (hh : HoleKept m m')
    (hc : ∀ q, m'.dmem.get? q ≠ m.dmem.get? q → σ'.own q ∨ m.dmem.get? q = none ∨ W q) (hW : ∀ q, W q → Mine c.S (balancePs c.m0) own c.m0 q)
    (hnew : ∀ b ∈ σ''.live, b ∉ σ'.live → ∀ q, InRange b.1 b.2 q → σ'.own q ∨ (m.dmem.get? q).isNone ∨ InRegions own q) (ho : ∀ b ∈ own', b ∈ σ''.live ∧ (b ∈ σ'.live → b ∈ own)) (hn : own'.Nodup) :
    Body c σ'' lines own' 0 m' := by
  classical
  have H := hE.home
  have hla := h.call.la
  have hla2 : LiveApart σ'' m'.dmem := hrt.2.1
  have h1 : Body c σ' lines own 0 { m with regs := m'.regs } := h.walk hE (by omega) (hsp.trans h.call.rsp) rfl (fun _ h ↦ h) (SameOutside.refl _ fun _ ↦ False) fun _ h ↦ h.elim
  -- The held blocks that are gone.
  let old := own.filter fun b ↦ b ∉ σ''.live
  have hold : ∀ b, b ∈ old ↔ b ∈ own ∧ b ∉ σ''.live := fun b ↦ by simp [old]
  have gone : ∀ q, InRegions own q → σ''.own q → InRegions old q := fun q ⟨b, hb, hq⟩ hx ↦ ⟨b, (hold b).mpr ⟨hb, fun hlv ↦ (live_byte hla2 hlv hq).2 hx⟩, hq⟩
  have old_mine : ∀ q, InRegions old q → Mine c.S (balancePs c.m0) own c.m0 q := fun q ⟨b, hb, hq⟩ ↦ .inr (.inr ⟨b, ((hold b).mp hb).1, hq⟩)
  have hWn : ∀ q, W q → ¬ σ'.own q ∧ (m.dmem.get? q).isSome := fun q hq ↦ ⟨fun ho ↦ (h.call.mine H (by omega) (hW q hq)).2.1 (.inl ho), h.mine_map hE (hW q hq)⟩
  refine h1.rtCall (Sr := 0) (old := old) (new := σ''.live.filter fun b ↦ b ∉ σ'.live) (G := fun q ↦ W q ∨ InRegions old q) (Gr := InRegions old) hE (by omega) ?_ hh (hsp.trans h.call.rsp) hdf (fun b ↦ ?_)
    (fun b hb ↦ .inl ((hold b).mp hb).1) (fun q hq ↦ hq.elim (hW q) (old_mine q)) (fun q hq hx ↦ hq.elim (fun hq ↦ ?_) id) (fun _ h ↦ h) (fun b hb ↦ .inr fun q hq ↦ ?_) (fun b hb ↦ ?_) hn
  · refine ⟨⟨fun _ _ ↦ rfl, fun p hp hm ↦ ?_⟩, hrt.1, hla2, fun q hq ↦ Classical.byContradiction fun hne ↦ ?_, fun q hq ↦ ?_, hrt.2.2, hth⟩
    · by_cases hi : InRegions own p
      · obtain ⟨b, hb, hq⟩ := hi
        by_cases hlv : b ∈ σ''.live
        · exact (live_byte hla2 hlv hq).1
        · exact absurd (.inr ⟨b, (hold b).mpr ⟨hb, hlv⟩, hq⟩) hp
      · exact hk p (fun ho ↦ hp (.inl ho)) hi hm
    · rcases hc q hne with h | h | h
      · exact hq (.inl h)
      · exact hq (.inr (.inr (.inr (Option.isNone_iff_eq_none.mpr h))))
      · exact hq (.inr (.inr (.inl (.inl h))))
    · rcases hg q hq with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr (gone q h hq)))
  · rw [hold, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun hb ↦ (Classical.em (b ∈ σ'.live)).imp (fun hx ↦ ⟨hx, fun hy ↦ hy.2 hb⟩) fun hx ↦ ⟨hb, hx⟩
    · rintro (⟨hb, hx⟩ | hb)
      · by_cases ho : b ∈ own
        · exact Classical.byContradiction fun hy ↦ hx ⟨ho, hy⟩
        · exact hl b hb ho
      · exact hb.1
  · rcases hg q hx with h | h | h
    · exact absurd h (hWn q hq).1
    · exact absurd h (not_none_of_some (hWn q hq).2)
    · exact gone q h hx
  · obtain ⟨hb, hb0⟩ := List.mem_filter.mp hb
    have hb0 : b ∉ σ'.live := of_decide_eq_true hb0
    rcases hnew b hb hb0 q hq with h1 | h1 | ⟨r, hr, hin⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr ⟨r, (hold r).mpr ⟨hr, fun hlv ↦ hb0 (live_eq hla2 hb hlv hq hin ▸ h.call.own.live r hr)⟩, hin⟩)
  · obtain ⟨h1, h2⟩ := ho b hb
    by_cases hlv : b ∈ σ'.live
    · exact .inl ⟨h2 hlv, fun hx ↦ ((hold b).mp hx).2 h1⟩
    · exact .inr (List.mem_filter.mpr ⟨h1, decide_eq_true hlv⟩)

/-- **The way back**: a stretch that starts at the cut `m` as at an entry and ends at `m'`, with the runtime at `σ''`, kept what each cut keeps. It wrote only bytes `W` of the body's own, memory of the runtime and memory that
was not in use; the blocks `new` are live and lie in such memory. -/
theorem Body.leave (hE : AtEntry c) (h : Body c σ' lines own 0 m) (hS : 2464 ≤ c.S) {σ'' : RtState} {m' : MachineData} {new : List (BitVec 64 × Nat)} {W : BitVec 64 → Prop} (hsp : rspOf m' = rspOf m)
    (hdf : m'.df = false) (hrt : ProverAsm.Bus.X64.RtAt c.rt σ' (here c.m0 m) σ'' m') (hk : KeptRel (rtRel σ'.own) m.dmem m'.dmem) (hl : KeepsLive σ' σ'') (hf : Fresh σ' (here c.m0 m) σ'' m')
    (hc : ∀ q, m'.dmem.get? q ≠ m.dmem.get? q → σ'.own q ∨ m.dmem.get? q = none ∨ W q) (hW : ∀ q, W q → Mine c.S (balancePs c.m0) own c.m0 q)
    (hnew : ∀ b ∈ new, b ∈ σ''.live ∧ ∀ q, InRange b.1 b.2 q → σ'.own q ∨ (m.dmem.get? q).isNone) (hn : new.Nodup) : Body c σ'' lines (own ++ new) 0 m' := by
  have hla := h.call.la
  -- A new block was not live.
  have fresh : ∀ b ∈ new, b ∉ σ'.live := fun b hb hlv ↦ by
    have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := inRange_lt' (hla.2.2 b hlv).2.2.2.2.1
    have hb' := live_byte hla hlv hin
    exact ((hnew b hb).2 _ hin).elim hb'.2 (not_none_of_some hb'.1)
  refine h.back hE hS hsp hdf ⟨hrt.1, hrt.2.1.1, hrt.2.1.2.1⟩ hrt.2.1.2.2 (fun q hq ↦ (hrt.2.2 q hq).imp_right .inl) (fun q h1 _ hm ↦ hk.getRt h1 hm) (fun b hb _ ↦ hl b hb) hf.1 hc hW
    (fun b hb hb0 q hq ↦ (hf.2 b hb hb0 q hq).imp_right .inl) (fun b hb ↦ ?_) (List.nodup_append.mpr ⟨own_nodup h.call.own hla, hn, fun b hb b' hb' he ↦ fresh b' hb' (he ▸ h.call.own.live b hb)⟩)
  rcases List.mem_append.mp hb with hb | hb
  · exact ⟨hl b (h.call.own.live b hb), fun _ ↦ hb⟩
  · exact ⟨(hnew b hb).1, fun hx ↦ absurd hx (fresh b hb)⟩

end

#guard_axioms Body.enter
#guard_axioms Body.back
#guard_axioms Body.leave

end

end ProverAsm.Bus.X64.Balance.CutState
