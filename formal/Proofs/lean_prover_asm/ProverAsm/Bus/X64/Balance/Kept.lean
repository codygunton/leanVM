module

public import ProverAsm.Bus.X64.Balance.CutState
public import ProverAsm.Whir.Rec.Kit.Callee
public import ProverAsm.Whir.Rec.Kit.Frame
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# What the cuts of `leaf::prove_balance` keep, across a step

- `AtEntry.home`: the entry gives what the steps of a body need (`Home`).
- `AtEntry.args`: the stack arguments are off all that the call writes.
- `Body.walk`, `Body.rtCall`, `Body.dispatch`: a cut's `Body` after the body's own writes, after a call into the runtime, after a call of a function that dispatches. The bytes that stay are in `CallKept.own_keep_rt`,
  `own_keep_disp`, `stk_keep_rt` and `stk_keep_disp`.
- `Body.inputs`: the inputs are as at the entry.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Statement.TranscriptTier (LiveSwap)

public section

variable [Kraken.Labels] {c : Call} {σ' σ'' : RtState} {lines lines'' : Nat → BitVec 64 × Nat} {own own' old new : List (BitVec 64 × Nat)} {δ δ' Sr : Nat} {m m' : MachineData} {q : BitVec 64} {W G Gr : BitVec 64 → Prop}

omit [Kraken.Labels] in
theorem inRegions_app {l l' : List (BitVec 64 × Nat)} : InRegions (l ++ l') q ↔ InRegions l q ∨ InRegions l' q :=
  ⟨fun ⟨r, hr, h⟩ ↦ (List.mem_append.mp hr).imp (fun hr ↦ ⟨r, hr, h⟩) fun hr ↦ ⟨r, hr, h⟩,
    fun h ↦ h.elim (fun ⟨r, hr, h⟩ ↦ ⟨r, List.mem_append_left _ hr, h⟩) fun ⟨r, hr, h⟩ ↦ ⟨r, List.mem_append_right _ hr, h⟩⟩

/-- **The entry**, for each step of the body. -/
theorem AtEntry.home (h : AtEntry c) : Home c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) c.m0 := by
  obtain ⟨-, h16, hrt, hready, -, -, -, -, -, -, -, hps, -, -, hreg, hscr, -, -, hro, -, hsc, hoff, ⟨-, hw1, hw2, hsh, hth, hst⟩, -, -, ht0, -, -, -⟩ := h.call.pre
  have htb := h.call.tbs
  rw [htb] at hro hsc hsh hth ht0
  obtain ⟨⟨hrw, hpw⟩, hrt', hap⟩ := hro
  have sub : ∀ r ∈ (balancePs c.m0, 288) :: c.a.ps.heap.blocks, r ∈ (reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0) := fun r hr ↦ List.mem_cons_of_mem _ hr
  have rw' : ∀ r ∈ (balancePs c.m0, 288) :: c.a.ps.heap.blocks, r ∈ (off (rspOf c.m0) 8, 64) :: ((reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0)) ++ [(c.tb + addrOf inTaskDtpoffLabel, 1)] := fun r hr ↦
    List.mem_append_left _ (List.mem_cons_of_mem _ (sub r hr))
  have htask : (c.tb + addrOf inTaskDtpoffLabel, 1) ∈ (off (rspOf c.m0) 8, 64) :: ((reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0)) ++ [(c.tb + addrOf inTaskDtpoffLabel, 1)] := List.mem_append_right _ (List.mem_singleton_self _)
  have hin : InRange (c.tb + addrOf inTaskDtpoffLabel) 1 (c.tb + addrOf inTaskDtpoffLabel) := inRange_self (by decide)
  exact {
    rt := hrt
    align := h16
    ready := hready
    live := ProverAsm.Transcript.X64Tier.ProverStateAt.live hps.1
    psMap := ProverAsm.Transcript.X64Tier.ProverStateAt.mapped hps.1 _ List.mem_cons_self
    regs := fun r hr ↦ hreg.1 r (sub r hr)
    apart := fun b hb ↦ (List.pairwise_cons.mp (List.pairwise_cons.mp hreg.2).2).1 b hb
    scr := fun q hq ⟨r, hr, hin⟩ ↦ hscr q hq ⟨r, sub r hr, hin⟩
    scrStack := fun q ⟨r, hr, hin⟩ ↦ Fragment.not_scratchRet_of_offStack hrt.1 (hoff r hr) hin
    shared := fun q hq ↦ ⟨(hsh q hq).1, (hsh q hq).2.1, fun hx ↦ (hsh q hq).2.2.2 ((inRegions_app.mp hx).elim (fun hx ↦ inRegions_app.mpr (.inl hx)) fun ⟨r, hr, hin⟩ ↦
      inRegions_app.mpr (.inr ⟨r, List.mem_append_left _ (rw' r hr), hin⟩))⟩
    got := fun q hq ↦ (hsh q hq).2.2.1
    wraps := ⟨hw1, hw2⟩
    threadRo := fun hT q hq ↦ by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hth hT q hq
      refine ⟨h1, h2, h3, fun hx ↦ (inRegions_app.mp hx).elim h4 fun ⟨r, hr, hin⟩ ↦ ?_⟩
      have hr' := h5 r (List.mem_append_left _ (rw' r hr)) hin
      exact not_both_of_apart (hap r hr' r (rw' r hr)) (hrt' r hr').1.1 (hrt' r hr').1.1 hin hin
    start := hst
    task0 := ht0
    taskMap := by have := ht0.1 0 Nat.zero_lt_one; simpa using this
    taskOwn := by simpa [off] using (hrw _ htask).2.1 0 Nat.zero_lt_one
    taskOff := ⟨Fragment.not_scratchRet_of_offStack hrt.1 (hrw _ htask).1 hin, fun hx ↦ (inRegions_app.mp hx).elim (fun hx ↦ hsc _ hx ⟨_, List.mem_append_left _ htask, hin⟩) fun ⟨r, hr, hq⟩ ↦
      not_both_of_apart ((List.pairwise_append.mp hpw).2.2 r (List.mem_cons_of_mem _ (sub r hr)) _ (List.mem_singleton_self _)) (hrw r (rw' r hr)).1.1 (hrw _ htask).1.1 hq hin⟩
    taskPool := ⟨fun hx ↦ (hsh _ (.inl (.inl hx))).2.2.2 (inRegions_app.mpr (.inr ⟨_, List.mem_append_left _ htask, hin⟩)), fun hT ↦ htb ▸ (hready.2.2.2.1 hT).1⟩ }

/-- **The stack arguments**: eight words above the return address, which no step writes. -/
theorem AtEntry.args (h : AtEntry c) : Args c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) c.m0 64 := by
  have H := h.home
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hro, -, hsc, -, ⟨-, -, -, hsh, -, -⟩, -, -, -, -, -, -⟩ := h.call.pre
  have htb := h.call.tbs
  rw [htb] at hro hsc hsh
  obtain ⟨⟨hrw, hpw⟩, -, -⟩ := hro
  have hmap := h.call.inputs.args
  have hr0 : (off (rspOf c.m0) 8, 64) ∈ (off (rspOf c.m0) 8, 64) :: ((reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0)) ++ [(c.tb + addrOf inTaskDtpoffLabel, 1)] := List.mem_cons_self
  have hpw' := (List.pairwise_cons.mp (List.cons_append ▸ hpw)).1
  refine ⟨h.call.inputs.top, hmap, fun i hi ↦ ?_, fun i hi he ↦ ?_⟩
  · have hin : InRange (off (rspOf c.m0) 8) 64 (off (off (rspOf c.m0) 8) i) := inRange_lt' hi
    have hs : ∀ q, InRange (off (rspOf c.m0) 8) 64 q → ¬ InRegions (c.sc.regions c.T) q := fun q hq hx ↦ hsc q hx ⟨_, List.mem_append_left _ hr0, hq⟩
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun ⟨r, hr, hx⟩ ↦ ?_⟩
    · rcases hx with hx | hx | ⟨j, hj, hx⟩
      · exact (hrw _ hr0).2.1 i hi hx
      · exact not_none_of_some (hmap i hi) hx
      · exact hs _ hin (line_region hj hx)
    · rcases hx with hx | hx | ⟨j, hj, hx⟩
      · exact (hsh _ (.inl hx)).2.2.2 (inRegions_app.mpr (.inr ⟨_, List.mem_append_left _ hr0, hin⟩))
      · exact (hsh _ (.inr hx)).2.2.2 (inRegions_app.mpr (.inr ⟨_, List.mem_append_left _ hr0, hin⟩))
      · exact hs _ hin (cell_region hj hx)
    · have hm : r ∈ ((reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0)) ++ [(c.tb + addrOf inTaskDtpoffLabel, 1)] := List.mem_append_left _ (List.mem_cons_of_mem _ hr)
      exact not_both_of_apart (hpw' r hm) (hrw _ hr0).1.1 (hrw r (List.mem_cons_of_mem _ hm)).1.1 hin hx
  · have hm : (c.tb + addrOf inTaskDtpoffLabel, 1) ∈ ((reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0)) ++ [(c.tb + addrOf inTaskDtpoffLabel, 1)] := List.mem_append_right _ (List.mem_singleton_self _)
    exact not_both_of_apart (hpw' _ hm) (hrw _ hr0).1.1 (hrw _ (List.mem_cons_of_mem _ hm)).1.1 (inRange_lt' hi) (by show InRange _ 1 (off (off (rspOf c.m0) 8) i); rw [he]; exact inRange_self Nat.zero_lt_one)

/-- **The inputs are as at the entry.** -/
theorem Body.inputs (hE : AtEntry c) (h : Body c σ' lines own δ m) (hq : c.a.inputs q) : m.dmem.get? q = c.m0.dmem.get? q := by
  obtain ⟨hr, ho, hs, hm⟩ := hE.call.inputs.apart q hq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hin⟩ := hE.call.pre
  obtain ⟨hp, ht⟩ := hE.call.inputsOff q hq
  refine h.call.quiet hm ho hs (hin q hq).2.2.1 (fun hx ↦ hp (.inl (.inl hx))) (fun hT hx ↦ hp (.inr (hx.elim (fun hx ↦ .inr ⟨hT, hx⟩) fun ⟨i, _, hi, hin⟩ ↦ .inl ⟨i, hi, .inr hin⟩))) ht fun ⟨r, hr', hx⟩ ↦
    hr ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr'), hx⟩

/-- A byte that the body writes itself is data memory. -/
theorem Body.mine_map (hE : AtEntry c) (h : Body c σ' lines own δ m) (hq : Mine c.S (balancePs c.m0) own c.m0 q) : (m.dmem.get? q).isSome := by
  rcases hq with ⟨hq, -⟩ | hq | ⟨b, hb, hq⟩
  · exact h.call.stk_map hE.home (stk_ret hE.home hq)
  · obtain ⟨freed, hf, -, hK⟩ := h.call.run
    obtain ⟨h1, h2⟩ := hE.home.ps_rt hq
    exact hK q (fun hx ↦ hx.elim h2 fun ⟨r, hr, hin⟩ ↦ hE.home.ps_blocks hq ⟨r, hf r hr, hin⟩) h1
  · exact (live_byte h.call.la (h.call.own.live b hb) hq).1

omit [Kraken.Labels] in
theorem holeKept_trans {m1 m2 m3 : MachineData} (h : HoleKept m1 m2) (h' : HoleKept m2 m3) : HoleKept m1 m3 := fun q hq hn ↦ h' q hq (h q hq hn)

/-- **The body's own writes**, RSP then `δ'` below the body's. -/
theorem Body.walk (hE : AtEntry c) (h : Body c σ' lines own δ m) (hS : 48 ≤ c.S) (hsp : rspOf m' = rspOf c.m0 - BitVec.ofNat 64 (2456 + δ')) (hdf : m'.df = m.df) (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem W) (hW : ∀ q, W q → Mine c.S (balancePs c.m0) own c.m0 q) : Body c σ' lines own δ' m' :=
  ⟨h.call.walk hE.home hS hsp hdf hk hs hW, holeKept_trans h.hole fun q _ hn ↦ by
    rw [hs q fun hw ↦ not_none_of_some (h.mine_map hE (hW q hw)) hn]; exact hn⟩

/-- **A call into the runtime** that takes back the held blocks `old` and hands out `new` (`CallKept.rtCall`). -/
theorem Body.rtCall (hE : AtEntry c) (h : Body c σ' lines own δ m) (hSr : Sr + (2456 + δ) ≤ c.S) (hp : RtPostRel c.rt Sr σ' σ'' G Gr m m') (hh : HoleKept m m')
    (hsp : rspOf m' = rspOf c.m0 - BitVec.ofNat 64 (2456 + δ')) (hdf : m'.df = false) (hlive : LiveSwap σ' σ'' old new) (hold : ∀ b ∈ old, b ∈ own ∨ b.2 = 0)
    (hG : ∀ q, G q → Mine c.S (balancePs c.m0) own c.m0 q) (hGo : ∀ q, G q → σ''.own q → InRegions old q) (hGr : ∀ q, Gr q → InRegions old q)
    (hnew : ∀ b ∈ new, b ∈ own ∨ ∀ q, InRange b.1 b.2 q → σ'.own q ∨ (m.dmem.get? q).isNone ∨ InRegions old q) (how : ∀ b ∈ own', b ∈ own ∧ b ∉ old ∨ b ∈ new) (hn : own'.Nodup) : Body c σ'' lines own' δ' m' :=
  ⟨h.call.rtCall hE.home (by omega) hSr hp hsp hdf hlive hold hG hGo hGr hnew how hn, holeKept_trans h.hole hh⟩

/-- **A call of a function that dispatches** (`CallKept.dispatch`). -/
theorem Body.dispatch (hE : AtEntry c) (h : Body c σ' lines own δ m) (hSr : Sr + (2456 + δ) ≤ c.S) (hD : DispatchRt c.rt σ' σ'' c.pool c.wp c.cell c.T { c.sc with lines := lines } old lines'' m m')
    (hK : KeptOff (fun q ↦ RtMem σ' c.T lines m.dmem q ∨ InRegions old q) m.dmem m'.dmem) (hh : HoleKept m m') (hold : ∀ b ∈ old, b ∈ own)
    (hs : SameOutside m.dmem m'.dmem fun q ↦ DispatchMem Sr σ' c.pool c.wp c.T { c.sc with lines := lines } m q ∨ W q) (hW : ∀ q, W q → Mine c.S (balancePs c.m0) own c.m0 q)
    (hsp : rspOf m' = rspOf c.m0 - BitVec.ofNat 64 (2456 + δ')) (hdf : m'.df = false)
    (how : ∀ b ∈ own', b ∈ own ∧ b ∉ old ∨ b ∈ σ''.live ∧ (∀ q, InRange b.1 b.2 q → RtMem σ' c.T lines m.dmem q ∨ InRegions old q) ∧ b ∉ ({ c.sc with lines := lines'' } : Scratches).blocks c.T) (hn : own'.Nodup) :
    Body c σ'' lines'' own' δ' m' :=
  ⟨h.call.dispatch hE.home (by omega) hSr hD hK hold hs hW hsp hdf how hn, holeKept_trans h.hole hh⟩

section
variable {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks P : List (BitVec 64 × Nat)} {ps : BitVec 64} {m0 : MachineData} {f : Nat}

/-- **The runtime as the rows say it**, where the call gave away only the blocks `P`: the other blocks that it took are held, so nothing of them went to the runtime or to a new block. -/
theorem run_taken (hlive : ∀ b ∈ blocks, b ∈ σ.live) (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own m) (ho : ∀ b ∈ blocks, b ∈ P ∨ b ∈ own) : DispatchRt rt σ σ' pool wp cell T sc P lines m0 m := by
  obtain ⟨freed, hf, hD, -⟩ := h.run
  have key : ∀ q, InRegions freed q → InRegions P q ∨ ∃ b ∈ own, b ∈ freed ∧ InRange b.1 b.2 q := fun q ⟨b, hb, hq⟩ ↦ (ho b (hf b hb)).imp (fun h' ↦ ⟨b, h', hq⟩) fun h' ↦ ⟨b, h', hb, hq⟩
  have la := h.la
  refine ⟨hD.1, fun b hb hn hp ↦ ?_, hD.2.2.1, hD.2.2.2.1, fun i hi q hq ↦ ?_, fun b hb hn q hq ↦ ?_, fun q hq ↦ ?_, hD.2.2.2.2.2.2.2⟩
  · by_cases hbf : b ∈ freed
    · exact h.own.live b ((ho b (hf b hbf)).resolve_left hp)
    · exact hD.2.1 b hb hn hbf
  · refine (hD.2.2.2.2.1 i hi q hq).imp_right fun hx ↦ (key q hx).elim id fun ⟨b, hb, _, hin⟩ ↦ absurd hq (h.own_line hb hin hi)
  · refine (hD.2.2.2.2.2.1 b hb hn q hq).imp_right fun hx ↦ (key q hx).elim id fun ⟨b', hb', hf', hin⟩ ↦ absurd (hlive b' (hf b' hf')) ?_
    rw [← live_eq la hb (h.own.live b' hb') hq hin]
    exact hn
  · rcases hD.2.2.2.2.2.2.1 q hq with hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · rcases inRegions_app.mp hx with hx | hx
      · refine (key q hx).elim (fun hx ↦ .inr (.inr (inRegions_app.mpr (.inl hx)))) fun ⟨b, hb, _, hin⟩ ↦ absurd hq (live_byte la (h.own.live b hb) hin).2
      · exact .inr (.inr (inRegions_app.mpr (.inr hx)))

/-- **What was data memory still is**, as the rows say it: of the blocks that the call took only those of `P` can have gone. -/
theorem kept_taken (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own m) (ho : ∀ b ∈ blocks, b ∈ P ∨ b ∈ own) : KeptOff (fun q ↦ RtMem σ T sc.lines m0.dmem q ∨ InRegions P q) m0.dmem m.dmem := fun q hq hm ↦ by
  obtain ⟨freed, hf, -, hK⟩ := h.run
  by_cases hx : InRegions freed q
  · obtain ⟨b, hb, hin⟩ := hx
    rcases ho b (hf b hb) with h' | h'
    · exact absurd (.inr ⟨b, h', hin⟩) hq
    · exact (live_byte h.la (h.own.live b h') hin).1
  · exact hK q (fun h' ↦ h'.elim (fun h' ↦ hq (.inl h')) hx) hm

end

/-- `run_taken` with the proof's block as the one that the call may take. -/
theorem Body.runProof (hE : AtEntry c) (h : Body c σ' lines own δ m) (ho : ∀ b ∈ c.a.ps.heap.blocks, b ∈ c.a.ps.proofBlock ∨ b ∈ own) :
    DispatchRt c.rt c.σ σ' c.pool c.wp c.cell c.T c.sc c.a.ps.proofBlock lines c.m0 m := run_taken hE.home.live h.call ho

/-- `kept_taken` with the proof's block. -/
theorem Body.keptProof (h : Body c σ' lines own δ m) (ho : ∀ b ∈ c.a.ps.heap.blocks, b ∈ c.a.ps.proofBlock ∨ b ∈ own) :
    KeptOff (fun q ↦ RtMem c.σ c.T c.sc.lines c.m0.dmem q ∨ InRegions c.a.ps.proofBlock q) c.m0.dmem m.dmem := kept_taken h.call ho

#guard_axioms AtEntry.home
#guard_axioms AtEntry.args
#guard_axioms Body.dispatch
#guard_axioms Body.runProof

end

end ProverAsm.Bus.X64.Balance.CutState
