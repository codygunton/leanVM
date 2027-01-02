import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Now
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Next
import ProverX64V3Clmul.Shim.ProveJoin.Rows.Stages
import ProverAsm.Heavy

/-!
# The bus's return

`entry`: where `prove_balance` has returned to `prove_execution`, the state is a cut (`Cut`), the transcript is the specification's, and the code holds `BusNow`.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.BodyKit ProverAsm.Bus.X64.Stages ProverAsm.Model.Bus.Stages ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Commit.X64.Keep (dataBlocks ksAt_same)
open ProverAsm.Statement.Whir (DataBufs)
open ProverAsm.Model.End (HeapBlock)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option maxRecDepth 2000

theorem point_pos {x : ProverAsm.Statement.Input} {W : Witness} {z : List E × E} {ps : ProverAsm.Model.Transcript.ProverState} (h : BusStart x W z ps) : 0 < z.1.length := by
  obtain ⟨⟨_, -, hW⟩, ho⟩ := h
  have h1 := (stack_pos hW).1
  have h2 := opened_point ho
  omega

section
variable [Host] {cd : Nat} {x : ProverAsm.Statement.Input} {rt : Runtime} {S : Nat} {σ : RtState} {cold : Option Nat} {T : Nat} {pool wp tb cell : BitVec 64} {offS : Nat} {sc : Scratches} {ebl kbl : List HeapBlock} {mx : MachineData}
  {σ' : RtState} {T' : Nat} {pool' wp' : BitVec 64} {sc' : Scratches} {own : List (BitVec 64 × Nat)} {W : Witness} {z : List E × E} {ps : ProverAsm.Model.Transcript.ProverState} {a : BalanceArgs} {q : BitVec 64} {stack : List K} {bufs : DataBufs} {zb : BitVec 64}

/-- **The bus has returned**: the cut, the transcript, and what the code holds. -/
theorem entry {stc st : MachineState} (A : BusCall cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx W z ps σ' T' pool' wp' sc' own a q stack bufs zb stc)
    (B : BalanceBack rt (S - 2944) σ' T' pool' wp' tb cell sc' a stc.data st) (hI : ∃ unit R buf cap, CallImage proveImageAll σ tb offS S unit R buf cap mx) (hS : 3056 ≤ S) :
    ∃ σ'' lines ownB s sp bytes pv b, Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ'' T' pool' wp' { sc' with lines := lines } (own.filter (· ∉ a.ps.proofBlock) ++ ownB) 0 st.data ∧ HoleUnmapped st.data.dmem ∧ st.pc = Host.addrOf (cd + (balanceCall + 1)) ∧
      reg st.data .rbx = b.spans ∧ transcriptRun (busAt a.L a.colsA 3) a.ps.sponge = some (s, sp, bytes) ∧ sp.ground = none ∧
      TranscriptTier.ProverStateAt σ'' st.data.dmem (xf mx 960) sp (a.ps.proof ++ bytes) a.ps.openings { a.ps.heap with proof := pv } ∧ (∀ c ∈ pv.block 1, c ∈ ownB) ∧ (∀ c ∈ ownB, ¬ (c.1 = q ∨ c.1 = zb)) ∧ (∀ c ∈ a.ps.heap.blocks, c ∉ a.ps.proofBlock → c ∈ own.filter (· ∉ a.ps.proofBlock)) ∧
      BusNow (own.filter (· ∉ a.ps.proofBlock) ++ ownB) ownB { a.ps.heap with proof := pv } b T' x W z mx a s q stack bufs zb st.data := by
  obtain ⟨σ'', ownB, s, sp, bytes, back, run, ⟨hg, pv, hps, hpv⟩, hcl, hpt, hfo, hdr, hco⟩ := B
  obtain ⟨t1, t2, t3, t4, t5⟩ := A.transcript
  obtain ⟨b, hl, hrbx⟩ := A.live
  rw [t4] at back hps hdr
  rw [A.result] at back hcl hpt hfo hdr hco
  have C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own 8 stc.data := ⟨A.kept, hI, hS⟩
  have H := C.home
  have hpb : ∀ c ∈ a.ps.proofBlock, c ∈ a.ps.heap.blocks := fun c hc ↦ List.mem_append_left _ (List.mem_append_left _ hc)
  have hown : ∀ c ∈ own, NoWrap c.1 c.2 ∧ 0 < c.2 := fun c hc ↦ have h := own_live C.start hc; ⟨h.2.1, h.2.2.2.2.1⟩
  have same : ∀ {c c' : BitVec 64 × Nat}, c ∈ own → c' ∈ own → ∀ p, InRange c.1 c.2 p → InRange c'.1 c'.2 p → c = c' := fun hc hc' p h h' ↦ ProverAsm.Bus.X64.BodyKit.live_eq C.kept.rt.2.1 (C.kept.own.live _ hc) (C.kept.own.live _ hc') h h'
  have addr : ∀ {c c' : BitVec 64 × Nat}, c ∈ own → c' ∈ own → c.1 = c'.1 → c = c' := fun {c c'} hc hc' e ↦
    same hc hc' _ (ProverAsm.Runtime.inRange_self (a := c.1) (hown _ hc).2) (by rw [e]; exact ProverAsm.Runtime.inRange_self (a := c'.1) (hown _ hc').2)
  have frame : ∀ o < 2888, scratchRet mx S (xf mx o) := fun o ho ↦ by
    have h1 : S ≤ (rspOf mx).toNat ∧ (rspOf mx).toNat + 8 ≤ 2 ^ 64 := H.rsp
    have h4 : (xf mx o).toNat = (rspOf mx).toNat - 2936 + o := H.xgf_nat (o := o) (by omega)
    exact H.stkR.mpr (show (rspOf mx).toNat - S ≤ _ ∧ _ < (rspOf mx).toNat + 8 by omega)
  have inFr : ∀ {o n : Nat} {p : BitVec 64}, o + n ≤ 2888 → InRange (xf mx o) n p → ∃ i, o ≤ i ∧ i < o + n ∧ p = xf mx i := fun {o n p} ho hp ↦ by
    have hp' : (p - xf mx o).toNat < n := hp
    refine ⟨o + (p - xf mx o).toNat, by omega, by omega, ?_⟩
    rw [xf_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hW : ∀ p, InRegions ((xf mx 480, 120) :: a.ps.regions (xf mx 960)) p → (∃ o < 2888, p = xf mx o ∧ (480 ≤ o ∧ o < 600 ∨ 960 ≤ o ∧ o < 1248)) ∨ InRegions a.ps.heap.blocks p := fun p ⟨r, hr, hp⟩ ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨i, h1, h2, e⟩ := inFr (show 480 + 120 ≤ 2888 by decide) hp
      exact .inl ⟨i, by omega, e, .inl ⟨h1, h2⟩⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · obtain ⟨i, h1, h2, e⟩ := inFr (show 960 + 288 ≤ 2888 by decide) hp
        exact .inl ⟨i, by omega, e, .inr ⟨h1, h2⟩⟩
      · exact .inr ⟨r, hr, hp⟩
  obtain ⟨lines, C1, hs⟩ := C.back back (fun c hc ↦ t5 c (hpb c hc)) fun p hp ↦ (hW p hp).imp (fun ⟨o, h, e, _⟩ ↦ ⟨o, h, e⟩) fun ⟨r, hr, h⟩ ↦ ⟨r, t5 r hr, h⟩
  have nd := own_nodup C1.start
  -- the held blocks that are not the transcript's are as they were
  have keep : ∀ c ∈ own, c ∉ a.ps.heap.blocks → c ∈ own.filter (· ∉ a.ps.proofBlock) ++ ownB ∧ ∀ p, InRange c.1 c.2 p → st.data.dmem.get? p = stc.data.dmem.get? p := fun c hc hn ↦ by
    have hn' : c ∉ a.ps.proofBlock := fun h ↦ hn (hpb c h)
    refine ⟨List.mem_append_left _ (List.mem_filter.mpr ⟨hc, by simpa using hn'⟩), fun p hp ↦ hs.blocks c hc hn' p hp fun hx ↦ ?_⟩
    rcases hW p hx with ⟨o, ho, rfl, -⟩ | ⟨r, hr, hp'⟩
    · exact H.stk_blocks (frame o ho) ⟨c, hc, hp⟩
    · exact hn (same hc (t5 r hr) _ hp hp' ▸ hr)
  have fr : ∀ o < 2888, (o < 480 ∨ 600 ≤ o) → (o < 960 ∨ 1248 ≤ o) → st.data.dmem.get? (xf mx o) = stc.data.dmem.get? (xf mx o) := fun o ho h1 h2 ↦ hs.frame o ho fun hx ↦ by
    rcases hW _ hx with ⟨i, hi, e, h⟩ | ⟨r, hr, hp⟩
    · have e := congrArg BitVec.toNat e
      have e1 : (xf mx o).toNat = (rspOf mx).toNat - 2936 + o := H.xgf_nat (o := o) (by omega)
      have e2 : (xf mx i).toNat = (rspOf mx).toNat - 2936 + i := H.xgf_nat (o := i) (by omega)
      omega
    · exact H.stk_blocks (frame o ho) ⟨r, t5 r hr, hp⟩
  have frw : ∀ o n, o + n ≤ 2888 → (o + n ≤ 480 ∨ 600 ≤ o) → (o + n ≤ 960 ∨ 1248 ≤ o) → ∀ i < n, st.data.dmem.get? (xf mx o + BitVec.ofNat 64 i) = stc.data.dmem.get? (xf mx o + BitVec.ofNat 64 i) := fun o n h h1 h2 i hi ↦ by
    rw [← xf_add]
    exact fr _ (by omega) (by omega) (by omega)
  obtain ⟨ha, hnd, hond, hdis⟩ := hl.held
  have all_keep : ∀ c ∈ b.all a.cols.length, c ∉ a.ps.heap.blocks := fun c hc h ↦ hdis c (List.mem_append_left _ (List.mem_append_left _ h)) hc
  obtain ⟨hond1, hond2, hond3⟩ := List.nodup_append.mp hond
  obtain ⟨hond4, -, hond5⟩ := List.nodup_append.mp hond1
  have later : ∀ c ∈ own, c ∈ dataBlocks bufs stc.data.dmem (xf mx 2192) ∨ c.1 = q ∨ c.1 = zb → c ∉ a.ps.heap.blocks := fun c hc h hx ↦ by
    rcases h with h | h
    · exact hond5 c hx c h rfl
    · exact hond3 c (List.mem_append_left _ hx) c (List.mem_filter.mpr ⟨hc, by simpa using h⟩) rfl
  obtain ⟨cm, hdb⟩ := commitment_keep A.commitment (frw 1824 24 (by decide) (by decide) (by decide)) (frw 2192 240 (by decide) (by decide) (by decide)) fun c hc h ↦ keep c hc (later c hc h)
  obtain ⟨⟨e, -, hwit⟩, -⟩ := A.start
  have cols0 : ∀ i (h : i < a.cols.length), KsAt stc.data.dmem (a.colBufs.getD i 0) a.cols[i] := fun i hi ↦ (A.call.inputs.inputsAt.2.2.2.2.2.2.1.2.2 i hi).2.2.2.2
  -- the blocks of the columns
  have virt : ∀ i < a.cols.length, W.layout.placements.getD i none = none → ∀ c ∈ own, c.1 = a.colBufs.getD i 0 → c ∉ a.ps.heap.blocks := fun i hi hp c hc e ↦ by
    obtain ⟨⟨n, hn⟩, -⟩ := hl.virtual i hi hp
    have hm : (a.colBufs.getD i 0#64, n) ∈ b.all a.cols.length := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hn)))
    rw [addr hc (ha _ hm) e]
    exact all_keep _ hm
  have cols1 : ∀ i (h : i < a.cols.length), KsAt st.data.dmem (a.colBufs.getD i 0) a.cols[i] := fun i hi ↦ by
    obtain ⟨c1, c2⟩ := col_at A.views A.data.2 A.commitment hwit hi
    have el : a.cols.getD i [] = a.cols[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [el] at c1 c2
    refine ksAt_same (cols0 i hi) fun j hj ↦ ?_
    cases hp : W.layout.placements.getD i none with
    | none =>
      rcases c2 hp with h0 | ⟨c, hc, e, hn⟩
      · omega
      · rw [← e]
        exact (keep c hc (virt i hi hp c hc e)).2 _ (inRange_lt' (by omega))
    | some p =>
      obtain ⟨c, hc, hq, e1, e2, e3⟩ := c1 p hp
      rw [e1, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (keep c hc (later c hc (.inr (.inl hq)))).2 _ (inRange_lt' (by omega))
  have views1 : Views (own.filter (· ∉ a.ps.proofBlock) ++ ownB) W q a := by
    obtain ⟨v1, v2, v3⟩ := A.views
    refine ⟨v1, v2, fun i hi ↦ ?_⟩
    have := v3 i hi
    cases hp : W.layout.placements.getD i none with
    | some p => rw [hp] at this; exact this
    | none =>
      rw [hp] at this
      exact this.imp id fun ⟨c, hc, e, hn⟩ ↦ ⟨c, (keep c hc (virt i (by omega) hp c hc e)).1, e, hn⟩
  have subB : ∀ c ∈ ownB, c ∈ own.filter (· ∉ a.ps.proofBlock) ++ ownB := fun c hc ↦ List.mem_append_right _ hc
  have notB : ∀ c ∈ own, c ∉ a.ps.proofBlock → c ∉ ownB := fun c hc hn hb ↦ (List.nodup_append.mp nd).2.2 c (List.mem_filter.mpr ⟨hc, by simpa using hn⟩) c hb rfl
  have up : ∀ {p : BitVec 64} {n : Nat}, Held ownB p n → Held (own.filter (· ∉ a.ps.proofBlock) ++ ownB) p n := fun h ↦ held_sub h subB
  have r0 : ∀ d : DataMem, OwnSame ownB d d := fun _ _ _ _ _ ↦ rfl
  have e24 : off (xf mx 480) 24 = xf mx 504 := (xf_add mx 480 24).symm
  rw [e24] at hpt
  have none_B : ∀ c ∈ ownB, ¬ (c.1 = q ∨ c.1 = zb) := fun c hc h ↦ by
    have one : ∃ c' ∈ own, (c'.1 = q ∨ c'.1 = zb) ∧ c'.1 = c.1 := by
      rcases h with h | h
      · obtain ⟨c', h1, h2, -⟩ := A.commitment.2.2.1.resolve_left (by have := (stack_pos hwit).2; have := A.commitment.2.2.2.2.2.2.2; omega)
        exact ⟨c', h1, .inl h2, h2.trans h.symm⟩
      · obtain ⟨c', h1, h2, -⟩ := A.commitment.2.2.2.2.1.resolve_left (by have := point_pos A.start; omega)
        exact ⟨c', h1, .inr h2, h2.trans h.symm⟩
    obtain ⟨c', h1, h2, e⟩ := one
    have h3 := (keep c' h1 (later c' h1 (.inr h2))).1
    have L := fun c hc ↦ own_live C1.start (b := c) hc
    have : c' = c := ProverAsm.Bus.X64.BodyKit.live_eq C1.kept.rt.2.1 (C1.kept.own.live _ h3) (C1.kept.own.live _ (subB c hc)) (ProverAsm.Runtime.inRange_self (a := c'.1) (L c' h3).2.2.2.2.1)
      (by rw [e]; exact ProverAsm.Runtime.inRange_self (a := c.1) (L c (subB c hc)).2.2.2.2.1)
    subst this
    exact notB c' h1 (fun h ↦ later c' h1 (.inr h2) (hpb c' h)) hc
  refine ⟨σ'', lines, ownB, s, sp, bytes, pv, b, C1, fun q hq ↦ back.hole q hq (A.call.hole q hq), back.pc.trans A.ret, (back.saved .rbx rfl).trans hrbx, run, hg, hps, hpv, none_B, fun c hc hn ↦ List.mem_filter.mpr ⟨t5 c hc, by simpa using hn⟩,
    ⟨⟨A.data, views1, fun i hi ↦ ?_, cm, claimsHeld_keep hcl (r0 _) subB fun _ _ ↦ rfl, vecHeld_keep hpt (r0 _) subB fun _ _ ↦ rfl⟩, ?_, ⟨hcl, hpt, fun l hl ↦ ?_, hdr, hco⟩, fun c hc ↦ ⟨subB c hc, fun h ↦ notB c (ha c h) (fun h' ↦ all_keep c h (hpb c h')) hc, fun h ↦ ?_⟩⟩⟩
  · rw [List.getD_eq_getElem?_getD (l := a.cols), List.getElem?_eq_getElem hi, Option.getD_some]
    exact cols1 i hi
  · -- the blocks that the opening takes
    have filt : (own.filter (· ∉ a.ps.proofBlock) ++ ownB).filter (fun c ↦ c.1 = q ∨ c.1 = zb) = own.filter fun c ↦ c.1 = q ∨ c.1 = zb := by
      rw [List.filter_append, List.filter_filter, (List.filter_eq_nil_iff (l := ownB)).mpr (fun c hc ↦ by simpa using none_B c hc), List.append_nil]
      refine List.filter_congr fun c hc ↦ ?_
      by_cases hP : c.1 = q ∨ c.1 = zb
      · have : c ∉ a.ps.proofBlock := fun h ↦ later c hc (.inr hP) (hpb c h)
        simp [hP, this]
      · simp [hP]
    have hpB : ∀ c ∈ pv.block 1, c ∈ own → c ∈ a.ps.proofBlock := fun c hc h ↦ by
      by_contra hn
      exact notB c h hn (hpv c hc)
    have eqL : takenLater (own.filter (· ∉ a.ps.proofBlock) ++ ownB) { a.ps.heap with proof := pv } bufs q zb mx st.data =
        pv.block 1 ++ (a.ps.heap.openings.block TranscriptTier.vecSize ++ a.ps.heap.slots.flatMap (·.block 1) ++ dataBlocks bufs stc.data.dmem (xf mx 2192) ++ own.filter fun c ↦ c.1 = q ∨ c.1 = zb) := by
      unfold takenLater
      rw [hdb, filt]
      simp only [TranscriptTier.PsHeap.blocks, List.append_assoc]
    have eqO : takenLater own a.ps.heap bufs q zb mx stc.data =
        a.ps.proofBlock ++ (a.ps.heap.openings.block TranscriptTier.vecSize ++ a.ps.heap.slots.flatMap (·.block 1) ++ dataBlocks bufs stc.data.dmem (xf mx 2192) ++ own.filter fun c ↦ c.1 = q ∨ c.1 = zb) := by
      unfold takenLater
      simp only [TranscriptTier.PsHeap.blocks, PsArgs.proofBlock, List.append_assoc]
    rw [eqO] at hond hdis
    have restOwn : ∀ c ∈ a.ps.heap.openings.block TranscriptTier.vecSize ++ a.ps.heap.slots.flatMap (·.block 1) ++ dataBlocks bufs stc.data.dmem (xf mx 2192) ++ own.filter (fun c ↦ c.1 = q ∨ c.1 = zb), c ∈ own := fun c hc ↦ by
      rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · refine t5 c ?_
          unfold TranscriptTier.PsHeap.blocks
          rw [List.append_assoc]
          exact List.mem_append_right _ hc
        · exact A.commitment.2.2.2.2.2.1 c hc
      · exact (List.mem_filter.mp hc).1
    refine liveWords_keep hl (fun r hr i hi ↦ ?_) (fun c hc ↦ (keep c (ha c hc) (all_keep c hc)).2) cols1 (fun c hc ↦ (keep c (ha c hc) (all_keep c hc)).1) ?_ ?_
    · have h : ∀ r ∈ liveFrame, r.1 + r.2 ≤ 2888 ∧ (r.1 + r.2 ≤ 480 ∨ 600 ≤ r.1) ∧ (r.1 + r.2 ≤ 960 ∨ 1248 ≤ r.1) := by decide
      obtain ⟨h1, h2, h3⟩ := h r hr
      rw [xf_add]
      exact frw r.1 r.2 h1 h2 h3 i hi
    · rw [eqL]
      refine List.nodup_append.mpr ⟨?_, (List.nodup_append.mp hond).2.1, fun c hc c' hc' e ↦ ?_⟩
      · unfold TranscriptTier.VecHdr.block
        split <;> simp
      · subst e
        exact (List.nodup_append.mp hond).2.2 c (hpB c hc (restOwn c hc')) c hc' rfl
    · rw [eqL]
      intro c hc h
      rcases List.mem_append.mp hc with hc | hc
      · exact all_keep c h (hpb c (hpB c hc (ha c h)))
      · exact hdis c (List.mem_append_right _ hc) h
  · have := hfo l hl
    rwa [show off (xf mx 480) (48 + 24 * l) = xf mx (528 + 24 * l) by rw [show 528 + 24 * l = 480 + (48 + 24 * l) by omega, xf_add]] at this
  · -- a block of the result that the opening takes is the proof's
    have old : c ∈ own → c ∉ a.ps.proofBlock → False := fun h h' ↦ notB c h h' hc
    unfold takenLater at h
    rw [hdb] at h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · unfold TranscriptTier.PsHeap.blocks at h
        rw [List.append_assoc] at h
        rcases List.mem_append.mp h with h | h
        · exact h
        · have hh : c ∈ a.ps.heap.blocks := by unfold TranscriptTier.PsHeap.blocks; rw [List.append_assoc]; exact List.mem_append_right _ h
          unfold TranscriptTier.PsHeap.blocks at hond4
          rw [List.append_assoc] at hond4
          exact (old (t5 c hh) fun h' ↦ (List.nodup_append.mp hond4).2.2 c h' c h rfl).elim
      · have h2 := A.commitment.2.2.2.2.2.1 c h
        exact (old h2 fun h' ↦ later c h2 (.inl h) (hpb c h')).elim
    · exact absurd (by simpa using (List.mem_filter.mp h).2) (none_B c hc)

end

#guard_axioms entry

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
